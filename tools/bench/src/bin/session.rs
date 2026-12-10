//! The measurement session of the paper's performance section (ePrint
//! 2026/2312, Section 8; SECENG-2322): every Rust row of the one table,
//! sampled round-robin within each level block (one sample of each row per
//! round, so a drift of the machine lands on every row alike), the raw
//! per-iteration `rdtsc` cycle counts written to one CSV per row, and the
//! statistics per row (mean, median, standard deviation, minimum, maximum,
//! in megacycles) to stdout and to `summary.tsv`. Nothing is asserted on a
//! timing; every verification is asserted to accept and every rejection
//! row to reject. The shell script around this binary pins it to one core,
//! records the machine and runs the C references.
//!
//! Rows per level (I, III, V):
//! - ECLIPSE: key generation; signing (a fresh message per iteration, the
//!   hash-rejection count recorded with the cycles); verification from
//!   bytes under the shipped profile (derived bases), cold (key and
//!   signature decoded) and with a prepared key; the decoder alone; the
//!   decoder's pairing recovery alone; the membership test alone; a
//!   rejected signature (the mirror degree), whose chain and null-point
//!   match pass so that the point check does the rejecting.
//! - salt-PRISM (the substrate's own): key generation, signing, cold
//!   verification from bytes.
//! - SQIsign round-3 (the Rust port in the substrate crate): key
//!   generation, signing, verification, verification with a prepared key.
//!   At level I also: RandPK, RandSK and VerKey of the randomisable keys,
//!   and ECLIPSE on the second parameter set (MIKE's rigorous prime).
//!
//!     cargo run --release -p eclipse-bench --bin session -- --out DIR [--runs-i 1000] [--runs-iii 300] [--runs-v 200] [--dry-run]

use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::fp::{arithmetic_backend, force_auto_arithmetic, FpBackend};
use eclipse_verify::hash::{Degree, MAX_DEGREE_WORDS};
use eclipse_verify::params::{P324_3, P374_117, P500_27, P664_17};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rng::NoRng;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};

fn rdtsc() -> u64 {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::x86_64::_rdtsc()
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        0
    }
}

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"session-2322")
}

/// One sample: the cycles of one call, and a count the row records with
/// it (the signer's hash attempts, the search's candidates).
struct Sample {
    cycles: u64,
    extra: Option<u64>,
}

fn timed<T>(f: impl FnOnce() -> T) -> (u64, T) {
    let c0 = rdtsc();
    let out = f();
    let c1 = rdtsc();
    let out = std::hint::black_box(out);
    (c1 - c0, out)
}

struct Row {
    slug: String,
    label: String,
    run: Box<dyn FnMut() -> Sample>,
    samples: Vec<Sample>,
}

fn row(
    slug: impl Into<String>,
    label: impl Into<String>,
    run: impl FnMut() -> Sample + 'static,
) -> Row {
    Row {
        slug: slug.into(),
        label: label.into(),
        run: Box::new(run),
        samples: vec![],
    }
}

fn plain(cycles: u64) -> Sample {
    Sample {
        cycles,
        extra: None,
    }
}

struct Stats {
    n: usize,
    mean: f64,
    median: f64,
    sd: f64,
    min: f64,
    max: f64,
}

fn stats(samples: &[Sample]) -> Stats {
    let n = samples.len();
    let xs: Vec<f64> = samples.iter().map(|s| s.cycles as f64 / 1e6).collect();
    let mean = xs.iter().sum::<f64>() / n as f64;
    let var = xs.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (n as f64 - 1.0).max(1.0);
    let mut sorted = xs.clone();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let median = if n % 2 == 1 {
        sorted[n / 2]
    } else {
        (sorted[n / 2 - 1] + sorted[n / 2]) / 2.0
    };
    Stats {
        n,
        mean,
        median,
        sd: var.sqrt(),
        min: sorted[0],
        max: sorted[n - 1],
    }
}

fn pow2(k: u32) -> Degree {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out[(k / 64) as usize] = 1u64 << (k % 64);
    out
}

/// `2^(e'-1) - s`: the mirror degree, in `Squares_e'` by symmetry, which
/// the honest chain rejects only at the point check.
fn mirror(s: &Degree, ep: u32) -> Degree {
    let mut m = pow2(ep - 1);
    let mut borrow = 0u64;
    for (w, v) in m.iter_mut().zip(s.iter()) {
        let (x, b1) = w.overflowing_sub(*v);
        let (y, b2) = x.overflowing_sub(borrow);
        *w = y;
        borrow = (b1 | b2) as u64;
    }
    m
}

/// The ECLIPSE rows of one level.
fn eclipse_rows<L: FpBackend + PrimePrecomp + 'static, const N: usize>(
    level: &'static eclipse_rs::eclipse::Level<N>,
    tag: &'static str,
    runs: usize,
    rows: &mut Vec<Row>,
) {
    use eclipse_rs::eclipse::{keygen, sign, SecretKey, SignStats, MAX_PUBLICKEY_BYTES};
    use eclipse_verify::eclipse::encode::{determinant_mod_2t, MAX_SIGNATURE_BYTES};
    use eclipse_verify::eclipse::{
        public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes,
        ver_isogeny_strong_with, verify, verify_bytes_prepared, Dual, PreparedPublicKey, Signature,
        VerifyStats,
    };
    use eclipse_verify::hsquares::{hash_to_squares, hash_to_squares_with, Bases};
    let params = &level.params;
    let ep = params.ep();
    let mut r = rng(&format!("eclipse key {tag}"));
    let sk: &'static SecretKey<L, N> = Box::leak(Box::new(keygen(level, &mut r).expect("keygen")));
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkn = public_key_to_bytes(&sk.pk, &mut pkbuf);
    let pkb: &'static [u8] = Box::leak(pkbuf[..pkn].to_vec().into_boxed_slice());
    let pk: &'static eclipse_verify::salt_prism::PublicKey<L> = Box::leak(Box::new(
        public_key_from_bytes::<L>(params, pkb).expect("pk"),
    ));
    let prepared: &'static PreparedPublicKey<L> = Box::leak(Box::new(
        PreparedPublicKey::new(params, pk).expect("prepare"),
    ));
    let evk: &'static [u8] = Box::leak(pkb.to_vec().into_boxed_slice());
    let coefficient: &'static [u8] = &evk[..evk.len() - 1];
    // `runs` messages signed up front for the verification rows
    let msgs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        (0..runs)
            .map(|i| format!("{tag} message {i}").into_bytes())
            .collect(),
    ));
    let sigbytes: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        msgs.iter()
            .map(|m| {
                let sig = sign::<L, N, ShakeRng>(
                    level,
                    sk,
                    m,
                    SaltMode::Deterministic,
                    &mut SignStats::default(),
                )
                .expect("sign");
                let mut buf = [0u8; MAX_SIGNATURE_BYTES];
                let n = signature_to_bytes(params, &sig, &mut buf).expect("encode");
                buf[..n].to_vec()
            })
            .collect(),
    ));
    let sigs: &'static Vec<Signature<L>> = Box::leak(Box::new(
        sigbytes
            .iter()
            .map(|b| signature_from_bytes::<L>(params, pk, b).expect("decode"))
            .collect(),
    ));
    // the accepted s of each signature and its mirror
    let degrees: &'static Vec<(Degree, Degree)> = Box::leak(Box::new(
        msgs.iter()
            .zip(sigs.iter())
            .map(|(m, sig)| {
                let (s, _d, _t) = hash_to_squares(
                    &params.hsq,
                    evk,
                    m,
                    &sig.salt[..params.hsq.salt_bytes],
                    &mut rng("s"),
                )
                .expect("member");
                (s, mirror(&s, ep))
            })
            .collect(),
    ));
    let set = format!("ECLIPSE | {tag}");

    let mut kr = rng(&format!("eclipse keygen {tag}"));
    rows.push(row(
        format!("eclipse_{tag}_keygen"),
        format!("{set} | key generation"),
        move || plain(timed(|| keygen::<L, N>(level, &mut kr).expect("keygen")).0),
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_sign"),
        format!("{set} | signing (extra: hash attempts)"),
        move || {
            let m = format!("{tag} fresh message {i}");
            i += 1;
            let mut st = SignStats::default();
            let (c, _) = timed(|| {
                sign::<L, N, ShakeRng>(level, sk, m.as_bytes(), SaltMode::Deterministic, &mut st)
                    .expect("sign")
            });
            Sample {
                cycles: c,
                extra: Some(st.hash_attempts as u64),
            }
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_verify_derived_cold"),
        format!("{set} | verification from bytes, derived bases (default), cold"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigbytes[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
                    let sig = signature_from_bytes::<L>(params, &pk, s).expect("decode");
                    assert!(verify::<L>(
                        params,
                        &pk,
                        &sig,
                        m,
                        &mut NoRng,
                        &mut VerifyStats::default()
                    ))
                })
                .0,
            )
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_verify_derived_prepared"),
        format!("{set} | verification from bytes, derived bases (default), prepared key"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigbytes[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    assert!(verify_bytes_prepared::<L>(
                        params,
                        prepared,
                        m,
                        s,
                        &mut NoRng,
                        &mut VerifyStats::default()
                    ))
                })
                .0,
            )
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_decode"),
        format!("{set} | decoder, signature from bytes (pairing recovery included)"),
        move || {
            let s = &sigbytes[i % runs];
            i += 1;
            plain(timed(|| signature_from_bytes::<L>(params, pk, s).expect("decode")).0)
        },
    ));
    let mut i = 0usize;
    rows.push(row(format!("eclipse_{tag}_recovery"), format!("{set} | decoder, the pairing recovery alone (two Weil pairings, the discrete logarithm)"), move || {
        let sig = &sigs[i % runs];
        i += 1;
        let mut curve = sig.curve.clone();
        plain(timed(|| determinant_mod_2t(params, pk, &mut curve, &sig.basis).expect("determinant")).0)
    }));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_membership_derived"),
        format!(
            "{set} | membership test, derived bases ({} rounds)",
            params.hsq.mr_rounds_derived
        ),
        move || {
            let (m, sig) = (&msgs[i % runs], &sigs[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    hash_to_squares_with(
                        &params.hsq,
                        coefficient,
                        evk,
                        m,
                        &sig.salt[..params.hsq.salt_bytes],
                        Bases::Derived,
                        &mut NoRng,
                    )
                    .expect("member")
                })
                .0,
            )
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_reject_wrong_degree"),
        format!("{set} | rejection: the isogeny checks on the mirror degree, the chain and the constant's null-point match passing, the point check failing (extra: candidates)"),
        move || {
            let (sig, (_s, mirror)) = (&sigs[i % runs], &degrees[i % runs]);
            i += 1;
            let mut st = VerifyStats::default();
            let (c, ok) = timed(|| ver_isogeny_strong_with::<L>(params, pk, sig, mirror, Dual::PullBack, &mut st));
            assert!(!ok, "the mirror degree must be rejected");
            Sample { cycles: c, extra: Some(st.omega_candidates as u64) }
        },
    ));
}

/// The salt-PRISM rows of one level.
fn salt_rows<L: FpBackend + PrimePrecomp + 'static, const N: usize>(
    level: &'static eclipse_rs::salt_prism::Level<N>,
    tag: &'static str,
    runs: usize,
    rows: &mut Vec<Row>,
) {
    use eclipse_rs::salt_prism::{keygen, sign, SecretKey, SignStats};
    use eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::salt_prism::{signature_from_bytes, signature_to_bytes, verify};
    let params = &level.params;
    let mut r = rng(&format!("salt key {tag}"));
    let sk: &'static SecretKey<L, N> = Box::leak(Box::new(keygen(level, &mut r).expect("keygen")));
    let msgs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        (0..runs)
            .map(|i| format!("{tag} salt message {i}").into_bytes())
            .collect(),
    ));
    let sigbytes: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        msgs.iter()
            .map(|m| {
                let sig = sign::<L, N, ShakeRng>(
                    level,
                    sk,
                    m,
                    SaltMode::Deterministic,
                    &mut SignStats::default(),
                )
                .expect("sign");
                let mut buf = [0u8; MAX_SIGNATURE_BYTES];
                let n = signature_to_bytes(params, &sig, &mut buf).expect("encode");
                buf[..n].to_vec()
            })
            .collect(),
    ));
    let set = format!("salt-PRISM | {tag}");
    let mut kr = rng(&format!("salt keygen {tag}"));
    rows.push(row(
        format!("salt_{tag}_keygen"),
        format!("{set} | key generation"),
        move || plain(timed(|| keygen::<L, N>(level, &mut kr).expect("keygen")).0),
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("salt_{tag}_sign"),
        format!("{set} | signing (extra: hash attempts)"),
        move || {
            let m = format!("{tag} salt fresh message {i}");
            i += 1;
            let mut st = SignStats::default();
            let (c, _) = timed(|| {
                sign::<L, N, ShakeRng>(level, sk, m.as_bytes(), SaltMode::Deterministic, &mut st)
                    .expect("sign")
            });
            Sample {
                cycles: c,
                extra: Some(st.hash_attempts as u64),
            }
        },
    ));
    let mut i = 0usize;
    let mut vr = rng(&format!("salt verify {tag}"));
    rows.push(row(
        format!("salt_{tag}_verify_cold"),
        format!("{set} | verification from bytes, cold"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigbytes[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    let sig = signature_from_bytes::<L>(params, s).expect("decode");
                    assert!(verify::<L>(params, &sk.pk, &sig, m, &mut vr))
                })
                .0,
            )
        },
    ));
}

/// The SQIsign round-3 rows (the Rust port) of one level.
fn sqisign_rows<L: FpBackend + PrimePrecomp + 'static, const N: usize>(
    params: &'static eclipse_substrate_check::params::Params<N>,
    tag: &'static str,
    runs: usize,
    rows: &mut Vec<Row>,
) {
    use eclipse_substrate_check::protocol::{
        keygen, sign, verify, verify_prepared, PreparedPublicKey,
    };
    let mut r = rng(&format!("sqisign key {tag}"));
    let (pk, sk) = keygen::<L, N>(params, &mut r).expect("keygen");
    let pk: &'static _ = Box::leak(Box::new(pk));
    let sk: &'static _ = Box::leak(Box::new(sk));
    let prepared: &'static PreparedPublicKey<L> = Box::leak(Box::new(
        PreparedPublicKey::new(params, pk).expect("prepare"),
    ));
    let mut sr = rng(&format!("sqisign sign {tag}"));
    let msgs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        (0..runs)
            .map(|i| format!("{tag} sqisign message {i}").into_bytes())
            .collect(),
    ));
    let sigs: &'static Vec<_> = Box::leak(Box::new(
        msgs.iter()
            .map(|m| sign::<L, N>(params, pk, sk, m, &mut sr).expect("sign"))
            .collect::<Vec<_>>(),
    ));
    let set = format!("SQIsign round 3, Rust port | {tag}");
    let mut kr = rng(&format!("sqisign keygen {tag}"));
    rows.push(row(
        format!("sqisign_{tag}_keygen"),
        format!("{set} | key generation"),
        move || plain(timed(|| keygen::<L, N>(params, &mut kr).expect("keygen")).0),
    ));
    let mut i = 0usize;
    let mut sr2 = rng(&format!("sqisign sign fresh {tag}"));
    rows.push(row(
        format!("sqisign_{tag}_sign"),
        format!("{set} | signing"),
        move || {
            let m = format!("{tag} sqisign fresh message {i}");
            i += 1;
            plain(timed(|| sign::<L, N>(params, pk, sk, m.as_bytes(), &mut sr2).expect("sign")).0)
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("sqisign_{tag}_verify"),
        format!("{set} | verification"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs[i % runs]);
            i += 1;
            plain(timed(|| assert!(verify::<L, N>(params, pk, s, m))).0)
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("sqisign_{tag}_verify_prepared"),
        format!("{set} | verification, prepared key"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs[i % runs]);
            i += 1;
            plain(timed(|| assert!(verify_prepared::<L, N>(params, prepared, s, m))).0)
        },
    ));
}

/// The randomisable-key rows at level I.
fn rk_rows(
    level: &'static eclipse_rs::eclipse::Level<{ eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>,
    rows: &mut Vec<Row>,
) {
    use eclipse_rs::eclipse::{keygen, rand_sk, ver_key, SecretKey};
    use eclipse_verify::eclipse::rand_pk;
    type L = P324_3;
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    let mut r = rng("rk key");
    let sk: &'static SecretKey<L, N> = Box::leak(Box::new(keygen(level, &mut r).expect("keygen")));
    let params = &level.params;
    let rho = |i: u64| {
        let mut out = [0u8; 32];
        rng(&format!("rho {i}")).fill(&mut out);
        out
    };
    let set = "ECLIPSE randomisable keys | I";
    let mut i = 0u64;
    rows.push(row("rk_I_randpk", format!("{set} | RandPK"), move || {
        i += 1;
        let rh = rho(i);
        plain(timed(|| rand_pk(params, &sk.pk, &rh).expect("rand_pk")).0)
    }));
    let mut i = 0u64;
    rows.push(row("rk_I_randsk", format!("{set} | RandSK"), move || {
        i += 1;
        let rh = rho(i);
        plain(timed(|| rand_sk(level, sk, &rh).expect("rand_sk")).0)
    }));
    let child_sk: &'static SecretKey<L, N> =
        Box::leak(Box::new(rand_sk(level, sk, &rho(0)).expect("rand_sk")));
    let child_pk: &'static _ =
        Box::leak(Box::new(rand_pk(params, &sk.pk, &rho(0)).expect("rand_pk")));
    let mut vr = rng("verkey");
    rows.push(row("rk_I_verkey", format!("{set} | VerKey"), move || {
        plain(timed(|| assert!(ver_key(level, child_pk, child_sk, &mut vr))).0)
    }));
}

fn run_block(name: &str, rows: &mut [Row], runs: usize, out: &Path) {
    let t0 = std::time::Instant::now();
    println!(
        "block {name}: {} rows, {runs} rounds, start {}",
        rows.len(),
        now()
    );
    for _ in 0..runs {
        for r in rows.iter_mut() {
            let s = (r.run)();
            r.samples.push(s);
        }
    }
    std::fs::create_dir_all(out.join("raw")).expect("raw dir");
    let mut summary = File::options()
        .create(true)
        .append(true)
        .open(out.join("summary.tsv"))
        .expect("summary");
    for r in rows.iter() {
        let mut f = File::create(out.join("raw").join(format!("{}.csv", r.slug))).expect("csv");
        writeln!(f, "# {}", r.label).unwrap();
        writeln!(f, "iteration,cycles,extra").unwrap();
        for (i, s) in r.samples.iter().enumerate() {
            match s.extra {
                Some(e) => writeln!(f, "{i},{},{e}", s.cycles).unwrap(),
                None => writeln!(f, "{i},{},", s.cycles).unwrap(),
            }
        }
        let st = stats(&r.samples);
        let line = format!(
            "{}\t{}\t{}\t{:.3}\t{:.3}\t{:.3}\t{:.3}\t{:.3}",
            r.slug, r.label, st.n, st.mean, st.median, st.sd, st.min, st.max
        );
        println!("{line}");
        writeln!(summary, "{line}").unwrap();
    }
    println!(
        "block {name}: end {}, {:.1} s",
        now(),
        t0.elapsed().as_secs_f64()
    );
}

fn now() -> String {
    let t = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    format!("{t} (unix seconds)")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut runs_i, mut runs_iii, mut runs_v) = (1000usize, 300usize, 200usize);
    let mut out = PathBuf::from("session-out");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--runs-i" => {
                runs_i = args[i + 1].parse().expect("runs");
                i += 2;
            }
            "--runs-iii" => {
                runs_iii = args[i + 1].parse().expect("runs");
                i += 2;
            }
            "--runs-v" => {
                runs_v = args[i + 1].parse().expect("runs");
                i += 2;
            }
            "--out" => {
                out = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--dry-run" => {
                runs_i = 1;
                runs_iii = 1;
                runs_v = 1;
                i += 1;
            }
            other => panic!("unknown argument {other}"),
        }
    }
    force_auto_arithmetic();
    std::fs::create_dir_all(&out).expect("out dir");
    println!(
        "session: rdtsc cycles; field kernels by run-time dispatch: `{}`; runs I/III/V = {runs_i}/{runs_iii}/{runs_v}; out {}",
        arithmetic_backend(),
        out.display()
    );
    let mut summary = File::create(out.join("summary.tsv")).expect("summary");
    writeln!(
        summary,
        "slug\tlabel\tn\tmean_Mcycles\tmedian_Mcycles\tsd\tmin\tmax"
    )
    .unwrap();
    drop(summary);

    // level I
    {
        let level: &'static _ = Box::leak(Box::new(eclipse_rs::eclipse::level1()));
        let salt: &'static _ = Box::leak(Box::new(eclipse_rs::salt_prism::level1()));
        let sq: &'static _ = Box::leak(Box::new(eclipse_substrate_check::params::level1()));
        let mut rows = Vec::new();
        eclipse_rows::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
            level, "I", runs_i, &mut rows,
        );
        salt_rows::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
            salt, "I", runs_i, &mut rows,
        );
        sqisign_rows::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
            sq, "I", runs_i, &mut rows,
        );
        rk_rows(level, &mut rows);
        run_block("level I", &mut rows, runs_i, &out);
    }
    // the second parameter set, ECLIPSE at MIKE's rigorous prime
    {
        let level: &'static _ = Box::leak(Box::new(eclipse_rs::eclipse::mike_rigorous_l1()));
        let mut rows = Vec::new();
        eclipse_rows::<P374_117, { eclipse_rs::precomp::p374_117::IBZ_NLIMBS }>(
            level,
            "I-p374_117",
            runs_i,
            &mut rows,
        );
        run_block("level I, p374_117", &mut rows, runs_i, &out);
    }
    // level III
    {
        let level: &'static _ = Box::leak(Box::new(eclipse_rs::eclipse::level3()));
        let salt: &'static _ = Box::leak(Box::new(eclipse_rs::salt_prism::level3()));
        let sq: &'static _ = Box::leak(Box::new(eclipse_substrate_check::params::level3()));
        let mut rows = Vec::new();
        eclipse_rows::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
            level, "III", runs_iii, &mut rows,
        );
        salt_rows::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
            salt, "III", runs_iii, &mut rows,
        );
        sqisign_rows::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
            sq, "III", runs_iii, &mut rows,
        );
        run_block("level III", &mut rows, runs_iii, &out);
    }
    // level V
    {
        let level: &'static _ = Box::leak(Box::new(eclipse_rs::eclipse::level5()));
        let salt: &'static _ = Box::leak(Box::new(eclipse_rs::salt_prism::level5()));
        let sq: &'static _ = Box::leak(Box::new(eclipse_substrate_check::params::level5()));
        let mut rows = Vec::new();
        eclipse_rows::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
            level, "V", runs_v, &mut rows,
        );
        salt_rows::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
            salt, "V", runs_v, &mut rows,
        );
        sqisign_rows::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
            sq, "V", runs_v, &mut rows,
        );
        run_block("level V", &mut rows, runs_v, &out);
    }
    println!("session: done {}", now());
}
