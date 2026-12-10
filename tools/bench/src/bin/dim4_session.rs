//! The measurement session of ECLIPSE in dimension 4 (feature `dim4`,
//! experimental; `docs/DIM4.md`): the variant's rows and ECLIPSE's rows at
//! each level, sampled round-robin within the level's block (one sample
//! of each row per round, so a drift of the machine lands on every row
//! alike), the raw per-iteration `rdtsc` cycle counts in one CSV per row,
//! and the statistics per row in megacycles to stdout and `summary.tsv`.
//! Nothing is asserted on a timing; every verification is asserted to
//! accept. The caller pins the process to one core.
//!
//! Rows per level, for the variant and for ECLIPSE alike: signing (a
//! fresh message per iteration; extra: the hash candidates), verification
//! from bytes with a prepared key and cold (key decoded and prepared
//! inside), the signer's hash (salt and candidates until one is accepted;
//! extra: the candidates), the verifier's hash (the membership test on
//! the signature's salt) and the strict decoder. For the variant also:
//! the key's preparation, and verification without the comparison of the
//! third component and with the points' orders and pairings tested again.
//!
//! ```sh
//! cargo run --release -p eclipse-bench --features dim4 --bin dim4_session -- \
//!     --out DIR [--runs-i 200] [--runs-iii 60] [--runs-v 40]
//! ```

use eclipse_rs::dim4::{sign as sign4, Dim4SignStats};
use eclipse_rs::eclipse::{sign, SecretKey, SignStats, SigningLevel, MAX_PUBLICKEY_BYTES};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::dim4::encode::{signature_from_bytes as decode4, signature_layout};
use eclipse_verify::dim4::hash::{hash_to_two_squares, sample_salt_and_two_squares};
use eclipse_verify::dim4::{verify_bytes as verify4, Dim4Key, Dim4Level, Dim4Options};
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes,
    verify_bytes_prepared, PreparedPublicKey, VerifyStats,
};
use eclipse_verify::fp::{arithmetic_backend, force_auto_arithmetic};
use eclipse_verify::hsquares::{hash_to_squares_with, sample_salt_and_squares, Bases};
use eclipse_verify::params::{P324_3, P500_27, P664_17};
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
    ShakeRng::new(label.as_bytes(), b"session-dim4")
}

/// One sample: the cycles of one call and a count recorded with it.
struct Sample {
    cycles: u64,
    extra: Option<u64>,
}

fn timed<T>(f: impl FnOnce() -> T) -> (u64, T) {
    let c0 = rdtsc();
    let out = f();
    let c1 = rdtsc();
    (c1 - c0, std::hint::black_box(out))
}

fn plain(cycles: u64) -> Sample {
    Sample {
        cycles,
        extra: None,
    }
}

struct Row {
    slug: String,
    label: String,
    run: Box<dyn FnMut() -> Sample>,
    samples: Vec<Sample>,
}

fn row(slug: String, label: String, run: impl FnMut() -> Sample + 'static) -> Row {
    Row {
        slug,
        label,
        run: Box::new(run),
        samples: vec![],
    }
}

/// Mean, median, standard deviation, minimum and maximum in megacycles,
/// and the mean of the recorded counts.
fn stats(samples: &[Sample]) -> (f64, f64, f64, f64, f64, Option<f64>) {
    let n = samples.len() as f64;
    let xs: Vec<f64> = samples.iter().map(|s| s.cycles as f64 / 1e6).collect();
    let mean = xs.iter().sum::<f64>() / n;
    let var = xs.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (n - 1.0).max(1.0);
    let mut sorted = xs.clone();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let k = sorted.len();
    let median = if k % 2 == 1 {
        sorted[k / 2]
    } else {
        (sorted[k / 2 - 1] + sorted[k / 2]) / 2.0
    };
    let extras: Vec<f64> = samples
        .iter()
        .filter_map(|s| s.extra.map(|e| e as f64))
        .collect();
    let extra = (!extras.is_empty()).then(|| extras.iter().sum::<f64>() / extras.len() as f64);
    (mean, median, var.sqrt(), sorted[0], sorted[k - 1], extra)
}

/// The rows of one level: the key, `runs` signatures of each scheme made
/// up front for the verification rows, then the rows.
fn level_rows<L: SigningLevel<N> + Dim4Level + 'static, const N: usize>(
    tag: &'static str,
    runs: usize,
    rows: &mut Vec<Row>,
) {
    let level: &'static eclipse_rs::eclipse::Level<N> = Box::leak(Box::new(L::level()));
    let params = &level.params;
    let p4 = &L::DIM4;
    let sk: &'static SecretKey<L, N> = Box::leak(Box::new(
        SecretKey::<L, N>::generate(&mut rng(&format!("key {tag}"))).expect("keygen"),
    ));
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkn = public_key_to_bytes(&sk.pk, &mut pkbuf);
    let evk: &'static [u8] = Box::leak(pkbuf[..pkn].to_vec().into_boxed_slice());
    let coefficient: &'static [u8] = &evk[..evk.len() - 1];
    let pk: &'static eclipse_verify::salt_prism::PublicKey<L> = Box::leak(Box::new(
        public_key_from_bytes::<L>(params, evk).expect("pk"),
    ));
    let prepared: &'static PreparedPublicKey<L> = Box::leak(Box::new(
        PreparedPublicKey::new(params, pk).expect("prepare"),
    ));
    let key4: &'static Dim4Key<L> = Box::leak(Box::new(Dim4Key::<L>::new(pk).expect("prepare")));
    let msgs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        (0..runs)
            .map(|i| format!("{tag} message {i}").into_bytes())
            .collect(),
    ));

    // the variant's signatures, with the signer's counters
    let mut restarts = 0u32;
    let mut fell_back = 0u32;
    let sigs4: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        msgs.iter()
            .map(|m| {
                let mut st = Dim4SignStats::default();
                let s = sign4::<L, N, ShakeRng>(level, sk, m, SaltMode::Deterministic, &mut st)
                    .expect("sign");
                restarts += st.restarts;
                fell_back += st.fell_back as u32;
                s.as_bytes().to_vec()
            })
            .collect(),
    ));
    let layout = signature_layout::<L>(p4);
    println!(
        "variant | {tag} | signature {} bytes {:?}; over {runs} signatures: {restarts} restarts, {fell_back} half-chains fell back to four points",
        sigs4[0].len(),
        layout
    );
    let sigs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        msgs.iter()
            .map(|m| {
                let s = sign::<L, N, ShakeRng>(
                    level,
                    sk,
                    m,
                    SaltMode::Deterministic,
                    &mut SignStats::default(),
                )
                .expect("sign");
                let mut buf = [0u8; MAX_SIGNATURE_BYTES];
                let n = signature_to_bytes(params, &s, &mut buf).expect("encode");
                buf[..n].to_vec()
            })
            .collect(),
    ));
    println!("ECLIPSE | {tag} | signature {} bytes", sigs[0].len());

    let v = format!("variant | {tag}");
    let e = format!("ECLIPSE | {tag}");
    let salt4 = move |s: &'static [u8]| -> &'static [u8] {
        let at = s.len() - p4.hash.tag_bytes - p4.hash.salt_bytes;
        &s[at..at + p4.hash.salt_bytes]
    };
    let salt2 = move |s: &'static [u8]| -> &'static [u8] {
        let at = s.len() - params.hsq.tag_bytes() - params.hsq.salt_bytes;
        &s[at..at + params.hsq.salt_bytes]
    };

    // signing
    let mut i = 0usize;
    rows.push(row(
        format!("dim4_{tag}_sign"),
        format!("{v} | signing, the verifier run once inside (extra: hash candidates)"),
        move || {
            let m = format!("{tag} fresh message {i}");
            i += 1;
            let mut st = Dim4SignStats::default();
            let (c, _) = timed(|| {
                sign4::<L, N, ShakeRng>(level, sk, m.as_bytes(), SaltMode::Deterministic, &mut st)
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
        format!("eclipse_{tag}_sign"),
        format!("{e} | signing (extra: hash candidates)"),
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

    // verification
    let variants: [(&str, &str, Dim4Options); 3] = [
        (
            "verify_prepared",
            "verification from bytes, prepared key",
            Dim4Options::default(),
        ),
        (
            "verify_prepared_unbound",
            "verification from bytes, prepared key, third component not compared",
            Dim4Options {
                bind_images: false,
                ..Dim4Options::default()
            },
        ),
        (
            "verify_prepared_checked",
            "verification from bytes, prepared key, the points' orders and pairings tested again",
            Dim4Options {
                check_points: true,
                ..Dim4Options::default()
            },
        ),
    ];
    for (slug, label, opts) in variants {
        let mut i = 0usize;
        rows.push(row(
            format!("dim4_{tag}_{slug}"),
            format!("{v} | {label}"),
            move || {
                let (m, s) = (&msgs[i % runs], &sigs4[i % runs]);
                i += 1;
                plain(timed(|| assert!(verify4::<L>(key4, m, s, &opts).is_ok())).0)
            },
        ));
    }
    let mut i = 0usize;
    rows.push(row(
        format!("dim4_{tag}_verify_cold"),
        format!("{v} | verification from bytes, cold (key decoded and prepared)"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs4[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    let pk = public_key_from_bytes::<L>(params, evk).expect("pk");
                    let key = Dim4Key::<L>::new(&pk).expect("prepare");
                    assert!(key.verify(m, s))
                })
                .0,
            )
        },
    ));
    rows.push(row(
        format!("dim4_{tag}_key_prepare"),
        format!("{v} | the key's preparation"),
        move || plain(timed(|| Dim4Key::<L>::new(pk).expect("prepare")).0),
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_verify_prepared"),
        format!("{e} | verification from bytes, prepared key"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs[i % runs]);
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
        format!("eclipse_{tag}_verify_cold"),
        format!("{e} | verification from bytes, cold (key decoded and prepared)"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    let pk = public_key_from_bytes::<L>(params, evk).expect("pk");
                    let prepared = PreparedPublicKey::new(params, &pk).expect("prepare");
                    assert!(verify_bytes_prepared::<L>(
                        params,
                        &prepared,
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

    // the hash: the signer's search and the verifier's membership test
    let mut i = 0usize;
    let mut r4 = rng(&format!("hash4 {tag}"));
    rows.push(row(
        format!("dim4_{tag}_hash_sign"),
        format!("{v} | the signer's hash: salts until one is accepted (extra: candidates)"),
        move || {
            let m = format!("{tag} hash message {i}");
            i += 1;
            let mut salt = vec![0u8; p4.hash.salt_bytes];
            let (c, (_, n)) = timed(|| {
                sample_salt_and_two_squares(&p4.hash, evk, m.as_bytes(), &mut salt, &mut r4)
                    .expect("hash")
            });
            Sample {
                cycles: c,
                extra: Some(n as u64),
            }
        },
    ));
    let mut i = 0usize;
    let mut r2 = rng(&format!("hash2 {tag}"));
    rows.push(row(
        format!("eclipse_{tag}_hash_sign"),
        format!("{e} | the signer's hash: salts until one is accepted (extra: candidates)"),
        move || {
            let m = format!("{tag} hash message {i}");
            i += 1;
            let mut salt = vec![0u8; params.hsq.salt_bytes];
            let (c, (_, _, _, n)) = timed(|| {
                sample_salt_and_squares(&params.hsq, evk, m.as_bytes(), &mut salt, &mut r2)
                    .expect("hash")
            });
            Sample {
                cycles: c,
                extra: Some(n as u64),
            }
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("dim4_{tag}_hash_verify"),
        format!("{v} | the verifier's hash: the membership test on the signature's salt"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs4[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    hash_to_two_squares(&p4.hash, coefficient, evk, m, salt4(s)).expect("member")
                })
                .0,
            )
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_hash_verify"),
        format!("{e} | the verifier's hash: the membership test on the signature's salt"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs[i % runs]);
            i += 1;
            plain(
                timed(|| {
                    hash_to_squares_with(
                        &params.hsq,
                        coefficient,
                        evk,
                        m,
                        salt2(s),
                        Bases::Derived,
                        &mut NoRng,
                    )
                    .expect("member")
                })
                .0,
            )
        },
    ));

    // the strict decoders
    let mut i = 0usize;
    rows.push(row(
        format!("dim4_{tag}_decode"),
        format!("{v} | decoder, signature from bytes (pairing recovery included)"),
        move || {
            let (m, s) = (&msgs[i % runs], &sigs4[i % runs]);
            i += 1;
            let h = hash_to_two_squares(&p4.hash, coefficient, evk, m, salt4(s)).expect("member");
            plain(timed(|| decode4::<L>(p4, key4.dlog_table(), &h.q, s).expect("decode")).0)
        },
    ));
    let mut i = 0usize;
    rows.push(row(
        format!("eclipse_{tag}_decode"),
        format!("{e} | decoder, signature from bytes (pairing recovery included)"),
        move || {
            let s = &sigs[i % runs];
            i += 1;
            plain(timed(|| signature_from_bytes::<L>(params, pk, s).expect("decode")).0)
        },
    ));
}

fn run_block(name: &str, rows: &mut [Row], runs: usize, out: &Path) {
    let t0 = std::time::Instant::now();
    println!("block {name}: {} rows, {runs} rounds", rows.len());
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
        let (mean, median, sd, min, max, extra) = stats(&r.samples);
        let extra = extra.map_or(String::new(), |e| format!("{e:.1}"));
        let line = format!(
            "{}\t{}\t{}\t{mean:.3}\t{median:.3}\t{sd:.3}\t{min:.3}\t{max:.3}\t{extra}",
            r.slug,
            r.label,
            r.samples.len()
        );
        println!("{line}");
        writeln!(summary, "{line}").unwrap();
    }
    println!("block {name}: {:.1} s", t0.elapsed().as_secs_f64());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut runs_i, mut runs_iii, mut runs_v) = (200usize, 60usize, 40usize);
    let mut out = PathBuf::from("dim4-session-out");
    let mut i = 0;
    while i < args.len() {
        let value = || args[i + 1].parse::<usize>().expect("a count");
        match args[i].as_str() {
            "--runs-i" => runs_i = value(),
            "--runs-iii" => runs_iii = value(),
            "--runs-v" => runs_v = value(),
            "--out" => out = PathBuf::from(&args[i + 1]),
            other => panic!("unknown argument {other}"),
        }
        i += 2;
    }
    force_auto_arithmetic();
    std::fs::create_dir_all(&out).expect("out dir");
    println!(
        "dim4 session: rdtsc cycles; field kernels by run-time dispatch: `{}`; runs I/III/V = {runs_i}/{runs_iii}/{runs_v}; out {}",
        arithmetic_backend(),
        out.display()
    );
    let mut summary = File::create(out.join("summary.tsv")).expect("summary");
    writeln!(
        summary,
        "slug\tlabel\tn\tmean_Mcycles\tmedian_Mcycles\tsd\tmin\tmax\tmean_extra"
    )
    .unwrap();
    drop(summary);

    if runs_i > 0 {
        let mut rows = Vec::new();
        level_rows::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>("I", runs_i, &mut rows);
        run_block("level I", &mut rows, runs_i, &out);
    }
    if runs_iii > 0 {
        let mut rows = Vec::new();
        level_rows::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
            "III", runs_iii, &mut rows,
        );
        run_block("level III", &mut rows, runs_iii, &out);
    }
    if runs_v > 0 {
        let mut rows = Vec::new();
        level_rows::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>("V", runs_v, &mut rows);
        run_block("level V", &mut rows, runs_v, &out);
    }
}
