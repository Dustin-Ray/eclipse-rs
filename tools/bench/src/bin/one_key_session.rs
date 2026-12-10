//! The benchmark session of "one key, both roles" at the shared level-I
//! prime (`docs/BENCH.md`, Section 14): every row is sampled `--runs` times
//! (default 1000) round-robin, one sample of each row per round, so that a
//! drift of the machine lands on every row alike; the statistics are
//! printed per row in `rdtsc` megacycles (mean with its 95% interval,
//! median, standard deviation, minimum, maximum). Nothing is asserted on a
//! timing.
//!
//! Rows: ECLIPSE at level I (key generation, signing, verification from
//! bytes cold and under a prepared key, the same cold verification under
//! the forced portable kernels for the fallback's cost); the derivation of
//! the ECLIPSE secret key from each of two MIKE secrets
//! (`SecretKey::from_mike_secret`); the re-encoding of a MIKE public key
//! (`PublicKey::from_mike_bytes`) and the reverse encoding
//! (`to_mike_bytes`); mike_rs's own key generation (the seeded DRBG
//! included) and shared secret at the same set, from the vendored crate.
//! Every ECLIPSE row names its kernel path: the run-time dispatch's choice
//! (assembly when the CPU has BMI2 and ADX), printed once in the header.
//!
//!     cargo run --release -p eclipse-bench --bin one_key_session -- --runs 1000

use eclipse_rs::eclipse::{keygen, level1, sign, Level, SecretKey, SignStats, MAX_PUBLICKEY_BYTES};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes, verify,
    verify_bytes_prepared, PreparedPublicKey, VerifyStats,
};
use eclipse_verify::fp::{arithmetic_backend, force_auto_arithmetic, force_portable_arithmetic};
use eclipse_verify::params::P324_3 as L;
use eclipse_verify::salt_prism::PublicKey;
use mike_rs::mike::MIKE_P324_3;
use sha3::{Digest, Sha3_256};

const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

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
    ShakeRng::new(label.as_bytes(), b"session")
}

/// The seed of a party's MIKE key pair, the one the `mike-compat` tests use.
fn seed(label: &[u8]) -> Vec<u8> {
    let mut s = Sha3_256::digest([b"eclipse-rs mike_compat ".as_slice(), label].concat()).to_vec();
    s.extend_from_slice(&Sha3_256::digest(label)[..16]);
    s
}

/// Time `f` once.
fn timed<T>(f: impl FnOnce() -> T) -> u64 {
    let c0 = rdtsc();
    let out = f();
    let c1 = rdtsc();
    std::hint::black_box(out);
    c1 - c0
}

struct Row {
    label: String,
    run: Box<dyn FnMut() -> u64>,
    samples: Vec<u64>,
}

fn row(label: impl Into<String>, run: impl FnMut() -> u64 + 'static) -> Row {
    Row {
        label: label.into(),
        run: Box::new(run),
        samples: vec![],
    }
}

struct Stats {
    n: usize,
    mean: f64,
    ci: f64,
    median: f64,
    sd: f64,
    min: f64,
    max: f64,
}

fn stats(samples: &[u64]) -> Stats {
    let n = samples.len();
    let xs: Vec<f64> = samples.iter().map(|&c| c as f64 / 1e6).collect();
    let mean = xs.iter().sum::<f64>() / n as f64;
    let var = xs.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (n as f64 - 1.0).max(1.0);
    let sd = var.sqrt();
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
        ci: 1.96 * sd / (n as f64).sqrt(),
        median,
        sd,
        min: sorted[0],
        max: sorted[n - 1],
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut runs = 1000usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--runs" => {
                runs = args[i + 1].parse().expect("runs");
                i += 2;
            }
            other => panic!("unknown argument {other}"),
        }
    }
    force_auto_arithmetic();
    let path: &'static str = if arithmetic_backend().starts_with("x86-64 assembly") {
        "asm (dispatch)"
    } else {
        "portable"
    };
    println!(
        "session: {runs} runs per row, round-robin over the rows; rdtsc megacycles; field kernels by run-time dispatch: `{}`; mike_rs vendored at 0d79121 with the p324_3 set",
        arithmetic_backend()
    );
    let level: &'static Level<N> = Box::leak(Box::new(level1()));
    let params = &level.params;
    let t = params.torsion();
    let set: &'static str = Box::leak(format!("level I, p324_3, 6 limbs, {path}").into_boxed_str());
    let mut rows: Vec<Row> = Vec::new();

    // ECLIPSE rows on a key generated here; `runs` messages signed up front
    let mut r = rng("key");
    let sk: &'static SecretKey<L, N> = Box::leak(Box::new(keygen(level, &mut r).expect("keygen")));
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkn = public_key_to_bytes(&sk.pk, &mut pkbuf);
    let pkb: &'static [u8] = Box::leak(pkbuf[..pkn].to_vec().into_boxed_slice());
    let pk: &'static PublicKey<L> = Box::leak(Box::new(
        public_key_from_bytes::<L>(params, pkb).expect("pk"),
    ));
    let prepared: &'static PreparedPublicKey<L> = Box::leak(Box::new(
        PreparedPublicKey::new(params, pk).expect("prepare"),
    ));
    let msgs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
        (0..runs)
            .map(|i| format!("message {i}").into_bytes())
            .collect(),
    ));
    let sigs: &'static Vec<Vec<u8>> = Box::leak(Box::new(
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
    let mut kr = rng("keygen");
    rows.push(row(format!("ECLIPSE | {set} | keygen"), move || {
        timed(|| keygen::<L, N>(level, &mut kr).expect("keygen"))
    }));
    let mut i = 0usize;
    rows.push(row(format!("ECLIPSE | {set} | sign"), move || {
        let m = &msgs[i % msgs.len()];
        i += 1;
        timed(|| {
            sign::<L, N, ShakeRng>(
                level,
                sk,
                m,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign")
        })
    }));
    let mut i = 0usize;
    let mut vr = rng("verify");
    rows.push(row(
        format!("ECLIPSE | {set} | verify from bytes (cold)"),
        move || {
            let (m, s) = (&msgs[i % msgs.len()], &sigs[i % sigs.len()]);
            i += 1;
            timed(|| {
                let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
                let sig = signature_from_bytes::<L>(params, &pk, s).expect("decode");
                assert!(verify::<L>(
                    params,
                    &pk,
                    &sig,
                    m,
                    &mut vr,
                    &mut VerifyStats::default()
                ))
            })
        },
    ));
    let mut i = 0usize;
    let mut vr = rng("verify prepared");
    rows.push(row(
        format!("ECLIPSE | {set} | verify from bytes (prepared key)"),
        move || {
            let (m, s) = (&msgs[i % msgs.len()], &sigs[i % sigs.len()]);
            i += 1;
            timed(|| {
                assert!(verify_bytes_prepared::<L>(
                    params,
                    prepared,
                    m,
                    s,
                    &mut vr,
                    &mut VerifyStats::default()
                ))
            })
        },
    ));
    let mut i = 0usize;
    let mut vr = rng("verify portable");
    rows.push(row(
        "ECLIPSE | level I, p324_3, 6 limbs, portable (forced) | verify from bytes (cold)",
        move || {
            let (m, s) = (&msgs[i % msgs.len()], &sigs[i % sigs.len()]);
            i += 1;
            force_portable_arithmetic();
            let c = timed(|| {
                let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
                let sig = signature_from_bytes::<L>(params, &pk, s).expect("decode");
                assert!(verify::<L>(
                    params,
                    &pk,
                    &sig,
                    m,
                    &mut vr,
                    &mut VerifyStats::default()
                ))
            });
            force_auto_arithmetic();
            c
        },
    ));

    // the MIKE side: two key pairs from the vendored crate
    let (pk_a, sk_a) = MIKE_P324_3
        .keygen_seeded(&seed(b"alice"))
        .expect("mike keygen");
    let (pk_b, sk_b) = MIKE_P324_3
        .keygen_seeded(&seed(b"bob"))
        .expect("mike keygen");
    let s_a: &'static [u8] = Box::leak(sk_a.encode().to_vec().into_boxed_slice());
    let s_b: &'static [u8] = Box::leak(sk_b.encode().to_vec().into_boxed_slice());
    let pkb_a: &'static [u8] = Box::leak(pk_a.encode().to_vec().into_boxed_slice());
    for (who, s) in [("Alice", s_a), ("Bob", s_b)] {
        rows.push(row(
            format!("derivation SecretKey::from_mike_secret | {set} | {who}"),
            move || timed(|| SecretKey::<L, N>::from_mike_secret(s).expect("derivation")),
        ));
    }
    rows.push(row(
        format!("re-encoding PublicKey::from_mike_bytes | {set} | Alice"),
        move || timed(|| PublicKey::<L>::from_mike_bytes(pkb_a).expect("re-encoding")),
    ));
    let vk_a: &'static PublicKey<L> = Box::leak(Box::new(
        PublicKey::<L>::from_mike_bytes(pkb_a).expect("re-encoding"),
    ));
    rows.push(row(
        format!("reverse encoding PublicKey::to_mike_bytes | {set} | Alice"),
        move || {
            let mut out = [0u8; 2 * 41];
            timed(|| vk_a.to_mike_bytes(&mut out).expect("encoding").len())
        },
    ));
    let mut i = 0u64;
    rows.push(row(
        "mike_rs keygen (seeded DRBG included) | p324_3, e = 228 |",
        move || {
            i += 1;
            let s = seed(format!("session {i}").as_bytes());
            timed(|| MIKE_P324_3.keygen_seeded(&s).expect("mike keygen"))
        },
    ));
    let pk_b: &'static _ = Box::leak(Box::new(pk_b));
    let sk_a: &'static _ = Box::leak(Box::new(sk_a));
    rows.push(row(
        "mike_rs shared secret | p324_3, e = 228 |",
        move || timed(|| sk_a.shared_secret(pk_b).expect("shared secret")),
    ));
    let _ = t;

    for r in rows.iter_mut() {
        (r.run)();
    }
    let t0 = std::time::Instant::now();
    for k in 0..runs {
        for r in rows.iter_mut() {
            let c = (r.run)();
            r.samples.push(c);
        }
        if (k + 1) % 100 == 0 {
            eprintln!(
                "round {} / {runs} ({:.0} s)",
                k + 1,
                t0.elapsed().as_secs_f64()
            );
        }
    }
    println!(
        "sizes | MIKE pk {} B | MIKE secret {} B | ECLIPSE pk {} B | ECLIPSE signature {} B",
        pkb_a.len(),
        s_a.len(),
        pkn,
        sigs[0].len()
    );
    println!();
    println!("| what | set | operation | runs | mean Mcycles | 95% CI | median | sd | min | max |");
    println!("|---|---|---|---|---|---|---|---|---|---|");
    for r in &rows {
        let s = stats(&r.samples);
        println!(
            "| {} | {} | {:.2} | ±{:.2} | {:.2} | {:.2} | {:.2} | {:.2} |",
            r.label, s.n, s.mean, s.ci, s.median, s.sd, s.min, s.max
        );
    }
}
