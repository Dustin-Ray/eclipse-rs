//! `eclipse-bench`: the phase profiler of signing and verification (P19
//! A1/A2): the signing pipeline is replayed phase by phase on the real
//! signing stream and verification is split into decoding, hash membership
//! and the isogeny check (`profile.rs`); the last row of each block is the
//! real routine. Medians, means, minima and maxima in `rdtsc` cycles.
//!
//! Usage: eclipse-bench [--runs N] [--levels 1,3,5] [--schemes salt,suf]
//!
//! The benchmark suite itself is criterion: `cargo bench -p eclipse-bench`
//! (`benches/eclipse.rs`, all schemes and levels, `rdtsc` cycles as the
//! measurement; `benches/verify.rs`, the level I verifiers in detail).

use eclipse_rs::mp::ShakeRng;

mod profile;

pub(crate) fn rdtsc() -> u64 {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::x86_64::_rdtsc()
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        0
    }
}

pub(crate) struct Sample {
    pub(crate) cycles: Vec<u64>,
}

impl Sample {
    pub(crate) fn new() -> Self {
        Self { cycles: vec![] }
    }
}

pub(crate) fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"bench")
}

/// `--throughput [items] [threads]`: verifications per second of the batch
/// entry point at level I (P25), on one thread and on `threads` threads
/// (default: the machine's), over `items` signatures (default 256) under
/// eight prepared keys. Wall-clock seconds and `rdtsc` cycles per
/// verification.
fn throughput(args: &[String]) {
    use eclipse_rs::eclipse::{keygen, level1, sign, SecretKey, SignStats, MAX_PUBLICKEY_BYTES};
    use eclipse_rs::salt_prism::SaltMode;
    use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::eclipse::{
        public_key_from_bytes, public_key_to_bytes, signature_to_bytes, verify_batch, BatchItem,
        PreparedPublicKey,
    };
    use eclipse_verify::params::P324_3 as L;
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    let items: usize = args.first().and_then(|a| a.parse().ok()).unwrap_or(256);
    let threads: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    });
    let level = level1();
    let params = &level.params;
    let mut r = rng("throughput");
    let keys = 8usize;
    let mut prepared = Vec::new();
    let mut sigs: Vec<(usize, Vec<u8>, Vec<u8>)> = Vec::new();
    for k in 0..keys {
        let sk: SecretKey<L, N> = keygen(&level, &mut r).expect("keygen");
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let n = public_key_to_bytes(&sk.pk, &mut pkbuf);
        let pk = public_key_from_bytes::<L>(params, &pkbuf[..n]).expect("pk");
        prepared.push(PreparedPublicKey::new(params, &pk).expect("prepare"));
        for m in 0..items.div_ceil(keys) {
            let msg = format!("throughput key {k} message {m}").into_bytes();
            let sig = sign::<L, N, ShakeRng>(
                &level,
                &sk,
                &msg,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign");
            let mut buf = [0u8; MAX_SIGNATURE_BYTES];
            let sn = signature_to_bytes(params, &sig, &mut buf).expect("encode");
            sigs.push((k, msg, buf[..sn].to_vec()));
        }
    }
    sigs.truncate(items);
    let batch: Vec<BatchItem<'_, L>> = sigs
        .iter()
        .map(|(k, msg, bytes)| BatchItem {
            key: &prepared[*k],
            msg,
            signature: bytes,
        })
        .collect();
    let run = |nthreads: usize| -> (f64, u64) {
        let chunk = batch.len().div_ceil(nthreads);
        let start = std::time::Instant::now();
        let c0 = rdtsc();
        let accepted: usize = std::thread::scope(|s| {
            let handles: Vec<_> = batch
                .chunks(chunk)
                .enumerate()
                .map(|(i, part)| {
                    s.spawn(move || {
                        let mut out = vec![false; part.len()];
                        let mut vr = rng(&format!("thread {i}"));
                        verify_batch(params, part, &mut out, &mut vr)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().expect("thread")).sum()
        });
        let cycles = rdtsc() - c0;
        let secs = start.elapsed().as_secs_f64();
        assert_eq!(accepted, batch.len(), "every signature verifies");
        (secs, cycles)
    };
    // warm-up, then the two measurements
    let _ = run(1);
    let (s1, c1) = run(1);
    let (sn, _) = run(threads);
    println!("| level I, batch of {items} under {keys} prepared keys | verifications per second | cycles per verification |");
    println!("|---|---|---|");
    println!(
        "| one thread | {:.0} | {:.2} Mcycles |",
        items as f64 / s1,
        c1 as f64 / items as f64 / 1e6
    );
    println!("| {threads} threads | {:.0} | |", items as f64 / sn);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut runs = 100usize;
    let mut levels: Vec<String> = vec!["1".into(), "3".into(), "5".into()];
    let mut schemes: Vec<String> = vec!["salt".into(), "suf".into()];
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--profile" => {
                i += 1;
            }
            "--runs" => {
                runs = args[i + 1].parse().expect("runs");
                i += 2;
            }
            "--levels" => {
                levels = args[i + 1].split(',').map(|s| s.to_string()).collect();
                i += 2;
            }
            "--schemes" => {
                schemes = args[i + 1].split(',').map(|s| s.to_string()).collect();
                i += 2;
            }
            "--throughput" => {
                throughput(&args[i + 1..]);
                return;
            }
            other => panic!("unknown argument {other}"),
        }
    }
    println!(
        "field arithmetic: {}\n",
        eclipse_substrate_check::arithmetic_from_env()
    );
    let mut out = profile::header();
    println!("{}", out.join("\n"));
    out.clear();
    for scheme in &schemes {
        for lv in &levels {
            let lv: u32 = lv.parse().expect("level");
            match (scheme.as_str(), lv) {
                ("salt", 1) => profile::profile_salt::<
                    eclipse_verify::params::P324_3,
                    { eclipse_rs::precomp::p324_3::IBZ_NLIMBS },
                >(
                    &eclipse_rs::salt_prism::level1(),
                    "salt-PRISM I",
                    runs,
                    &mut out,
                ),
                ("salt", 3) => profile::profile_salt::<
                    eclipse_verify::params::P500_27,
                    { eclipse_rs::precomp::p500_27::IBZ_NLIMBS },
                >(
                    &eclipse_rs::salt_prism::level3(),
                    "salt-PRISM III",
                    runs,
                    &mut out,
                ),
                ("salt", 5) => profile::profile_salt::<
                    eclipse_verify::params::P664_17,
                    { eclipse_rs::precomp::p664_17::IBZ_NLIMBS },
                >(
                    &eclipse_rs::salt_prism::level5(),
                    "salt-PRISM V",
                    runs,
                    &mut out,
                ),
                ("suf", 1) => profile::profile_suf::<
                    eclipse_verify::params::P324_3,
                    { eclipse_rs::precomp::p324_3::IBZ_NLIMBS },
                >(
                    &eclipse_rs::eclipse::level1(), "ECLIPSE I", runs, &mut out
                ),
                ("suf", 3) => profile::profile_suf::<
                    eclipse_verify::params::P500_27,
                    { eclipse_rs::precomp::p500_27::IBZ_NLIMBS },
                >(
                    &eclipse_rs::eclipse::level3(),
                    "ECLIPSE III",
                    runs,
                    &mut out,
                ),
                ("suf", 5) => profile::profile_suf::<
                    eclipse_verify::params::P664_17,
                    { eclipse_rs::precomp::p664_17::IBZ_NLIMBS },
                >(
                    &eclipse_rs::eclipse::level5(), "ECLIPSE V", runs, &mut out
                ),
                (s, l) => eprintln!("skipping {s} level {l} (no profile)"),
            }
            eprintln!("{} level {} profiled", scheme, lv);
            // rows as they come, so a partial run keeps its results
            if !out.is_empty() {
                println!("{}", out.join("\n"));
                out.clear();
            }
        }
    }
}
