//! The benchmark suite (criterion, `rdtsc` cycles): key generation, signing
//! and verification of salt-PRISM, ECLIPSE and the SQIsign round-3
//! substrate at levels I, III and V, plus (feature `round2`) salt-PRISM at
//! the round-2 primes. Verification is timed from the encoded signature
//! (decode included). Signing uses the deterministic mode on a fresh
//! message per iteration; a fresh key per iteration for key generation.
//!
//!     cargo bench -p eclipse-bench --bench eclipse -- "level I"
//!     cargo bench -p eclipse-bench --bench eclipse --features round2
//!
//! Criterion writes its reports under `target/criterion` and compares each
//! run against the previous one (`--save-baseline <name>` / `--baseline
//! <name>` for named comparisons).

#[path = "cycles.rs"]
mod cycles;

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, SamplingMode};
use cycles::Cycles;
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rng::NoRng;
use std::time::Duration;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"criterion")
}

fn salt<L: FpBackend + PrimePrecomp, const N: usize>(
    c: &mut Criterion<Cycles>,
    level: &eclipse_rs::salt_prism::Level<N>,
    name: &str,
) {
    use eclipse_rs::salt_prism::{keygen, sign, SecretKey, SignStats};
    use eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::salt_prism::{signature_from_bytes, signature_to_bytes, verify};
    let params = &level.params;
    let mut g = c.benchmark_group(format!("salt-PRISM {name}"));
    g.sample_size(20).measurement_time(Duration::from_secs(20));
    let mut r = rng(name);
    g.bench_function(BenchmarkId::new("keygen", name), |b| {
        b.iter(|| keygen::<L, N>(level, &mut r).unwrap())
    });
    let sk: SecretKey<L, N> = keygen(level, &mut r).unwrap();
    let mut i = 0u64;
    // 1000 samples of one signing each (flat sampling with a measurement
    // time criterion cannot meet at one iteration per sample, so it takes
    // exactly one); mean, median and maximum are read from its sample.json
    // by session_table.py. criterion warns about the time; that is expected.
    g.sampling_mode(SamplingMode::Flat)
        .sample_size(1000)
        .measurement_time(Duration::from_millis(1));
    g.bench_function(BenchmarkId::new("sign", name), |b| {
        b.iter(|| {
            i += 1;
            sign::<L, N, ShakeRng>(
                level,
                &sk,
                &i.to_le_bytes(),
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .unwrap()
        })
    });
    let msg = b"criterion";
    let sig = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let n = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..n].to_vec();
    g.sampling_mode(SamplingMode::Auto)
        .sample_size(100)
        .measurement_time(Duration::from_secs(10));
    g.bench_function(
        BenchmarkId::new(format!("verify from bytes ({n} B)"), name),
        |b| {
            b.iter(|| {
                let mut vr = rng("v");
                let d = signature_from_bytes::<L>(params, &bytes).unwrap();
                assert!(verify(params, &sk.pk, &d, msg, &mut vr));
            })
        },
    );
    g.finish();
}

fn suf<L: FpBackend + PrimePrecomp, const N: usize>(
    c: &mut Criterion<Cycles>,
    level: &eclipse_rs::eclipse::Level<N>,
    group: &str,
    name: &str,
) {
    use eclipse_rs::eclipse::{keygen, sign, SecretKey, SignStats};
    use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::eclipse::{
        signature_from_bytes, signature_to_bytes, verify, verify_bytes_prepared,
        verify_bytes_prepared_with, verify_with, PreparedPublicKey, VerifyOptions, VerifyStats,
    };
    let params = &level.params;
    let mut g = c.benchmark_group(format!("{group} {name}"));
    g.sample_size(20).measurement_time(Duration::from_secs(20));
    let mut r = rng(name);
    g.bench_function(BenchmarkId::new("keygen", name), |b| {
        b.iter(|| keygen::<L, N>(level, &mut r).unwrap())
    });
    let sk: SecretKey<L, N> = keygen(level, &mut r).unwrap();
    let mut i = 0u64;
    // 1000 samples of one signing each (flat sampling with a measurement
    // time criterion cannot meet at one iteration per sample, so it takes
    // exactly one); mean, median and maximum are read from its sample.json
    // by session_table.py. criterion warns about the time; that is expected.
    g.sampling_mode(SamplingMode::Flat)
        .sample_size(1000)
        .measurement_time(Duration::from_millis(1));
    g.bench_function(BenchmarkId::new("sign", name), |b| {
        b.iter(|| {
            i += 1;
            sign::<L, N, ShakeRng>(
                level,
                &sk,
                &i.to_le_bytes(),
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .unwrap()
        })
    });
    let msg = b"criterion";
    let sig = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let n = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..n].to_vec();
    g.sampling_mode(SamplingMode::Auto)
        .sample_size(100)
        .measurement_time(Duration::from_secs(10));
    g.bench_function(
        BenchmarkId::new(format!("verify from bytes ({n} B)"), name),
        |b| {
            b.iter(|| {
                let mut vr = rng("v");
                let d = signature_from_bytes::<L>(params, &sk.pk, &bytes).unwrap();
                assert!(verify(
                    params,
                    &sk.pk,
                    &d,
                    msg,
                    &mut vr,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    // P25: the same signature under a prepared key, decoded and verified in
    // one pass
    let ppk = PreparedPublicKey::new(params, &sk.pk).unwrap();
    g.bench_function(
        BenchmarkId::new(format!("verify from bytes, prepared key ({n} B)"), name),
        |b| {
            b.iter(|| {
                let mut vr = rng("v");
                assert!(verify_bytes_prepared(
                    params,
                    &ppk,
                    msg,
                    &bytes,
                    &mut vr,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    // the return trip by a second chain (derived bases, as shipped), cold
    // and under the prepared key
    g.bench_function(
        BenchmarkId::new("verify from bytes, second chain", name),
        |b| {
            b.iter(|| {
                let d = signature_from_bytes::<L>(params, &sk.pk, &bytes).unwrap();
                assert!(verify_with(
                    params,
                    &sk.pk,
                    &d,
                    msg,
                    &mut NoRng,
                    &VerifyOptions::DEFAULT.second_chain(),
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.bench_function(
        BenchmarkId::new("verify from bytes, prepared key, second chain", name),
        |b| {
            b.iter(|| {
                assert!(verify_bytes_prepared_with(
                    params,
                    &ppk,
                    msg,
                    &bytes,
                    &mut NoRng,
                    &VerifyOptions::DEFAULT.second_chain(),
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.finish();
}

fn sqisign<L: FpBackend + PrimePrecomp, const N: usize>(
    c: &mut Criterion<Cycles>,
    params: &eclipse_substrate_check::params::Params<N>,
    name: &str,
) {
    use eclipse_substrate_check::protocol::{
        keygen, sign, verify, verify_prepared, PreparedPublicKey,
    };
    let mut g = c.benchmark_group(format!("SQIsign v3 (Rust substrate) {name}"));
    g.sample_size(20).measurement_time(Duration::from_secs(20));
    let mut r = rng(name);
    g.bench_function(BenchmarkId::new("keygen", name), |b| {
        b.iter(|| keygen::<L, N>(params, &mut r).unwrap())
    });
    let (pk, sk) = keygen::<L, N>(params, &mut r).unwrap();
    let mut i = 0u64;
    // 1000 samples of one signing each (flat sampling with a measurement
    // time criterion cannot meet at one iteration per sample, so it takes
    // exactly one); mean, median and maximum are read from its sample.json
    // by session_table.py. criterion warns about the time; that is expected.
    g.sampling_mode(SamplingMode::Flat)
        .sample_size(1000)
        .measurement_time(Duration::from_millis(1));
    g.bench_function(BenchmarkId::new("sign", name), |b| {
        b.iter(|| {
            i += 1;
            sign::<L, N>(params, &pk, &sk, &i.to_le_bytes(), &mut r).unwrap()
        })
    });
    let msg = b"criterion";
    let sig = sign::<L, N>(params, &pk, &sk, msg, &mut r).unwrap();
    g.sampling_mode(SamplingMode::Auto)
        .sample_size(100)
        .measurement_time(Duration::from_secs(10));
    g.bench_function(BenchmarkId::new("verify", name), |b| {
        b.iter(|| assert!(verify::<L, N>(params, &pk, &sig, msg)))
    });
    // P25: the key's canonical basis prepared once, as ECLIPSE's prepared
    // key, so that the two verifiers compare on equal terms
    let key = PreparedPublicKey::new(params, &pk).unwrap();
    g.bench_function(BenchmarkId::new("verify, prepared key", name), |b| {
        b.iter(|| assert!(verify_prepared::<L, N>(params, &key, &sig, msg)))
    });
    g.finish();
}

fn all(c: &mut Criterion<Cycles>) {
    eprintln!(
        "field arithmetic: {}",
        eclipse_substrate_check::arithmetic_from_env()
    );
    use eclipse_verify::params::{P324_3, P374_117, P500_27, P664_17};
    suf::<P374_117, { eclipse_rs::precomp::p374_117::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::mike_rigorous_l1(),
        "SUF on MIKE rigorous p374_117",
        "level I",
    );
    salt::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::salt_prism::level1(),
        "level I",
    );
    suf::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level1(),
        "SUF",
        "level I",
    );
    suf::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level1_chain(),
        "SUF chain profile",
        "level I",
    );
    sqisign::<P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        c,
        &eclipse_substrate_check::params::level1(),
        "level I",
    );
    salt::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::salt_prism::level3(),
        "level III",
    );
    suf::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level3(),
        "SUF",
        "level III",
    );
    suf::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level3_chain(),
        "SUF chain profile",
        "level III",
    );
    sqisign::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        c,
        &eclipse_substrate_check::params::level3(),
        "level III",
    );
    salt::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::salt_prism::level5(),
        "level V",
    );
    suf::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level5(),
        "SUF",
        "level V",
    );
    suf::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        c,
        &eclipse_rs::eclipse::level5_chain(),
        "SUF chain profile",
        "level V",
    );
    sqisign::<P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        c,
        &eclipse_substrate_check::params::level5(),
        "level V",
    );
    #[cfg(feature = "round2")]
    {
        use eclipse_verify::params::{P248_5, P376_65};
        salt::<P248_5, { eclipse_rs::precomp::p248_5::IBZ_NLIMBS }>(
            c,
            &eclipse_rs::salt_prism::level1_round2(),
            "round-2 level I (p248_5)",
        );
        salt::<P376_65, { eclipse_rs::precomp::p376_65::IBZ_NLIMBS }>(
            c,
            &eclipse_rs::salt_prism::level3_round2(),
            "round-2 level III (p376_65)",
        );
        salt::<P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
            c,
            &eclipse_rs::salt_prism::level5_round2(),
            "round-2 level V (p500_27)",
        );
    }
}

criterion_group! {
    name = benches;
    config = Criterion::default().with_measurement(Cycles);
    targets = all
}
criterion_main!(benches);
