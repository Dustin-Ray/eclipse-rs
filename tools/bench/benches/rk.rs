//! Re-randomisable keys (R02), level I: `RandPK` and `RandSK` of both
//! variants next to key generation, and one `IdealToIsogeny(I_sk)` (the
//! translation `RandSK` spends on regaining the images at `2^f`, which a
//! secret key storing `M_sk` modulo `2^f` would save).
//!
//!     cargo bench -p eclipse-bench --bench rk

#[path = "cycles.rs"]
mod cycles;

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use cycles::Cycles;
use eclipse_rs::id2iso::arbitrary_isogeny_evaluation;
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::params::P324_3 as L;
use std::time::Duration;

const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"criterion-rk")
}

fn rho(i: u64) -> [u8; 32] {
    let mut out = [0u8; 32];
    eclipse_rs::mp::Rng::fill(&mut rng(&format!("rho-{i}")), &mut out);
    out
}

fn suf(c: &mut Criterion<Cycles>) {
    use eclipse_rs::eclipse::{keygen, level1, rand_sk, SecretKey};
    use eclipse_verify::eclipse::rand_pk;
    let level = level1();
    let mut g = c.benchmark_group("RK SUF level I");
    g.sample_size(20).measurement_time(Duration::from_secs(20));
    let mut r = rng("suf");
    g.bench_function(BenchmarkId::new("keygen", "level I"), |b| {
        b.iter(|| keygen::<L, N>(&level, &mut r).unwrap())
    });
    let sk: SecretKey<L, N> = keygen(&level, &mut r).unwrap();
    let mut i = 0u64;
    g.bench_function(BenchmarkId::new("RandPK", "level I"), |b| {
        b.iter(|| {
            i += 1;
            rand_pk(&level.params, &sk.pk, &rho(i)).unwrap()
        })
    });
    g.bench_function(BenchmarkId::new("RandSK", "level I"), |b| {
        b.iter(|| {
            i += 1;
            rand_sk(&level, &sk, &rho(i)).unwrap()
        })
    });
    g.bench_function(BenchmarkId::new("IdealToIsogeny(I_sk)", "level I"), |b| {
        b.iter(|| {
            arbitrary_isogeny_evaluation::<L, N>(&sk.secret_ideal, &level.alg, &level.act, &mut r)
                .unwrap()
        })
    });
    g.finish();
}

fn salt(c: &mut Criterion<Cycles>) {
    use eclipse_rs::salt_prism::{keygen, level1, rand_sk, SecretKey};
    use eclipse_verify::salt_prism::rand_pk;
    let level = level1();
    let mut g = c.benchmark_group("RK salt-PRISM level I");
    g.sample_size(20).measurement_time(Duration::from_secs(20));
    let mut r = rng("salt");
    let sk: SecretKey<L, N> = keygen(&level, &mut r).unwrap();
    let mut i = 0u64;
    g.bench_function(BenchmarkId::new("RandPK", "level I"), |b| {
        b.iter(|| {
            i += 1;
            rand_pk(&level.params, &sk.pk, &rho(i)).unwrap()
        })
    });
    g.bench_function(BenchmarkId::new("RandSK", "level I"), |b| {
        b.iter(|| {
            i += 1;
            rand_sk(&level, &sk, &rho(i)).unwrap()
        })
    });
    g.finish();
}

fn all(c: &mut Criterion<Cycles>) {
    suf(c);
    salt(c);
}

criterion_group! {
    name = benches;
    config = Criterion::default().with_measurement(Cycles);
    targets = all
}
criterion_main!(benches);
