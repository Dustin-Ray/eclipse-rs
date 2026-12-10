//! mike_rs at its own level-I prime and at ECLIPSE's, in `rdtsc` cycles
//! (`docs/BENCH.md`, Section 14.1): key generation (seeded DRBG included)
//! and shared secret. `MIKE_I` is MIKE's fast set by default and its
//! rigorous set with `--features conservative`; `MIKE_P324_3` is the set
//! added to the vendored crate.
//!
//!     cargo bench -p eclipse-bench --bench mike
//!     cargo bench -p eclipse-bench --bench mike --features conservative

mod cycles;

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use cycles::Cycles;
use mike_rs::mike::{MIKE_I, MIKE_P324_3};
use sha3::{Digest, Sha3_256};
use std::time::Duration;

fn seed(label: &[u8]) -> Vec<u8> {
    let mut s = Sha3_256::digest([b"eclipse-rs mike_compat ".as_slice(), label].concat()).to_vec();
    s.extend_from_slice(&Sha3_256::digest(label)[..16]);
    s
}

macro_rules! set {
    ($g:expr, $mike:expr, $name:expr) => {{
        let mut i = 0u64;
        $g.bench_function(
            BenchmarkId::new("keygen (seeded DRBG included)", $name),
            |b| {
                b.iter(|| {
                    i += 1;
                    $mike
                        .keygen_seeded(&seed(format!("bench {i}").as_bytes()))
                        .unwrap()
                })
            },
        );
        let (_, sk_a) = $mike.keygen_seeded(&seed(b"alice")).unwrap();
        let (pk_b, _) = $mike.keygen_seeded(&seed(b"bob")).unwrap();
        $g.bench_function(BenchmarkId::new("shared secret", $name), |b| {
            b.iter(|| sk_a.shared_secret(&pk_b).unwrap())
        });
    }};
}

fn all(c: &mut Criterion<Cycles>) {
    let own = if cfg!(feature = "conservative") {
        "MIKE rigorous I, 117*2^374-1, e=372"
    } else {
        "MIKE fast I, 633*2^308-1, e=228"
    };
    let mut g = c.benchmark_group("mike_rs");
    g.sample_size(100).measurement_time(Duration::from_secs(20));
    set!(g, MIKE_I, own);
    set!(g, MIKE_P324_3, "ECLIPSE level I, 3*2^324-1, e=228");
    g.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default().with_measurement(Cycles);
    targets = all
}
criterion_main!(benches);
