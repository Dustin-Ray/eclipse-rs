//! Field-layer cycle counts (P25 lever 1, P26): `Fp` and `Fp2` addition,
//! subtraction, multiplication, squaring, inversion and square root on the
//! three round-3 primes, and the x-only curve operations built from them
//! at level I.

use criterion::{black_box, criterion_group, criterion_main, Criterion};
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::ec::point::{xadd, xdbl_a24};
use eclipse_verify::ec::{EcCurve, EcPoint};
use eclipse_verify::fp::{Fp, Fp2, FpBackend};
use eclipse_verify::params::{P324_3, P500_27, P664_17};
use eclipse_verify::rng::Rng;

mod cycles;
use cycles::Cycles;

/// A random element from `2 enc` reduced bytes (`enc` the encoded length).
fn random_fp2<L: FpBackend>(r: &mut ShakeRng, enc: usize) -> Fp2<L> {
    let mut bytes = [0u8; 2 * 84];
    assert!(r.fill(&mut bytes[..2 * enc]));
    Fp2 {
        re: Fp::<L>::decode_reduce(&bytes[..enc]),
        im: Fp::<L>::decode_reduce(&bytes[enc..2 * enc]),
    }
}

/// The field operations of one prime.
fn ops<L: FpBackend>(c: &mut Criterion<Cycles>, label: &str, enc: usize) {
    let mut r = ShakeRng::new(b"field bench", b"fld");
    let a = random_fp2::<L>(&mut r, enc);
    let b = random_fp2::<L>(&mut r, enc);
    let mut g = c.benchmark_group(label);
    g.sample_size(200);
    g.bench_function("Fp add", |bn| {
        bn.iter(|| black_box(&a).re.add(&black_box(&b).re))
    });
    g.bench_function("Fp sub", |bn| {
        bn.iter(|| black_box(&a).re.sub(&black_box(&b).re))
    });
    g.bench_function("Fp2 add", |bn| bn.iter(|| black_box(&a).add(black_box(&b))));
    g.bench_function("Fp2 sub", |bn| bn.iter(|| black_box(&a).sub(black_box(&b))));
    g.bench_function("Fp mul", |bn| {
        bn.iter(|| black_box(&a).re.mul(&black_box(&b).re))
    });
    g.bench_function("Fp sqr", |bn| bn.iter(|| black_box(&a).re.sqr()));
    g.bench_function("Fp2 mul", |bn| bn.iter(|| black_box(&a).mul(black_box(&b))));
    g.bench_function("Fp2 sqr", |bn| bn.iter(|| black_box(&a).sqr()));
    // dependent chains: the latency of one operation, comparable to a C
    // harness of the same shape on the reference's field library
    g.bench_function("Fp mul, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).re.clone();
            for _ in 0..1000 {
                x = x.mul(&b.re);
            }
            x
        })
    });
    // the same chain on the backend's limb arrays, without the `Fp`
    // wrapper's output allocation and moves: the kernel's own cost
    g.bench_function("Fp mul via backend, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x: hybrid_array::Array<u64, L::FpLimbs> =
                hybrid_array::Array::try_from(black_box(&a).re.as_limbs()).unwrap();
            let y: hybrid_array::Array<u64, L::FpLimbs> =
                hybrid_array::Array::try_from(b.re.as_limbs()).unwrap();
            let mut t = x.clone();
            for _ in 0..500 {
                L::mul(&mut t, &x, &y);
                L::mul(&mut x, &t, &y);
            }
            x
        })
    });
    // P28: the same chain through the in-place operations
    g.bench_function("Fp mul in place, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).re.clone();
            for _ in 0..1000 {
                x.mul_assign(&b.re);
            }
            x
        })
    });
    g.bench_function("Fp2 mul in place, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).clone();
            for _ in 0..1000 {
                x.mul_assign(&b);
            }
            x
        })
    });
    g.bench_function("Fp2 sqr in place, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).clone();
            for _ in 0..1000 {
                x.sqr_assign();
            }
            x
        })
    });
    g.bench_function("Fp2 mul, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).clone();
            for _ in 0..1000 {
                x = x.mul(&b);
            }
            x
        })
    });
    g.bench_function("Fp2 sqr, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).clone();
            for _ in 0..1000 {
                x = x.sqr();
            }
            x
        })
    });
    g.bench_function("Fp2 add, chain of 1000", |bn| {
        bn.iter(|| {
            let mut x = black_box(&a).clone();
            for _ in 0..1000 {
                x = x.add(&b);
            }
            x
        })
    });
    g.bench_function("Fp2 inv", |bn| bn.iter(|| black_box(&a).inv()));
    g.bench_function("Fp2 sqrt", |bn| bn.iter(|| black_box(&a).sqr().sqrt()));
    g.bench_function("Fp2 is_square", |bn| bn.iter(|| black_box(&a).is_square()));
    g.finish();
}

/// The codomain computation, one point evaluation and one doubling of a
/// generic `(2,2)`-step on random theta points (the formulas do not care
/// whether the points are torsion points; a zero coordinate would, so the
/// random points are drawn until the step accepts them).
fn theta_step<L: FpBackend>(c: &mut Criterion<Cycles>, label: &str, enc: usize) {
    use eclipse_verify::theta::isogeny::theta_isogeny_compute;
    use eclipse_verify::theta::ThetaPoint;
    let mut r = ShakeRng::new(b"theta bench", b"tht");
    let mut pt = || ThetaPoint {
        x: random_fp2::<L>(&mut r, enc),
        y: random_fp2::<L>(&mut r, enc),
        z: random_fp2::<L>(&mut r, enc),
        t: random_fp2::<L>(&mut r, enc),
    };
    let (t1, t2, p) = loop {
        let (t1, t2, p) = (pt(), pt(), pt());
        if theta_isogeny_compute(&t1, &t2, false, false).is_some() {
            break (t1, t2, p);
        }
    };
    let step = theta_isogeny_compute(&t1, &t2, false, false).unwrap();
    let mut structure = step.codomain.clone();
    let mut g = c.benchmark_group(label);
    g.sample_size(200);
    // unchecked: random points are not an isotropic kernel, and the check
    // is two multiplications on top of the eight
    g.bench_function("codomain (compute, unchecked)", |bn| {
        bn.iter(|| theta_isogeny_compute(black_box(&t1), black_box(&t2), false, false).unwrap())
    });
    g.bench_function("eval one point", |bn| {
        bn.iter(|| step.eval(black_box(&p), true))
    });
    g.bench_function("double one point", |bn| {
        bn.iter(|| structure.double(black_box(&p)))
    });
    g.bench_function("eval in place, one point", |bn| {
        bn.iter(|| {
            let mut q = black_box(&p).clone();
            step.eval_assign(&mut q, true);
            q
        })
    });
    g.bench_function("double in place, one point", |bn| {
        bn.iter(|| {
            let mut q = black_box(&p).clone();
            structure.double_assign(&mut q);
            q
        })
    });
    g.bench_function("eval in place, chain of 100 on one point", |bn| {
        bn.iter(|| {
            let mut q = black_box(&p).clone();
            for _ in 0..100 {
                step.eval_assign(&mut q, true);
            }
            q
        })
    });
    g.bench_function("eval, chain of 100 on one point", |bn| {
        bn.iter(|| {
            let mut q = black_box(&p).clone();
            for _ in 0..100 {
                q = step.eval(&q, true);
            }
            q
        })
    });
    g.finish();
}

fn field(c: &mut Criterion<Cycles>) {
    eprintln!(
        "field arithmetic: {}",
        eclipse_substrate_check::arithmetic_from_env()
    );
    ops::<P324_3>(c, "field level I (p324_3)", 41);
    ops::<P500_27>(c, "field level III (p500_27)", 64);
    ops::<P664_17>(c, "field level V (p664_17)", 84);

    // P28: the (2,2)-step's pieces on random theta points, levels I and V,
    // the per-step baseline the in-place rewrite is measured against
    theta_step::<P324_3>(c, "theta level I (p324_3)", 41);
    theta_step::<P664_17>(c, "theta level V (p664_17)", 84);

    // curve operations on a random supersingular-looking Montgomery curve
    // (the formulas do not care whether the curve is supersingular), level I
    type L = P324_3;
    let mut r = ShakeRng::new(b"field bench", b"crv");
    let a = random_fp2::<L>(&mut r, 41);
    let mut curve = EcCurve::<L>::from_a(&a).expect("curve");
    curve.normalize_a24();
    let p = EcPoint::new(random_fp2::<L>(&mut r, 41), random_fp2::<L>(&mut r, 41));
    let q = EcPoint::new(random_fp2::<L>(&mut r, 41), random_fp2::<L>(&mut r, 41));
    let pq = EcPoint::new(random_fp2::<L>(&mut r, 41), random_fp2::<L>(&mut r, 41));
    let mut g = c.benchmark_group("curve level I (p324_3)");
    g.sample_size(200);
    g.bench_function("xDBL (A24 normalised)", |bn| {
        bn.iter(|| xdbl_a24(black_box(&p), &curve.a24, true))
    });
    g.bench_function("xADD", |bn| {
        bn.iter(|| xadd(black_box(&p), black_box(&q), black_box(&pq)))
    });
    g.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default().with_measurement(Cycles);
    targets = field
}
criterion_main!(benches);
