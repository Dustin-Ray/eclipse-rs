//! dudect timing-leak tests of the primitives on the signing path (P17),
//! level I. Each bench times one primitive on two input classes, Left (a
//! fixed input) and Right (a fresh random input of the same size), and the
//! framework reports Welch's t statistic between the two timing
//! distributions; |t| above about 4.5 after enough samples is a leak. The
//! primitives documented as variable time (integer division, gcd, modular
//! inversion) are included as expected leaks, next to a positive control
//! (an early-exit comparison), so that the harness is seen to detect what
//! it should. SECURITY.md records the results.
//!
//! Run: `cargo run --release -p eclipse-ct-bench` (all benches, one pass) or
//! `-- --continuous <name>` for one bench until interrupted;
//! `ECLIPSE_FORCE_PORTABLE=1` runs the field primitives on the portable
//! kernels of the x86-64 backends instead of the assembly (P26).

use dudect_bencher::{ctbench_main, BenchRng, Class, CtRunner};
use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_rs::quat::lll::applications::reduce_basis;
use eclipse_rs::quat::QuatIdeal;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::pairing::weil;
use eclipse_verify::ec::point::{ec_biscalar_mul, ec_mul};
use eclipse_verify::ec::{EcBasis, EcCurve};
use eclipse_verify::fp::{Fp, Fp2};
use eclipse_verify::params::P324_3 as L;
use eclipse_verify::theta::isogeny::theta_isogeny_compute;
use eclipse_verify::theta::ThetaPoint;
use rand::{Rng, RngExt, SeedableRng};

const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
const SAMPLES: usize = 20_000;

fn fp2_random(rng: &mut BenchRng) -> Fp2<L> {
    let mut b = [0u8; 84];
    rng.fill_bytes(&mut b[..]);
    Fp2 {
        re: Fp::<L>::decode_reduce(&b[..42]),
        im: Fp::<L>::decode_reduce(&b[42..]),
    }
}

/// The field kernels under test: the detected ones (assembly on this
/// box) unless `ECLIPSE_FORCE_PORTABLE=1`, which selects the portable
/// kernels of the x86-64 backends (P26). Printed once.
fn kernels_from_env() {
    use std::sync::Once;
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        if std::env::var("ECLIPSE_FORCE_PORTABLE").is_ok_and(|v| v == "1") {
            eclipse_verify::fp::force_portable_arithmetic();
        }
        eprintln!(
            "field arithmetic: {}",
            eclipse_verify::fp::arithmetic_backend()
        );
    });
}

fn fp2_fixed() -> Fp2<L> {
    let mut b = [0u8; 84];
    for (i, x) in b.iter_mut().enumerate() {
        *x = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    Fp2 {
        re: Fp::<L>::decode_reduce(&b[..42]),
        im: Fp::<L>::decode_reduce(&b[42..]),
    }
}

fn class(rng: &mut BenchRng) -> Class {
    if rng.random::<bool>() {
        Class::Left
    } else {
        Class::Right
    }
}

fn pick<T: Clone>(class: Class, fixed: &T, random: T) -> T {
    match class {
        Class::Left => fixed.clone(),
        Class::Right => random,
    }
}

fn fp2_mul(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let fixed = fp2_fixed();
    let other = fp2_fixed().sqr();
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, fp2_random(rng));
        runner.run_one(c, || x.mul(&other));
    }
}

/// P28: the in-place product, the kernel storing into its own input.
fn fp2_mul_in_place(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let fixed = fp2_fixed();
    let other = fp2_fixed().sqr();
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, fp2_random(rng));
        runner.run_one(c, || {
            let mut y = x.clone();
            y.mul_assign(&other);
            y
        });
    }
}

fn fp2_inv(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let fixed = fp2_fixed();
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, fp2_random(rng));
        runner.run_one(c, || x.inv());
    }
}

fn fp2_sqrt(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let fixed = fp2_fixed().sqr();
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, fp2_random(rng).sqr());
        runner.run_one(c, || x.sqrt());
    }
}

/// A public curve with its hint basis of `E[2^f]`.
fn curve_and_basis() -> (EcCurve<L>, EcBasis<L>) {
    let mut r = ShakeRng::new(b"ct-bench curve", b"ctb");
    let level = eclipse_rs::salt_prism::level1();
    let sk: eclipse_rs::salt_prism::SecretKey<L, N> =
        eclipse_rs::salt_prism::keygen(&level, &mut r).expect("keygen");
    let mut curve = sk.pk.curve.clone();
    let f = <L as eclipse_verify::params::Prime>::TWO_ADIC_EXPONENT;
    let b = ec_curve_to_basis_2f_from_hint(&mut curve, f, sk.pk.hint).expect("basis");
    (curve, b)
}

fn scalar_random(rng: &mut BenchRng, bits: usize) -> [u64; 6] {
    let mut k = [0u64; 6];
    for w in k.iter_mut().take(bits.div_ceil(64)) {
        *w = rng.random::<u64>();
    }
    if bits % 64 != 0 {
        k[bits / 64] &= (1u64 << (bits % 64)) - 1;
    }
    k
}

/// The Montgomery ladder on a secret scalar (`matrix_application` and the
/// signature points use its biladder).
fn ec_ladder(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let (curve, b) = curve_and_basis();
    let fixed = scalar_random(&mut BenchRng::from_seed([7u8; 32]), 194);
    for _ in 0..SAMPLES / 10 {
        let c = class(rng);
        let k = pick(c, &fixed, scalar_random(rng, 194));
        let cv = curve.clone();
        runner.run_one(c, || ec_mul(&b.p, &k, 194, &mut cv.clone()));
    }
}

fn ec_biladder(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let (curve, b) = curve_and_basis();
    let fixed = (
        scalar_random(&mut BenchRng::from_seed([8u8; 32]), 324),
        scalar_random(&mut BenchRng::from_seed([9u8; 32]), 324),
    );
    for _ in 0..SAMPLES / 10 {
        let c = class(rng);
        let (k1, k2) = pick(
            c,
            &fixed,
            (scalar_random(rng, 324), scalar_random(rng, 324)),
        );
        runner.run_one(c, || ec_biscalar_mul(&k1, &k2, 324, &b, &curve));
    }
}

/// The Weil pairing on the images of a secret scalar multiple (key
/// generation's change of basis pairs secret basis images).
fn weil_pairing(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let (mut curve, b) = curve_and_basis();
    let f = <L as eclipse_verify::params::Prime>::TWO_ADIC_EXPONENT;
    let fixed_k = scalar_random(&mut BenchRng::from_seed([10u8; 32]), 324);
    let fixed_p = ec_mul(&b.p, &fixed_k, 324, &mut curve);
    for _ in 0..SAMPLES / 20 {
        let c = class(rng);
        let p = match c {
            Class::Left => fixed_p.clone(),
            Class::Right => {
                let k = scalar_random(rng, 324);
                ec_mul(&b.p, &k, 324, &mut curve)
            }
        };
        // P - Q is not needed exactly for timing purposes: use the basis difference
        let cv = curve.clone();
        runner.run_one(c, || weil(f, &p, &b.q, &b.pmq, &mut cv.clone()));
    }
}

/// One generic `(2,2)`-step on theta points (the chains of the
/// ideal-to-isogeny translation run on secret kernels).
fn theta_step(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let fixed = (
        ThetaPoint::new(
            fp2_fixed(),
            fp2_fixed().sqr(),
            fp2_fixed().inv(),
            fp2_fixed().neg(),
        ),
        ThetaPoint::new(
            fp2_fixed().sqr(),
            fp2_fixed(),
            fp2_fixed().neg(),
            fp2_fixed().inv(),
        ),
    );
    for _ in 0..SAMPLES {
        let c = class(rng);
        let (t1, t2) = pick(
            c,
            &fixed,
            (
                ThetaPoint::new(
                    fp2_random(rng),
                    fp2_random(rng),
                    fp2_random(rng),
                    fp2_random(rng),
                ),
                ThetaPoint::new(
                    fp2_random(rng),
                    fp2_random(rng),
                    fp2_random(rng),
                    fp2_random(rng),
                ),
            ),
        );
        runner.run_one(c, || {
            let step = theta_isogeny_compute(&t1, &t2, true, false).expect("step");
            step.eval(&t1, true)
        });
    }
}

fn ibz_random(rng: &mut BenchRng, bits: i32) -> Ibz<N> {
    let mut bytes = vec![0u8; (bits as usize).div_ceil(8)];
    rng.fill_bytes(&mut bytes[..]);
    let mut x = Ibz::<N>::from_le_bytes(&bytes);
    x.set_bound(bits + 1);
    x
}

fn ibz_fixed(bits: i32) -> Ibz<N> {
    ibz_random(&mut BenchRng::from_seed([3u8; 32]), bits)
}

/// Fixed-precision multiplication (documented constant time in the values).
fn ibz_mul(runner: &mut CtRunner, rng: &mut BenchRng) {
    let fixed = ibz_fixed(320);
    let other = ibz_fixed(320).add(&Ibz::one());
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, ibz_random(rng, 320));
        runner.run_one(c, || x.mul(&other));
    }
}

/// Division (documented variable time): expected to leak.
fn ibz_modulo(runner: &mut CtRunner, rng: &mut BenchRng) {
    let fixed = ibz_fixed(600);
    let m = ibz_fixed(320).add(&Ibz::one());
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &fixed, ibz_random(rng, 600));
        runner.run_one(c, || x.modulo(&m));
    }
}

/// Modular inversion (documented variable time): expected to leak.
fn ibz_invmod(runner: &mut CtRunner, rng: &mut BenchRng) {
    let fixed = ibz_fixed(320);
    let mut m = Ibz::<N>::one().mul_2exp(323);
    m.set_bound(325);
    for _ in 0..SAMPLES / 4 {
        let c = class(rng);
        let mut x = pick(c, &fixed, ibz_random(rng, 320));
        if x.is_even() {
            x = x.add(&Ibz::one());
        }
        runner.run_one(c, || x.invmod(&m));
    }
}

/// gcd (documented variable time): expected to leak.
fn ibz_gcd(runner: &mut CtRunner, rng: &mut BenchRng) {
    let fixed = ibz_fixed(320);
    let other = ibz_fixed(385).add(&Ibz::one());
    for _ in 0..SAMPLES / 4 {
        let c = class(rng);
        let x = pick(c, &fixed, ibz_random(rng, 320));
        runner.run_one(c, || x.gcd(&other));
    }
}

fn prime_ideal(alg: &eclipse_rs::quat::QuatAlg<N>, seed: &[u8]) -> QuatIdeal<N> {
    let mut r = ShakeRng::new(seed, b"ideal");
    let level = eclipse_rs::salt_prism::level1();
    let mut norm = eclipse_rs::quat::integers::generate_random_prime::<N>(false, 176, 64, &mut r)
        .expect("prime");
    norm.set_bound(level.equiv_norm_bits as i32 + 1);
    QuatIdeal::random_given_prime_norm(&norm, alg, &mut r).expect("ideal")
}

/// The constant-time lattice reduction of an `O0`-ideal of secret-key size.
fn lattice_reduce(runner: &mut CtRunner, rng: &mut BenchRng) {
    let alg = eclipse_rs::quat::params::level1();
    let fixed = prime_ideal(&alg, b"fixed");
    for _ in 0..SAMPLES / 40 {
        let c = class(rng);
        let ideal = match c {
            Class::Left => fixed,
            Class::Right => {
                let seed = rng.random::<[u8; 16]>();
                prime_ideal(&alg, &seed)
            }
        };
        runner.run_one(c, || reduce_basis(&ideal, &alg));
    }
}

/// Intersection of the secret ideal with the challenge ideal (variable-time
/// integer division and CRT inside): expected to leak.
fn ideal_intersection(runner: &mut CtRunner, rng: &mut BenchRng) {
    let alg = eclipse_rs::quat::params::level1();
    let fixed = prime_ideal(&alg, b"fixed-sk");
    let chall = prime_ideal(&alg, b"challenge");
    for _ in 0..SAMPLES / 40 {
        let c = class(rng);
        let ideal = match c {
            Class::Left => fixed,
            Class::Right => {
                let seed = rng.random::<[u8; 16]>();
                prime_ideal(&alg, &seed)
            }
        };
        runner.run_one(c, || QuatIdeal::intersect_o0(&chall, &ideal, None));
    }
}

/// Harness control for the field layer: two different fixed inputs (no
/// randomness in either class). A constant-time primitive gives |t| near 0
/// here; a large |t| with two constants means value dependence.
fn fp2_mul_fixed_vs_fixed(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let a = fp2_fixed();
    let b = fp2_fixed().sqr().add(&Fp2::one());
    let other = fp2_fixed().inv();
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = pick(c, &a, b.clone());
        runner.run_one(c, || x.mul(&other));
    }
}

/// Harness control for the theta step: two different fixed kernel pairs.
/// P28: the in-place point evaluation of a generic step.
fn theta_eval_in_place(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let pt = |rng: &mut BenchRng| ThetaPoint {
        x: fp2_random(rng),
        y: fp2_random(rng),
        z: fp2_random(rng),
        t: fp2_random(rng),
    };
    let fixed = ThetaPoint {
        x: fp2_fixed(),
        y: fp2_fixed().sqr(),
        z: fp2_fixed().sqr().sqr(),
        t: fp2_fixed().add(&fp2_fixed().sqr()),
    };
    let step = loop {
        let (t1, t2) = (pt(rng), pt(rng));
        if let Some(s) = theta_isogeny_compute(&t1, &t2, false, false) {
            break s;
        }
    };
    for _ in 0..SAMPLES {
        let c = class(rng);
        let p = pick(c, &fixed, pt(rng));
        runner.run_one(c, || {
            let mut q = p.clone();
            step.eval_assign(&mut q, true);
            q
        });
    }
}

fn theta_step_fixed_vs_fixed(runner: &mut CtRunner, rng: &mut BenchRng) {
    kernels_from_env();
    let mut r = BenchRng::from_seed([21u8; 32]);
    let a = (
        ThetaPoint::new(
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
        ),
        ThetaPoint::new(
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
        ),
    );
    let b = (
        ThetaPoint::new(
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
        ),
        ThetaPoint::new(
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
            fp2_random(&mut r),
        ),
    );
    for _ in 0..SAMPLES {
        let c = class(rng);
        let (t1, t2) = pick(c, &a, b.clone());
        runner.run_one(c, || {
            let step = theta_isogeny_compute(&t1, &t2, true, false).expect("step");
            step.eval(&t1, true)
        });
    }
}

/// Harness control for the lattice reduction: two different fixed ideals of
/// the same norm size.
fn lattice_reduce_fixed_vs_fixed(runner: &mut CtRunner, rng: &mut BenchRng) {
    let alg = eclipse_rs::quat::params::level1();
    let a = prime_ideal(&alg, b"fixed-a");
    let b = prime_ideal(&alg, b"fixed-b");
    for _ in 0..SAMPLES / 40 {
        let c = class(rng);
        let ideal = pick(c, &a, b);
        runner.run_one(c, || reduce_basis(&ideal, &alg));
    }
}

/// Positive control: an early-exit comparison, certainly not constant time.
fn positive_control(runner: &mut CtRunner, rng: &mut BenchRng) {
    let reference = vec![0x5au8; 256];
    for _ in 0..SAMPLES {
        let c = class(rng);
        let x = match c {
            Class::Left => reference.clone(),
            Class::Right => {
                let mut v = reference.clone();
                v[1] ^= 1;
                v
            }
        };
        runner.run_one(c, || {
            for (a, b) in x.iter().zip(reference.iter()) {
                if a != b {
                    return false;
                }
            }
            true
        });
    }
}

/// The field kernels of MIKE's rigorous prime, the second shipped level-I
/// set: the same five tests on the saturated backend with one limb above
/// the fold.
mod mike {
    use super::{class, kernels_from_env, pick, SAMPLES};
    use dudect_bencher::{BenchRng, CtRunner};
    use eclipse_verify::fp::{Fp, Fp2, FpBackend};
    use eclipse_verify::params::Prime;
    use hybrid_array::typenum::Unsigned;
    use rand::Rng;

    fn random<L: FpBackend>(rng: &mut BenchRng) -> Fp2<L> {
        let n = <L as Prime>::FpEncodedBytes::USIZE + 1;
        let mut b = vec![0u8; 2 * n];
        rng.fill_bytes(&mut b[..]);
        Fp2 {
            re: Fp::<L>::decode_reduce(&b[..n]),
            im: Fp::<L>::decode_reduce(&b[n..]),
        }
    }

    fn fixed<L: FpBackend>() -> Fp2<L> {
        let n = <L as Prime>::FpEncodedBytes::USIZE + 1;
        let mut b = vec![0u8; 2 * n];
        for (i, x) in b.iter_mut().enumerate() {
            *x = (i as u8).wrapping_mul(37).wrapping_add(11);
        }
        Fp2 {
            re: Fp::<L>::decode_reduce(&b[..n]),
            im: Fp::<L>::decode_reduce(&b[n..]),
        }
    }

    pub fn mul<L: FpBackend>(runner: &mut CtRunner, rng: &mut BenchRng) {
        kernels_from_env();
        let f = fixed::<L>();
        let other = fixed::<L>().sqr();
        for _ in 0..SAMPLES {
            let c = class(rng);
            let x = pick(c, &f, random::<L>(rng));
            runner.run_one(c, || x.mul(&other));
        }
    }

    pub fn mul_in_place<L: FpBackend>(runner: &mut CtRunner, rng: &mut BenchRng) {
        kernels_from_env();
        let f = fixed::<L>();
        let other = fixed::<L>().sqr();
        for _ in 0..SAMPLES {
            let c = class(rng);
            let x = pick(c, &f, random::<L>(rng));
            runner.run_one(c, || {
                let mut y = x.clone();
                y.mul_assign(&other);
                y
            });
        }
    }

    pub fn inv<L: FpBackend>(runner: &mut CtRunner, rng: &mut BenchRng) {
        kernels_from_env();
        let f = fixed::<L>();
        for _ in 0..SAMPLES {
            let c = class(rng);
            let x = pick(c, &f, random::<L>(rng));
            runner.run_one(c, || x.inv());
        }
    }

    pub fn sqrt<L: FpBackend>(runner: &mut CtRunner, rng: &mut BenchRng) {
        kernels_from_env();
        let f = fixed::<L>().sqr();
        for _ in 0..SAMPLES {
            let c = class(rng);
            let x = pick(c, &f, random::<L>(rng).sqr());
            runner.run_one(c, || x.sqrt());
        }
    }

    pub fn mul_fixed_vs_fixed<L: FpBackend>(runner: &mut CtRunner, rng: &mut BenchRng) {
        kernels_from_env();
        let a = fixed::<L>();
        let b = fixed::<L>().sqr().add(&Fp2::one());
        let other = fixed::<L>().inv();
        for _ in 0..SAMPLES {
            let c = class(rng);
            let x = pick(c, &a, b.clone());
            runner.run_one(c, || x.mul(&other));
        }
    }

    macro_rules! at {
        ($($name:ident = $f:ident :: < $p:ident >;)*) => {
            $(pub fn $name(runner: &mut CtRunner, rng: &mut BenchRng) {
                $f::<eclipse_verify::params::$p>(runner, rng)
            })*
        };
    }
    at! {
        fp2_mul_p374_117 = mul::<P374_117>;
        fp2_mul_in_place_p374_117 = mul_in_place::<P374_117>;
        fp2_inv_p374_117 = inv::<P374_117>;
        fp2_sqrt_p374_117 = sqrt::<P374_117>;
        fp2_mul_fixed_vs_fixed_p374_117 = mul_fixed_vs_fixed::<P374_117>;
    }
}
use mike::*;

ctbench_main!(
    fp2_mul,
    fp2_inv,
    fp2_sqrt,
    ec_ladder,
    ec_biladder,
    weil_pairing,
    theta_step,
    ibz_mul,
    ibz_modulo,
    ibz_invmod,
    ibz_gcd,
    lattice_reduce,
    ideal_intersection,
    fp2_mul_fixed_vs_fixed,
    fp2_mul_in_place,
    theta_eval_in_place,
    theta_step_fixed_vs_fixed,
    lattice_reduce_fixed_vs_fixed,
    positive_control,
    fp2_mul_p374_117,
    fp2_mul_in_place_p374_117,
    fp2_inv_p374_117,
    fp2_sqrt_p374_117,
    fp2_mul_fixed_vs_fixed_p374_117
);
