//! Value-for-value comparison of the ideal-to-isogeny layer with the
//! SQIsign round-3 reference (`tools/c-validate/gen_id2iso_vectors.c`).
//! Deterministic helpers are compared on the recorded inputs; the
//! ideal-to-isogeny records redraw their ideals from the same seeded PRNG
//! stream the harness used, so Qlapoty's randomness matches too.

mod quat_common;
mod theta_common;

use eclipse_rs::id2iso::{
    change_of_basis_matrix_tate, change_of_basis_matrix_tate_invert, e0_basis_even, e0_curve,
    endomorphism_application_even_basis, ideal_to_isogeny_qlapoty, kernel_dlogs_to_ideal_even,
    E0Actions, Id2IsoStats,
};
use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_rs::quat::integers::generate_random_prime;
use eclipse_rs::quat::{QuatAlg, QuatIdeal, Vec2};
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::precomp::PrimePrecomp;
use quat_common::{fmt_elem, fmt_ibz, fmt_ideal, Toks};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use theta_common::{fp2_from_hex, fp2_hex};

/// The harness's `seed_default_domain`.
fn default_domain(label: &str) -> ShakeRng {
    let mut h = Shake256::default();
    h.update(b"prism-id2iso-prng-seed/");
    h.update(label.as_bytes());
    let mut seed = [0u8; 48];
    h.finalize_xof().read(&mut seed);
    ShakeRng::new(&seed, b"dom")
}

/// `x / z`, or zero for the point at infinity, as the harness prints it.
fn xnorm<L: FpBackend>(p: &EcPoint<L>) -> String {
    if bool::from(p.z.ct_is_zero()) {
        fp2_hex(&Fp2::<L>::zero())
    } else {
        fp2_hex(&p.x.mul(&p.z.inv()))
    }
}

fn curve_norm<L: FpBackend>(e: &EcCurve<L>) -> String {
    fp2_hex(&e.a.mul(&e.c.inv()))
}

fn read_point<L: FpBackend>(t: &mut Toks) -> EcPoint<L> {
    let x = fp2_from_hex::<L>(t.str());
    let z = fp2_from_hex::<L>(t.str());
    EcPoint::new(x, z)
}

fn read_basis<L: FpBackend>(t: &mut Toks) -> EcBasis<L> {
    let p = read_point(t);
    let q = read_point(t);
    let pmq = read_point(t);
    EcBasis::new(p, q, pmq)
}

fn run<L: FpBackend + PrimePrecomp, const N: usize>(
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    degree_norm_bits: u32,
    vectors: &str,
) {
    let mut count = 0;
    for line in vectors.lines() {
        let Some((lhs, rhs)) = line.split_once("=>") else {
            continue;
        };
        count += 1;
        let mut inp = Toks::new(lhs);
        let mut out = Toks::new(rhs);
        let kind = inp.str();
        let eq = |got: String, want: String, what: &str| {
            assert_eq!(got, want, "{kind} {what}: {}", &line[..60.min(line.len())]);
        };
        match kind {
            "ENDOAPPLY" => {
                let theta = inp.elem::<N>();
                let mut bas = read_basis::<L>(&mut inp);
                let f = inp.int() as u32;
                let last = inp.int() != 0;
                endomorphism_application_even_basis(
                    &mut bas,
                    &e0_curve::<L>(),
                    &theta,
                    f,
                    last,
                    alg,
                    act,
                )
                .expect("endomorphism application");
                eq(xnorm(&bas.p), out.str().to_string(), "P");
                eq(xnorm(&bas.q), out.str().to_string(), "Q");
                eq(xnorm(&bas.pmq), out.str().to_string(), "PmQ");
            }
            "KER2ID" => {
                let v = Vec2([inp.ibz::<N>(), inp.ibz::<N>()]);
                let f = inp.int() as u32;
                let (ideal, split) =
                    kernel_dlogs_to_ideal_even(&v, f, alg, act).expect("kernel to ideal");
                eq(fmt_ideal(&ideal), fmt_ideal(&out.ideal::<N>()), "ideal");
                eq(fmt_elem(&split), fmt_elem(&out.elem::<N>()), "split");
            }
            "COBTATE" | "COBTATEINV" => {
                let b = read_basis::<L>(&mut inp);
                let f = inp.int() as u32;
                let mut e0 = e0_curve::<L>();
                let even = e0_basis_even::<L>();
                let m = if kind == "COBTATE" {
                    change_of_basis_matrix_tate::<L, N>(&b, &even, &mut e0, f)
                } else {
                    change_of_basis_matrix_tate_invert::<L, N>(&even, &b, &mut e0, f)
                }
                .expect("change of basis");
                for entry in m.0.iter().flatten() {
                    eq(fmt_ibz(entry), fmt_ibz(&out.ibz::<N>()), "entry");
                }
            }
            "ID2ISO" => {
                let ideal = inp.ideal::<N>();
                let label = inp.str();
                let mut rng = default_domain(label);
                // redraw the ideal as the harness did
                let it = alg.primality_num_iter;
                let pbits = alg.p.bitsize() as u32;
                let lambda = alg.lambda as u32;
                let deg = degree_norm_bits - 1;
                let prime_ideal = |bits: u32, is3mod4: bool, rng: &mut ShakeRng| {
                    let n = generate_random_prime::<N>(is3mod4, bits, it, rng).unwrap();
                    QuatIdeal::random_given_prime_norm(&n, alg, rng).unwrap()
                };
                let small_key = |rng: &mut ShakeRng| {
                    let k = prime_ideal(deg, false, rng);
                    k.small_equivalent_coprime(Some(&Ibz::zero()), alg, rng)
                        .unwrap()
                        .1
                };
                let drawn = if label.starts_with("prime") {
                    prime_ideal(pbits, true, &mut rng)
                } else if label.starts_with("key") {
                    small_key(&mut rng)
                } else if label.starts_with("chal") {
                    let k = small_key(&mut rng);
                    let c = prime_ideal(2 * lambda, false, &mut rng);
                    QuatIdeal::intersect_o0(&k, &c, None)
                } else {
                    let k = small_key(&mut rng);
                    let p1 = prime_ideal(lambda, false, &mut rng);
                    let p2 = prime_ideal(lambda + 4, false, &mut rng);
                    let c = QuatIdeal::intersect_o0(&p1, &p2, None);
                    QuatIdeal::intersect_o0(&k, &c, None)
                };
                assert_eq!(
                    fmt_ideal(&drawn),
                    fmt_ideal(&ideal),
                    "{label}: ideal draw diverged"
                );
                let mut stats = Id2IsoStats::default();
                let res = ideal_to_isogeny_qlapoty::<L, N>(&ideal, alg, act, &mut rng, &mut stats);
                let ok = out.int() != 0;
                assert_eq!(res.is_some(), ok, "{label}: success flag");
                let Some(res) = res else { continue };
                eq(fmt_elem(&res.beta1), fmt_elem(&out.elem::<N>()), "beta1");
                eq(fmt_ibz(&res.d1), fmt_ibz(&out.ibz::<N>()), "d1");
                eq(curve_norm(&res.codomain), out.str().to_string(), "codomain");
                eq(xnorm(&res.basis.p), out.str().to_string(), "P");
                eq(xnorm(&res.basis.q), out.str().to_string(), "Q");
                eq(xnorm(&res.basis.pmq), out.str().to_string(), "PmQ");
                assert_eq!(stats.qlapoty.failures, 0, "{label}: Qlapoty failures");
            }
            other => panic!("unknown record {other}"),
        }
        assert!(out.done(), "{kind}: unread output fields");
    }
    assert!(count >= 28, "too few records");
}

macro_rules! id2iso_tests {
    ($modname:ident, $level:ident, $prime:ident, $file:literal) => {
        mod $modname {
            use super::*;
            #[test]
            fn crossvalidate() {
                let alg = eclipse_rs::quat::params::$level();
                let act = eclipse_rs::id2iso::params::$level();
                let deg = eclipse_verify::params::sqisign_v3::$modname::DEGREE_NORM_BITS;
                run::<eclipse_verify::params::$prime, _>(&alg, &act, deg, include_str!($file));
            }
        }
    };
}

id2iso_tests!(p324_3, level1, P324_3, "vectors/id2iso_p324_3.txt");
id2iso_tests!(p500_27, level3, P500_27, "vectors/id2iso_p500_27.txt");
id2iso_tests!(p664_17, level5, P664_17, "vectors/id2iso_p664_17.txt");
