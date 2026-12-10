//! P22: the shipped omega equals the omega the structure of the verifier
//! derives (ePrint 2026/2312, Appendix A, `sage/omega_derive.sage`), at the real level I
//! prime. eta := omega o Psi_e is the endomorphism of A_2 with Phi_2'_hat o
//! eta o Phi_2' = iota o F (Phi_2' = Phi_2 o iota the first e' - 1 steps of
//! the chain, F = [[s, -sigma_hat], [sigma, s]]), hence eta(Phi_2'(z)) =
//! Phi_2'(iota F (w)) for z = [2^(e'-1)] w, and omega(Phi_1(z)) =
//! eta(Phi_2'(z)) since Phi_1 = Psi_e o Phi_2'. Both sides are pushes of
//! points of E_vk x E_sig[2^(e'+2)] through the chain: F is explicit on that
//! torsion from the signature alone (sigma(P_vk) = [s] P_sig, sigma_hat(P_sig)
//! = [s^-1 d] P_vk). The test pushes ten such pairs and checks that the
//! shipped constant (Hadamard, then swap of the two middle coordinates, on
//! dual coordinates) maps Phi_1(z) to Phi_2'(iota F w) projectively on every
//! one of them; ten correspondences pin a projective 4 x 4 matrix (the Sage
//! script solves the same system and finds a one-dimensional solution space).
//!
//! iota F is a point with two non-zero components, so it is pushed as a
//! general couple point with its difference to the first kernel generator
//! computed affinely (the machinery of `alg3_as_printed.rs`); the relative
//! sign of the affine lifts of E_vk's and E_sig's points is the one the
//! kernel's implicit lift uses, found by trying both.

use eclipse_rs::eclipse::{keygen, level1, sign, SecretKey, SignStats};
use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::eclipse::{find_omega, proj_equal, Omega};
use eclipse_verify::fp::Fp2;
use eclipse_verify::hsquares::hash_to_squares;
use eclipse_verify::params::P324_3 as L;
use eclipse_verify::theta::chain::{theta_chain_two_stage_general, GeneralCouplePoint};
use eclipse_verify::theta::structure::hadamard;
use eclipse_verify::theta::{
    ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints, ThetaPoint,
};
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

#[derive(Clone, Debug)]
struct Aff {
    x: Fp2<L>,
    y: Fp2<L>,
}

fn x_aff(p: &EcPoint<L>) -> Fp2<L> {
    p.x.mul(&p.z.inv())
}

fn lift(x: &Fp2<L>, a: &Fp2<L>) -> Option<Aff> {
    let rhs = x.sqr().mul(x).add(&a.mul(&x.sqr())).add(x);
    let y = rhs.sqrt();
    bool::from(y.sqr().ct_equal(&rhs)).then(|| Aff { x: x.clone(), y })
}

fn neg(p: &Option<Aff>) -> Option<Aff> {
    p.as_ref().map(|p| Aff {
        x: p.x.clone(),
        y: p.y.neg(),
    })
}

fn add(p: &Option<Aff>, q: &Option<Aff>, a: &Fp2<L>) -> Option<Aff> {
    let (p, q) = match (p, q) {
        (None, q) => return q.clone(),
        (p, None) => return p.clone(),
        (Some(p), Some(q)) => (p, q),
    };
    let lambda = if bool::from(p.x.ct_equal(&q.x)) {
        if bool::from(p.y.ct_equal(&q.y.neg())) {
            return None;
        }
        let num =
            p.x.sqr()
                .mul_small(3)
                .add(&a.mul(&p.x).add(&a.mul(&p.x)))
                .add(&Fp2::one());
        num.mul(&p.y.add(&p.y).inv())
    } else {
        q.y.sub(&p.y).mul(&q.x.sub(&p.x).inv())
    };
    let x3 = lambda.sqr().sub(a).sub(&p.x).sub(&q.x);
    let y3 = lambda.mul(&p.x.sub(&x3)).sub(&p.y);
    Some(Aff { x: x3, y: y3 })
}

fn sub(p: &Option<Aff>, q: &Option<Aff>, a: &Fp2<L>) -> Option<Aff> {
    add(p, &neg(q), a)
}

fn dbl_iter(p: &Option<Aff>, n: usize, a: &Fp2<L>) -> Option<Aff> {
    let mut out = p.clone();
    for _ in 0..n {
        out = add(&out, &out, a);
    }
    out
}

/// `[k] P` affinely, `k` little-endian limbs.
fn mul(k: &[u64], p: &Option<Aff>, a: &Fp2<L>) -> Option<Aff> {
    let mut acc: Option<Aff> = None;
    let bits = 64 * k.len();
    for i in (0..bits).rev() {
        acc = add(&acc, &acc, a);
        if (k[i / 64] >> (i % 64)) & 1 == 1 {
            acc = add(&acc, p, a);
        }
    }
    acc
}

fn to_proj(p: &Option<Aff>) -> EcPoint<L> {
    match p {
        None => EcPoint::identity(),
        Some(p) => EcPoint::new(p.x.clone(), Fp2::one()),
    }
}

fn limbs(x: &Ibz<N>) -> Vec<u64> {
    let mut d = vec![0u64; N];
    x.to_digits(&mut d);
    d
}

#[test]
fn level1_shipped_omega_equals_derived() {
    let level = level1();
    let params = &level.params;
    let ep = params.ep();
    let t = params.torsion();
    let mut rng = ShakeRng::new(b"omega-derived", b"k");
    let sk: SecretKey<L, N> = keygen(&level, &mut rng).unwrap();
    let mut pkbuf = [0u8; eclipse_rs::eclipse::MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    let mut checked = 0;
    for k in 0u64..3 {
        let msg = k.to_le_bytes();
        let sig = sign::<L, N, ShakeRng>(
            &level,
            &sk,
            &msg,
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .unwrap();
        let (s, _d, _tag) = hash_to_squares(
            &params.hsq,
            &evk,
            &msg,
            &sig.salt[..params.hsq.salt_bytes],
            &mut ShakeRng::new(b"v", b"h"),
        )
        .unwrap();
        let sw = params.hsq.s_words();
        // s, s^-1 and d = 2^(2e'-1) - s^2 modulo 2^(e'+2)
        let two_t = Ibz::<N>::one().mul_2exp(t);
        let mut s_int = Ibz::<N>::from_digits(&s[..sw]);
        s_int.set_bound(ep as i32 + 1);
        let s_inv = s_int.invmod(&two_t).unwrap();
        let d = Ibz::<N>::one()
            .mul_2exp(2 * ep - 1)
            .sub(&s_int.mul(&s_int))
            .modulo(&two_t);
        let sd = s_inv.mul(&d).modulo(&two_t); // sigma_hat(P_sig) = [s^-1 d] P_vk
        let (s_l, sd_l) = (limbs(&s_int), limbs(&sd));

        let mut e_vk = sk.pk.curve.clone();
        let mut e_sig = EcCurve::<L>::from_a(&sig.curve.a).unwrap();
        let a_vk = e_vk.a.mul(&e_vk.c.inv());
        let a_sig = e_sig.a.mul(&e_sig.c.inv());
        let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, sk.pk.hint).unwrap();
        let b_sig = sig.basis.clone();
        let lift_pair = |b: &EcBasis<L>, a: &Fp2<L>| -> (Option<Aff>, Option<Aff>) {
            let p = Some(lift(&x_aff(&b.p), a).unwrap());
            let mut q = Some(lift(&x_aff(&b.q), a).unwrap());
            if !bool::from(sub(&p, &q, a).unwrap().x.ct_equal(&x_aff(&b.pmq))) {
                q = neg(&q);
                assert!(bool::from(
                    sub(&p, &q, a).unwrap().x.ct_equal(&x_aff(&b.pmq))
                ));
            }
            (p, q)
        };
        let (p_vk, q_vk) = lift_pair(&b_vk, &a_vk);
        let (p_sig0, q_sig0) = lift_pair(&b_sig, &a_sig);
        e_sig.normalize_curve_and_a24();

        let mut found_sign = None;
        for eps in [false, true] {
            let (p_sig, q_sig) = if eps {
                (neg(&p_sig0), neg(&q_sig0))
            } else {
                (p_sig0.clone(), q_sig0.clone())
            };
            // sigma(a P_vk + b Q_vk) = [s](a P_sig + b Q_sig); sigma_hat(c P_sig + d Q_sig) = [s^-1 d](c P_vk + d Q_vk)
            let comb = |a: u64, b: u64, p: &Option<Aff>, q: &Option<Aff>, cv: &Fp2<L>| {
                add(&mul(&[a], p, cv), &mul(&[b], q, cv), cv)
            };
            let iota_f = |a: u64, b: u64, c: u64, dd: u64| -> (Option<Aff>, Option<Aff>) {
                let w1 = comb(a, b, &p_vk, &q_vk, &a_vk);
                let w2 = comb(c, dd, &p_sig, &q_sig, &a_sig);
                let sig_w1 = mul(&s_l, &comb(a, b, &p_sig, &q_sig, &a_sig), &a_sig);
                let sighat_w2 = mul(&sd_l, &comb(c, dd, &p_vk, &q_vk, &a_vk), &a_vk);
                // F(w) = (s w1 - sigma_hat(w2), sigma(w1) + s w2); iota negates the second component
                (
                    sub(&mul(&s_l, &w1, &a_vk), &sighat_w2, &a_vk),
                    neg(&add(&sig_w1, &mul(&s_l, &w2, &a_sig), &a_sig)),
                )
            };
            // the kernel generator's lift, for the general points' difference
            let k18_1 = dbl_iter(&p_vk, (ep - 1) as usize, &a_vk);
            let k18_2 = dbl_iter(&neg(&p_sig), (ep - 1) as usize, &a_sig);
            let general = |x1: &Option<Aff>, x2: &Option<Aff>| GeneralCouplePoint {
                point: ThetaCouplePoint::new(to_proj(x1), to_proj(x2)),
                diff: ThetaCouplePoint::new(
                    to_proj(&sub(&k18_1, x1, &a_vk)),
                    to_proj(&sub(&k18_2, x2, &a_sig)),
                ),
            };
            let ws: [(u64, u64, u64, u64); 10] = [
                (1, 0, 0, 0),
                (0, 1, 0, 0),
                (0, 0, 1, 0),
                (0, 0, 0, 1),
                (1, 1, 0, 0),
                (1, 0, 1, 0),
                (0, 1, 0, 1),
                (1, 0, 0, 1),
                (1, 1, 1, 0),
                (1, 2, 0, 1),
            ];
            let mut all_ok = true;
            for (a, b, c, dd) in ws {
                // z = [2^(e'-1)] w
                let z1 = dbl_iter(&comb(a, b, &p_vk, &q_vk, &a_vk), (ep - 1) as usize, &a_vk);
                let z2 = dbl_iter(
                    &comb(c, dd, &p_sig, &q_sig, &a_sig),
                    (ep - 1) as usize,
                    &a_sig,
                );
                let (f1, f2) = iota_f(a, b, c, dd);
                let mut e12 = ThetaCoupleCurve {
                    e1: e_vk.clone(),
                    e2: e_sig.clone(),
                };
                let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &b_sig);
                let (mid, fin) = if z1.is_none() || z2.is_none() {
                    let special = [ThetaCouplePoint::new(to_proj(&z1), to_proj(&z2))];
                    let g = [general(&f1, &f2)];
                    let (mid, fin) =
                        theta_chain_two_stage_general(ep as u16, &mut e12, &ker, &special, &g)
                            .expect("chain");
                    (
                        (mid.points[1].clone(), mid.structure.dual_null_point()),
                        (fin.points[0].clone(), fin.structure.dual_null_point()),
                    )
                } else {
                    let g = [general(&z1, &z2), general(&f1, &f2)];
                    let (mid, fin) =
                        theta_chain_two_stage_general(ep as u16, &mut e12, &ker, &[], &g)
                            .expect("chain");
                    (
                        (mid.points[1].clone(), mid.structure.dual_null_point()),
                        (fin.points[0].clone(), fin.structure.dual_null_point()),
                    )
                };
                let (y, n_mid) = mid;
                let (v, n_fin) = fin;
                // the shipped omega, found on the null points as the verifier does
                let (omega, tested): (Omega, u32) = find_omega(&n_fin, &n_mid).expect("omega");
                assert_eq!(tested, 1, "the shipped constant is the first candidate");
                let expected_form: ThetaPoint<L> = {
                    let h = hadamard(&n_fin);
                    ThetaPoint::new(h.x.clone(), h.z.clone(), h.y.clone(), h.t.clone())
                };
                assert!(
                    proj_equal(&expected_form, &n_mid),
                    "omega on the null point is Hadamard then swap"
                );
                if !proj_equal(&omega.apply(&v), &y) {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                found_sign = Some(eps);
                break;
            }
        }
        let eps = found_sign.expect("one relative sign of the lifts makes omega(Phi_1(z)) = Phi_2'(iota F w) on all ten correspondences");
        eprintln!(
            "signature {k}: shipped omega = derived omega on 10 correspondences (lift sign {})",
            if eps { "-" } else { "+" }
        );
        checked += 1;
    }
    assert_eq!(checked, 3);
}
