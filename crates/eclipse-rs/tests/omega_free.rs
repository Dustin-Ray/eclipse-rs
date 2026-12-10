//! P22 question 5, the negative answer (ePrint 2026/2312, Appendix A): omega
//! cannot be absorbed by running the dual chain from Phi_1's own codomain.
//! The natural candidate, the chain from A_1 with kernel Phi_1(E_vk[2^(e'-1)]
//! x 0) (the doubles of Phi_1's pushed points, no omega anywhere), is a
//! (2^(e'-1), 2^(e'-1))-isogeny out of A_1 but not Phi_2_hat o omega: the
//! kernel of Phi_2_hat o omega is Phi_1(ker F), the graph of -s^-1 sigma on
//! E_vk[2^(2e'-1)], torsion that is not even rational, while on A_2 the same
//! kernel is Phi_2(E_vk[2^(e'-1)] x 0), the image of available torsion. This
//! test records the failure at level I: the variant runs all e' - 1 steps
//! and its codomain is not a product, on every honest signature the shipped
//! verifier accepts.

use eclipse_rs::eclipse::{keygen, level1, sign, SecretKey, SignStats, Signature};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::point::{ec_biscalar_mul, ec_mul, test_basis_order_twof};
use eclipse_verify::ec::{EcCurve, EcPoint};
use eclipse_verify::eclipse::{ver_isogeny_strong, EclipseParams, PublicKey, VerifyStats};
use eclipse_verify::fp::Fp2;
use eclipse_verify::hash::{Degree, MAX_DEGREE_WORDS};
use eclipse_verify::params::P324_3 as L;
use eclipse_verify::theta::chain::{theta_chain_from_structure, theta_chain_two_stage, ChainStage};
use eclipse_verify::theta::{
    ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints, ThetaPoint,
};
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

/// Sign pattern of a 2-torsion theta point (dual coordinates) relative to
/// the null point: 1 for (x,-y,z,-t), 2 for (x,y,-z,-t), 3 for (x,-y,-z,t).
fn two_torsion_pattern(t: &ThetaPoint<L>, n: &ThetaPoint<L>) -> u8 {
    let same = |a: &Fp2<L>, b: &Fp2<L>| bool::from(a.mul(&n.x).ct_equal(&t.x.mul(b)));
    let (sy, sz, st) = (same(&t.y, &n.y), same(&t.z, &n.z), same(&t.t, &n.t));
    let (ny, nz, nt) = (
        same(&t.y, &n.y.neg()),
        same(&t.z, &n.z.neg()),
        same(&t.t, &n.t.neg()),
    );
    if ny && sz && nt {
        1
    } else if sy && nz && nt {
        2
    } else if ny && nz && st {
        3
    } else {
        0
    }
}

/// VerIsogenyStrong without omega: Phi_1 (e' steps), then the chain from
/// Phi_1's codomain with kernel <2 Phi_1(P_vk, 0), 2 Phi_1(Q_vk, 0)> (e' - 1
/// steps), then the scalar check.
fn ver_isogeny_omega_free(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
) -> bool {
    let ep = params.ep();
    let t = params.torsion();
    let sw = params.hsq.s_words();
    let mut e_vk = pk.curve.clone();
    let mut e_sig = match EcCurve::<L>::from_a(&sig.curve.a) {
        Some(e) => e,
        None => return false,
    };
    let Some(b_vk) = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint) else {
        return false;
    };
    let b_sig = sig.basis.clone();
    if !test_basis_order_twof(&b_vk, &e_vk, t as usize)
        || !test_basis_order_twof(&b_sig, &e_sig, t as usize)
    {
        return false;
    }
    let push = [
        ThetaCouplePoint::on_e1(b_vk.p.clone()),
        ThetaCouplePoint::on_e1(b_vk.q.clone()),
        ThetaCouplePoint::on_e1(b_vk.pmq.clone()),
    ];
    let mut e12 = ThetaCoupleCurve {
        e1: e_vk.clone(),
        e2: e_sig.clone(),
    };
    let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &b_sig);
    let Some((_mid, mut fin)): Option<(ChainStage<L>, ChainStage<L>)> =
        theta_chain_two_stage(ep as u16, &mut e12, &ker, &push)
    else {
        return false;
    };
    // the dual chain from A_1 itself: kernel Phi_1(E_vk[2^(e'-1)] x 0)
    let n_fin = fin.structure.dual_null_point();
    let n_dual = (ep - 1) as u16;
    let d: [ThetaPoint<L>; 3] = core::array::from_fn(|i| fin.structure.double(&fin.points[i]));
    let (mut first, mut second) = (None, None);
    for (i, di) in d.iter().enumerate() {
        let t2 = fin.structure.double_iter(di, n_dual + 1);
        match two_torsion_pattern(&t2, &n_fin) {
            1 => first = Some(i),
            2 => second = Some(i),
            _ => {}
        }
    }
    let (Some(f), Some(sc)) = (first, second) else {
        eprintln!("  omega-free: kernel patterns not found ({first:?}, {second:?})");
        return false;
    };
    let mut progress = 0u16;
    let Some(out) = theta_chain_from_structure(
        n_dual,
        &fin.structure,
        &d[f],
        &d[sc],
        &fin.points,
        false,
        &mut progress,
    ) else {
        eprintln!("  omega-free: dual chain failed at progress {progress} of {n_dual}");
        return false;
    };
    let (e3, e4) = (&out.codomain.e1, &out.codomain.e2);
    let straight = bool::from(e3.a.ct_equal(&e_vk.a) & e4.a.ct_equal(&e_sig.a));
    let swapped = bool::from(e3.a.ct_equal(&e_sig.a) & e4.a.ct_equal(&e_vk.a));
    if !straight && !swapped {
        eprintln!("  omega-free: codomain is not E_vk x E_sig");
        return false;
    }
    let sbits = (ep - 1) as usize;
    let expect_vk = [
        ec_mul(&b_vk.p, &s[..sw], sbits, &mut e_vk),
        ec_mul(&b_vk.q, &s[..sw], sbits, &mut e_vk),
        ec_mul(&b_vk.pmq, &s[..sw], sbits, &mut e_vk),
    ];
    let expect_sig = [
        ec_mul(&b_sig.p, &s[..sw], sbits, &mut e_sig),
        ec_mul(&b_sig.q, &s[..sw], sbits, &mut e_sig),
        ec_mul(&b_sig.pmq, &s[..sw], sbits, &mut e_sig),
    ];
    for i in 0..3 {
        let Some(img) = out.images[i].as_ref() else {
            return false;
        };
        let (on_vk, on_sig): (&EcPoint<L>, &EcPoint<L>) = if straight {
            (&img.p1, &img.p2)
        } else {
            (&img.p2, &img.p1)
        };
        if bool::from(on_vk.is_zero() | on_sig.is_zero()) {
            return false;
        }
        if !bool::from(on_vk.ct_equal(&expect_vk[i]) & on_sig.ct_equal(&expect_sig[i])) {
            eprintln!(
                "  omega-free: image {i} mismatch (vk {}, sig {})",
                bool::from(on_vk.ct_equal(&expect_vk[i])),
                bool::from(on_sig.ct_equal(&expect_sig[i]))
            );
            return false;
        }
    }
    true
}

fn s_of(sig_s: &[u64]) -> Degree {
    let mut s = [0u64; MAX_DEGREE_WORDS];
    s[..sig_s.len()].copy_from_slice(sig_s);
    s
}

#[test]
fn level1_omega_free_variant_does_not_split() {
    use eclipse_verify::hsquares::hash_to_squares;
    let level = level1();
    let params = &level.params;
    let mut rng = ShakeRng::new(b"omega-free", b"k");
    let sk: SecretKey<L, N> = keygen(&level, &mut rng).unwrap();
    let mut pkbuf = [0u8; eclipse_rs::eclipse::MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    let (mut honest, mut agree_neg) = (0, 0);
    let t = params.torsion();
    for k in 0u64..6 {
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
        let s = s_of(&s[..params.hsq.s_words()]);
        let shipped = ver_isogeny_strong(params, &sk.pk, &sig, &s, &mut VerifyStats::default());
        let free = ver_isogeny_omega_free(params, &sk.pk, &sig, &s);
        assert!(shipped, "honest signature {k} verifies");
        assert!(
            !free,
            "the omega-free variant must not verify signature {k}"
        );
        honest += 1;
        // negatives: P_sig replaced by [3] P_sig; P_sig shifted by the 4-torsion; wrong s
        let e_sig = sig.curve.clone();
        // P_sig <- [k1] P_sig + [k2] Q_sig, with the difference point kept consistent;
        // k2 is a multiword scalar (the 4-torsion shift sets bit t - 2, beyond one word)
        let tamper = |k1: u64, q_k: [u64; MAX_DEGREE_WORDS]| -> Signature<L> {
            let mut p_k = [0u64; MAX_DEGREE_WORDS];
            p_k[0] = k1;
            let mut s2 = sig.clone();
            s2.basis.p = ec_biscalar_mul(&p_k, &q_k, t as usize, &sig.basis, &e_sig).unwrap();
            // P' - Q = [k1] P + [k2 - 1] Q, k2 - 1 taken modulo 2^t
            let mut d1 = [0u64; MAX_DEGREE_WORDS];
            if q_k.iter().any(|&w| w != 0) {
                let mut borrow = 1u64;
                for (w, &k) in d1.iter_mut().zip(q_k.iter()) {
                    let (v, b) = k.overflowing_sub(borrow);
                    *w = v;
                    borrow = b as u64;
                }
            } else {
                for (i, w) in d1.iter_mut().enumerate().take((t as usize).div_ceil(64)) {
                    let bits = (t as usize).saturating_sub(64 * i).min(64);
                    *w = if bits == 64 {
                        u64::MAX
                    } else {
                        (1u64 << bits) - 1
                    };
                }
            }
            s2.basis.pmq = ec_biscalar_mul(&p_k, &d1, t as usize, &sig.basis, &e_sig).unwrap();
            s2
        };
        let zero = [0u64; MAX_DEGREE_WORDS];
        let mut four_torsion = [0u64; MAX_DEGREE_WORDS];
        four_torsion[(t as usize - 2) / 64] = 1u64 << ((t as usize - 2) % 64);
        let negatives = [tamper(3, zero), tamper(1, four_torsion)];
        for (i, neg) in negatives.iter().enumerate() {
            let a = ver_isogeny_strong(params, &sk.pk, neg, &s, &mut VerifyStats::default());
            let b = ver_isogeny_omega_free(params, &sk.pk, neg, &s);
            assert!(
                !a && !b,
                "negative {i} of signature {k}: shipped {a}, variant {b}"
            );
            agree_neg += 1;
        }
        let mut s_wrong = s;
        s_wrong[0] ^= 2;
        let a = ver_isogeny_strong(params, &sk.pk, &sig, &s_wrong, &mut VerifyStats::default());
        let b = ver_isogeny_omega_free(params, &sk.pk, &sig, &s_wrong);
        assert!(
            !a && !b,
            "wrong s on signature {k}: shipped {a}, variant {b}"
        );
        agree_neg += 1;
    }
    eprintln!("{honest} honest signatures: shipped verifier accepts, the omega-free variant fails at the splitting; {agree_neg} negatives rejected by both");
}
