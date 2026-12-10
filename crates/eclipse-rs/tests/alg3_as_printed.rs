//! Algorithm 3 of ePrint 2026/443 v4 (`VerIsogenyStrong`) exactly as
//! printed, at the real level I prime, with full coordinates (P20 A).
//!
//! Every line of the printed algorithm is executed as written and its
//! outcome recorded; nothing is corrected. Full coordinates: the `y` of
//! `P_sig` is recovered on `E_sig`, so step 1's comparison `y(P_sig)
//! <_{F_p^2} y(-P_sig)` is literal (lexicographic on `(re, im)` as
//! integers, the order the paper's Section 5 uses), and the signs of the
//! couple points of steps 4 and 5 are literal (`x`-only data cannot tell
//! `(P, Q)` from `(P, -Q)`; the sign-aware push of
//! `theta_chain_two_stage_general` carries it through the gluing).
//!
//! The honest input is our Algorithm 2 signer's output with Algorithm 2's
//! lines 8-9 applied to full coordinates: `(P_sig, Q_sig)` is lifted to
//! `(x, y)` with consistent signs and negated when `y(-P_sig) < y(P_sig)`.
//!
//! What is recorded per signature:
//! - step 1 verdict;
//! - step 5: the orders of `Phi(P_vk, -P_sig)` and `Phi(Q_vk, -Q_sig)` on
//!   the codomain of the step-4 chain (2 would make `Psi` a `(2,2)`-step);
//! - the same for `(P_vk, +P_sig)`, the reading that makes steps 4 and 5
//!   consistent, and for that reading step 8, `[2^(e'-1)] Psi(R') = [s] R'`,
//!   compared literally and after identifying the theta structures of
//!   `Psi`'s codomain and `A` (`omega`);
//! - the algorithm's verdict, and whether any reading accepts.
//!
//! `Psi(R')`, `[s] R'` and `[2^(e'-1)] Psi(R')` are computed as
//! `Psi(Phi(X, 0))`, `Phi([s] X, 0)` and `Psi(Phi([2^(e'-1)] X, 0))`: `Phi`
//! and `Psi` are group homomorphisms, so these are the same points, and the
//! scalar multiplications happen on `E_vk` where a ladder exists.

use eclipse_rs::eclipse::{gen_isogeny_strong, keygen, level1, SecretKey};
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::ec::basis::{ec_basis_p_plus_one, ec_curve_to_basis_2f_from_hint};
use eclipse_verify::ec::point::{ec_dbl_iter, ec_mul};
use eclipse_verify::ec::{EcCurve, EcPoint};
use eclipse_verify::eclipse::{find_omega, proj_equal, ver_isogeny_strong, Signature, VerifyStats};
use eclipse_verify::fp::{Fp, Fp2};
use eclipse_verify::hash::bit_length;
use eclipse_verify::hsquares::sample_salt_and_squares;
use eclipse_verify::params::{Prime, P324_3};
use eclipse_verify::theta::chain::{theta_chain_two_stage_general, ChainStage, GeneralCouplePoint};
use eclipse_verify::theta::{ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints};

type L = P324_3;
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

// ---------------------------------------------------------------- full coordinates
// Montgomery curve y^2 = x^3 + A x^2 + x over F_p^2 (B = 1), affine points.

#[derive(Clone, Debug)]
struct Aff {
    x: Fp2<L>,
    y: Fp2<L>,
}

fn curve_a(e: &EcCurve<L>) -> Fp2<L> {
    e.a.mul(&e.c.inv())
}

/// `x` of a projective point, `None` for the identity.
fn x_aff(p: &EcPoint<L>) -> Option<Fp2<L>> {
    if bool::from(p.z.ct_is_zero()) {
        return None;
    }
    Some(p.x.mul(&p.z.inv()))
}

/// Lift `x` to `(x, y)`; `None` if `x` is not on the curve. Either root.
fn lift(x: &Fp2<L>, a: &Fp2<L>) -> Option<Aff> {
    let rhs = x.sqr().mul(x).add(&a.mul(&x.sqr())).add(x);
    let y = rhs.sqrt();
    if !bool::from(y.sqr().ct_equal(&rhs)) {
        return None;
    }
    Some(Aff { x: x.clone(), y })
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
            return None; // P + (-P)
        }
        // doubling: (3 x^2 + 2 A x + 1) / (2 y)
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

fn to_proj(p: &Option<Aff>) -> EcPoint<L> {
    match p {
        None => EcPoint::identity(),
        Some(p) => EcPoint::new(p.x.clone(), Fp2::one()),
    }
}

/// Integer value of an `Fp` element as big-endian bytes, for comparison.
fn fp_bytes_be(x: &Fp<L>) -> Vec<u8> {
    let mut b = x.encode().to_vec();
    b.reverse();
    b
}

/// The paper's `<_{F_p^2}`: lexicographic on `(a_0, a_1)` for `a = a_0 + i
/// a_1`, each compared as an integer in `[0, p)`.
fn fp2_less(a: &Fp2<L>, b: &Fp2<L>) -> bool {
    (fp_bytes_be(&a.re), fp_bytes_be(&a.im)) < (fp_bytes_be(&b.re), fp_bytes_be(&b.im))
}

/// Smallest `k` with `[2^k] X = 0` for the stage's point `idx`, up to `bound`.
fn order_log2(stage: &mut ChainStage<L>, idx: usize, bound: u32) -> Option<u32> {
    let null = stage.structure.dual_null_point();
    let mut cur = stage.points[idx].clone();
    for k in 0..=bound {
        if proj_equal(&cur, &null) {
            return Some(k);
        }
        cur = stage.structure.double(&cur);
    }
    None
}

#[derive(Debug, Default)]
struct Record {
    step1_rejects: bool,
    step5_orders_as_printed: [Option<u32>; 2],
    step5_orders_consistent_sign: [Option<u32>; 2],
    /// Step 8 with `Psi` as printed: `None` when line 5 gave no `(2,2)`-isogeny.
    step8_as_printed: Option<bool>,
    step8_consistent_literal: bool,
    step8_consistent_omega: bool,
    omega_found: bool,
    accept_as_printed: bool,
    accept_consistent_sign: bool,
    ours_accepts: bool,
}

fn run_one(
    level: &eclipse_rs::eclipse::Level<N>,
    sk: &SecretKey<L, N>,
    msg: &[u8],
    rng: &mut ShakeRng,
) -> Record {
    let params = &level.params;
    let ep = params.ep();
    let t = params.torsion(); // e' + 2
    let f = <L as Prime>::TWO_ADIC_EXPONENT;
    let mut rec = Record::default();

    // ---- honest Algorithm 2 output: s from Hsquares, (E_sig, P_sig, Q_sig)
    let mut pkbuf = [0u8; eclipse_rs::eclipse::MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    let mut salt = [0u8; eclipse_verify::hash::MAX_SALT_BYTES];
    let (s, _d, tag, _) = sample_salt_and_squares(
        &params.hsq,
        &evk,
        msg,
        &mut salt[..params.hsq.salt_bytes],
        rng,
    )
    .unwrap();
    let (e_sig_out, basis) =
        gen_isogeny_strong::<L, N>(level, sk, &s, rng, &mut Default::default()).unwrap();
    let sig = Signature {
        curve: e_sig_out.clone(),
        basis: basis.clone(),
        salt,
        tag,
    };
    rec.ours_accepts = ver_isogeny_strong(params, &sk.pk, &sig, &s, &mut VerifyStats::default());
    assert!(
        rec.ours_accepts,
        "the corrected verifier accepts the honest signature"
    );

    // curves, affine A
    let mut e_vk = sk.pk.curve.clone();
    let mut e_sig = EcCurve::<L>::from_a(&e_sig_out.a).unwrap();
    let a_vk = curve_a(&e_vk);
    let a_sig = curve_a(&e_sig);

    // our points have order 2^(e'+2); the paper's E[2^e'] points are their [4]-multiples.
    // Full-coordinate lifts, consistent within each pair through x(P - Q).
    let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, sk.pk.hint).expect("basis");
    let lift_pair =
        |b: &eclipse_verify::ec::EcBasis<L>, a: &Fp2<L>| -> (Option<Aff>, Option<Aff>) {
            let p = Some(lift(&x_aff(&b.p).unwrap(), a).unwrap());
            let mut q = Some(lift(&x_aff(&b.q).unwrap(), a).unwrap());
            let want = x_aff(&b.pmq).unwrap();
            if !bool::from(sub(&p, &q, a).unwrap().x.ct_equal(&want)) {
                q = neg(&q);
                assert!(
                    bool::from(sub(&p, &q, a).unwrap().x.ct_equal(&want)),
                    "consistent lift of Q"
                );
            }
            (p, q)
        };
    let (pvk_full, qvk_full) = lift_pair(&b_vk, &a_vk); // order 2^(e'+2), any lift of P_vk
    let (mut psig_full, mut qsig_full) = lift_pair(&basis, &a_sig);
    // Algorithm 2 lines 8-9 on the paper's points [4] P_sig, [4] Q_sig:
    // if y(-P_sig) <_{F_p^2} y(P_sig) then (P_sig, Q_sig) <- (-P_sig, -Q_sig)
    {
        let p4 = dbl_iter(&psig_full, 2, &a_sig).unwrap();
        if fp2_less(&p4.y.neg(), &p4.y) {
            psig_full = neg(&psig_full);
            qsig_full = neg(&qsig_full);
        }
    }
    // the lifts agree with the x-only points
    for (full, proj, e) in [(&pvk_full, &b_vk.p, &e_vk), (&psig_full, &basis.p, &e_sig)] {
        let x4 = dbl_iter(full, 2, &curve_a(e)).unwrap().x;
        assert!(bool::from(
            x_aff(&ec_dbl_iter(proj, 2, &mut e.clone()))
                .unwrap()
                .ct_equal(&x4)
        ));
    }
    // the paper's points
    let p_vk = dbl_iter(&pvk_full, 2, &a_vk);
    let q_vk = dbl_iter(&qvk_full, 2, &a_vk);
    let p_sig = dbl_iter(&psig_full, 2, &a_sig);
    let q_sig = dbl_iter(&qsig_full, 2, &a_sig);

    // ---- Algorithm 3
    // line 1: if y(P_sig) <_{F_p^2} y(-P_sig) then  line 2: return False
    let y = &p_sig.as_ref().unwrap().y;
    rec.step1_rejects = fp2_less(y, &y.neg());

    // line 3: (P_vk, Q_vk) = E_vk[2^e]  (the deterministic basis above)
    // line 4: Phi with kernel <([2] P_vk, [2] P_sig), ([2] Q_vk, [2] Q_sig)>: e' - 1 steps.
    // Our chain routine takes the generators two levels above the kernel and runs the
    // e'-step chain, whose stage after e' - 1 steps is Phi and whose last step is the
    // sign-consistent Psi. x-only kernel data is the same for both signs.
    e_sig.normalize_curve_and_a24();
    let mut e12 = ThetaCoupleCurve {
        e1: e_vk.clone(),
        e2: e_sig.clone(),
    };
    let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &basis);

    // lines 6-7: (R, T) a basis of E_vk[p + 1]; R' = Phi(R, 0), T' = Phi(T, 0)
    let full = ec_basis_p_plus_one(&mut e_vk).unwrap();
    let s_bits = bit_length(&s) as usize;
    let sw = params.hsq.s_words();
    let mut mul_s = |p: &EcPoint<L>| ec_mul(p, &s[..sw], s_bits, &mut e_vk);
    let sr = mul_s(&full.p);
    let st_ = mul_s(&full.q);
    let hr = ec_dbl_iter(&full.p, (ep - 1) as usize, &mut e_vk);
    let ht = ec_dbl_iter(&full.q, (ep - 1) as usize, &mut e_vk);
    let special = [
        ThetaCouplePoint::on_e1(full.p.clone()),
        ThetaCouplePoint::on_e1(full.q.clone()),
        ThetaCouplePoint::on_e1(sr),
        ThetaCouplePoint::on_e1(st_),
        ThetaCouplePoint::on_e1(hr),
        ThetaCouplePoint::on_e1(ht),
    ];

    // K1_8 = [2^(e'-1)] t1 with t1 = (P_vk^ours, P_sig^ours), full coordinates
    let k18_1 = dbl_iter(&pvk_full, (ep - 1) as usize, &a_vk);
    let k18_2 = dbl_iter(&psig_full, (ep - 1) as usize, &a_sig);
    let general = |x1: &Option<Aff>, x2: &Option<Aff>| GeneralCouplePoint {
        point: ThetaCouplePoint::new(to_proj(x1), to_proj(x2)),
        diff: ThetaCouplePoint::new(
            to_proj(&sub(&k18_1, x1, &a_vk)),
            to_proj(&sub(&k18_2, x2, &a_sig)),
        ),
    };
    // line 5 as printed: kernel of Psi = <Phi(P_vk, -P_sig), Phi(Q_vk, -Q_sig)>
    let gen_printed = [general(&p_vk, &neg(&p_sig)), general(&q_vk, &neg(&q_sig))];
    // the sign-consistent reading: Phi(P_vk, +P_sig), Phi(Q_vk, +Q_sig)
    let gen_consistent = [general(&p_vk, &p_sig), general(&q_vk, &q_sig)];

    let (mut mid, fin) =
        theta_chain_two_stage_general(ep as u16, &mut e12.clone(), &ker, &special, &gen_printed)
            .expect("the chain of Phi_1 (Phi then Psi)");
    let (mut mid2, _fin2) =
        theta_chain_two_stage_general(ep as u16, &mut e12, &ker, &[], &gen_consistent)
            .expect("the same chain, other sign");
    assert!(proj_equal(
        &mid.structure.dual_null_point(),
        &mid2.structure.dual_null_point()
    ));

    // step 5: orders of the would-be kernel points on A (Phi's codomain)
    rec.step5_orders_as_printed = [
        order_log2(&mut mid, 6, ep + 1),
        order_log2(&mut mid, 7, ep + 1),
    ];
    rec.step5_orders_consistent_sign = [
        order_log2(&mut mid2, 0, ep + 1),
        order_log2(&mut mid2, 1, ep + 1),
    ];

    // step 8 in the sign-consistent reading (Psi = the e'-th step of the chain):
    // [2^(e'-1)] Psi(R') = Psi(Phi([2^(e'-1)] R, 0))  vs  [s] R' = Phi([s] R, 0)
    let lhs = [&fin.points[4], &fin.points[5]];
    let rhs = [&mid.points[2], &mid.points[3]];
    rec.step8_consistent_literal = proj_equal(lhs[0], rhs[0]) && proj_equal(lhs[1], rhs[1]);
    let omega = find_omega(
        &fin.structure.dual_null_point(),
        &mid.structure.dual_null_point(),
    );
    rec.omega_found = omega.is_some();
    if let Some((om, _)) = omega {
        rec.step8_consistent_omega =
            proj_equal(&om.apply(lhs[0]), rhs[0]) && proj_equal(&om.apply(lhs[1]), rhs[1]);
    }

    // lines 9-11
    let psi_defined = rec.step5_orders_as_printed == [Some(1), Some(1)];
    // with the printed kernel points of order 2 there would be a Psi to build (its
    // 8-torsion above the kernel would come from doubling less); they never are
    rec.step8_as_printed = if psi_defined {
        unreachable!("Psi as printed would need building")
    } else {
        None
    };
    rec.accept_as_printed = !rec.step1_rejects && rec.step8_as_printed.unwrap_or(false);
    rec.accept_consistent_sign = !rec.step1_rejects
        && rec.step5_orders_consistent_sign == [Some(1), Some(1)]
        && (rec.step8_consistent_literal || rec.step8_consistent_omega);
    let _ = f;
    rec
}

#[test]
fn algorithm_3_as_printed_level1() {
    let level = level1();
    let mut rng = ShakeRng::new(b"alg3-as-printed", b"p20");
    let sk: SecretKey<L, N> = keygen(&level, &mut rng).unwrap();
    let n = if cfg!(debug_assertions) { 1 } else { 4 };
    let mut any_accept = false;
    for i in 0..n {
        let rec = run_one(&level, &sk, format!("message {i}").as_bytes(), &mut rng);
        eprintln!("signature {i}: {rec:?}");
        assert!(rec.ours_accepts);
        // the two sign-aware pushes are consistent with the group structure:
        // (P_vk, +P_sig) doubles into Phi's kernel, (P_vk, -P_sig) does not
        assert_eq!(
            rec.step5_orders_consistent_sign,
            [Some(1), Some(1)],
            "consistent-sign points have order 2"
        );
        assert_eq!(
            rec.step5_orders_as_printed,
            [Some(level.params.ep() - 1), Some(level.params.ep() - 1)]
        );
        any_accept |= rec.accept_as_printed || rec.accept_consistent_sign;
    }
    eprintln!("any reading of Algorithm 3 accepted an honest signature: {any_accept}");
    // recorded, not asserted: the outcome is the result
}
