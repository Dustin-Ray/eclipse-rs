//! Secret-key re-randomisation (`RandSK`, ePrint 2026/2312, Section 9) and
//! the key-pair check `VerKey` (2026/1169 Definition 3). The public side,
//! `RandPK`, is [`eclipse_verify::rk`].
//!
//! `RandSK(sk, rho)` follows the public walk hop by hop and transfers the
//! secret ideal along it. With the running prime-norm ideal `I` (`phi_I :
//! E_0 -> E_{i-1}`, images of `(P_0, Q_0)` at `2^f`) and the walk's kernel
//! point `K_i = [a_i] P_i + [b_i] Q_i` on the deterministic basis of
//! `E_{i-1}[2^f]` (`(a_i, b_i)` from the hop's index, `(1, u)` or `(s, 1)`
//! with `s` even, [`eclipse_verify::rk::hop_coefficients`]; the hop is the
//! `2^(f-2)`-isogeny with kernel `<[4] K_i>`, [`eclipse_verify::rk`]):
//!
//! 1. `M` = change of basis from `(phi_I(P_0), phi_I(Q_0))` to `(P_i, Q_i)`
//!    (Tate pairings, as key generation computes `M_sk`), so `[4] K_i =
//!    phi_I(G_i)` with `G_i = [4] (c_1 P_0 + c_2 Q_0)`, `(c_1, c_2) = M
//!    (a_i, b_i)`, i.e. the coordinates `(c_1, c_2) mod 2^(f-2)` on the
//!    basis of `E_0[2^(f-2)]`;
//! 2. the `O_0`-ideal of `<G_i>` (KernelDecomposedToIdeal, norm `2^(f-2)`,
//!    with its `1 + i` split when `G_i`'s generator has one);
//! 3. the intersection with `I` (the ideal of `psi_i ∘ phi_I`, as SQIsign's
//!    response composes the challenge ideal with the secret one);
//! 4. its small equivalent ideal of prime norm (the reduction key generation
//!    applies to `D_mix`), so that `IdealToIsogeny` gives an odd-degree
//!    `phi_J : E_0 -> E_i` with images spanning `E_i[2^f]`;
//! 5. `IdealToIsogeny(J)`, whose codomain must be the walk's `E_i` in the
//!    same canonical model (`NormalizeMontgomery` if the translation did not
//!    already land on it); this is the point where `RandSK` checks itself
//!    against `RandPK`.
//!
//! After two hops the endpoint is `E'_vk`, and the key is finished as key
//! generation finishes one: hint and `M'_sk` at `2^t`. `M_sk` is stored
//! modulo `2^t < 2^f`, so hop 1 first regains the images at `2^f` with one
//! `IdealToIsogeny(I_sk)` (three translations in all; the alternative of
//! storing `M_sk` modulo `2^f` in the secret key is measured in
//! ePrint 2026/2312, Section 9). Every random choice inside (the prime-norm
//! enumeration, Qlapoty) is drawn from `SHAKE256("ECLIPSE-rk-sk-v1" || sk ||
//! rho)`, so `RandSK` is a function of `(sk, rho)`.
//!
//! `VerKey(pk, sk)`: `IdealToIsogeny(I_sk)` lands on `E_vk` (same canonical
//! coefficient), the hint is the curve's, and `M_sk` is the change of basis
//! the images give (up to the common sign the x-only discrete logarithm
//! cannot see).

use crate::id2iso::{
    arbitrary_isogeny_evaluation, change_of_basis_matrix_tate, kernel_dlogs_to_ideal_even,
    E0Actions,
};
use crate::mp::{Ibz, Rng, ShakeRng};
use crate::quat::{Mat2x2, QuatAlg, QuatIdeal, Vec2};
use crate::salt_prism::{SecretKey, MAX_SECRETKEY_BYTES};
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint;
use eclipse_verify::ec::normalize::ec_normalize_montgomery;
use eclipse_verify::ec::point::{ec_dbl, ec_dbl_iter};
use eclipse_verify::ec::{EcBasis, EcCurve};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rk::{h_path, hop_coefficients, public_key_at, walk_hop};
use eclipse_verify::salt_prism::{PublicKey, MAX_PUBLICKEY_BYTES};

/// Domain separator of `RandSK`'s randomness.
pub const SK_DS: &[u8] = b"ECLIPSE-rk-sk-v1";

/// Bring `curve` (with `images` on it) onto the model of `target`: `None`
/// if the curves are not isomorphic. The translation's codomain is already
/// the canonical model in practice; otherwise the canonical model is
/// recomputed from a 4-torsion point of the images.
fn align<L: FpBackend + PrimePrecomp>(
    curve: &mut EcCurve<L>,
    images: &mut EcBasis<L>,
    target: &EcCurve<L>,
) -> Option<()> {
    let f = L::TWO_ADIC_EXPONENT as usize;
    curve.normalize();
    curve.is_a24_computed_and_normalized = false;
    let mut t = target.clone();
    t.normalize();
    if bool::from(curve.a.ct_equal(&t.a)) {
        return Some(());
    }
    if !bool::from(curve.j_inv().ct_equal(&t.j_inv())) {
        return None;
    }
    let pts = [images.p.clone(), images.q.clone(), images.pmq.clone()];
    for pt in pts.iter() {
        let t4 = ec_dbl_iter(pt, f - 2, curve);
        let t2 = ec_dbl(&t4, curve);
        if bool::from(t2.x.ct_is_zero()) {
            continue;
        }
        let mut c = curve.clone();
        let mut im = images.clone();
        ec_normalize_montgomery(&mut c, &t4, Some(&mut im))?;
        c.normalize();
        c.is_a24_computed_and_normalized = false;
        if bool::from(c.a.ct_equal(&t.a)) {
            *curve = c;
            *images = im;
            return Some(());
        }
    }
    None
}

/// `IdealToIsogeny` of `ideal` aligned onto `target`.
fn translate_onto<L: FpBackend + PrimePrecomp, const N: usize>(
    ideal: &QuatIdeal<N>,
    target: &EcCurve<L>,
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    rng: &mut impl Rng,
) -> Option<(EcCurve<L>, EcBasis<L>)> {
    let (mut curve, mut images) = arbitrary_isogeny_evaluation::<L, N>(ideal, alg, act, rng)?;
    align(&mut curve, &mut images, target)?;
    Some((curve, images))
}

/// `RandSK(sk, rho)` with the key's torsion `t`: the derived secret key,
/// whose public key is byte-identical to `RandPK(pk, rho)`'s. `None` on a
/// translation failure or if the transferred ideal does not land on the
/// walk's curve (neither happens for a key from key generation).
pub fn rand_sk_torsion<L: FpBackend + PrimePrecomp, const N: usize>(
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    equiv_norm_bits: u32,
    fp_bytes: usize,
    t: u32,
    sk: &SecretKey<L, N>,
    rho: &[u8],
) -> Option<SecretKey<L, N>> {
    let f = L::TWO_ADIC_EXPONENT;
    let w = L::ORDER_WORDS;
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let skb = sk.to_bytes_torsion(t, fp_bytes, &mut skbuf);
    let mut rng = ShakeRng::from_parts(&[SK_DS, skb, rho]);
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkb = sk.pk.to_bytes(&mut pkbuf);
    let rr = h_path::<L>(&pkb[..pkb.len() - 1], rho);

    // the images of (P0, Q0) at 2^f on E_vk
    let mut ideal = sk.secret_ideal;
    let (mut curve, mut images) = translate_onto(&ideal, &sk.pk.curve, alg, act, &mut rng)?;
    // the hop's degree 2^h, h = f - 2: the kernel is <[4] K_i>
    let h = f - 2;
    let two_h = Ibz::<N>::one().mul_2exp(h);
    for r in rr.iter() {
        // [4] K_i = [4] ([a] P_i + [b] Q_i) = phi_I([4] (c1 P0 + c2 Q0))
        let (basis, _) = ec_curve_to_basis_2f_to_hint(&mut curve, f, 0)?;
        let m: Mat2x2<N> = change_of_basis_matrix_tate(&basis, &images, &mut curve, f)?;
        let (a, b) = hop_coefficients::<L>(r);
        let mut a_i = Ibz::<N>::from_digits(&a[..w]);
        a_i.set_bound(f as i32 + 1);
        let mut b_i = Ibz::<N>::from_digits(&b[..w]);
        b_i.set_bound(f as i32 + 1);
        let mut c = m.eval(&Vec2([a_i, b_i]));
        for x in c.0.iter_mut() {
            *x = x.modulo(&two_h);
        }
        let (ideal_k, split) = kernel_dlogs_to_ideal_even(&c, h, alg, act)?;
        // I <- I ∩ I_K, then its prime-norm equivalent
        let inter = QuatIdeal::intersect_o0(&ideal_k, &ideal, Some(&split));
        let (_, mut next) = inter.small_equivalent_coprime(Some(&Ibz::zero()), alg, &mut rng)?;
        if next.norm.bitsize() > equiv_norm_bits as i32 {
            return None;
        }
        next.norm.set_bound(equiv_norm_bits as i32 + 1);
        // the walk's E_i, and phi_J onto it
        let target = walk_hop(&mut curve, r)?;
        let (c2, im2) = translate_onto(&next, &target, alg, act, &mut rng)?;
        ideal = next;
        curve = c2;
        images = im2;
    }
    // finish as key generation does: hint and M at 2^t
    let (canonical, hint) = ec_curve_to_basis_2f_to_hint(&mut curve, t, 0)?;
    let msk: Mat2x2<N> = change_of_basis_matrix_tate(&canonical, &images, &mut curve, t)?;
    let pk = public_key_at(curve, t)?;
    debug_assert_eq!(pk.hint, hint);
    Some(SecretKey {
        pk,
        secret_ideal: ideal,
        msk,
    })
}

/// `VerKey(pk, sk)` with the key's torsion `t`: whether `sk` is a secret key
/// for `pk` (`IdealToIsogeny(I_sk)` lands on `E_vk`, the hint is the
/// curve's, `M_sk` is the images' change of basis up to sign). `rng` feeds
/// the translation.
pub fn ver_key_torsion<L: FpBackend + PrimePrecomp, const N: usize>(
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    t: u32,
    pk: &PublicKey<L>,
    sk: &SecretKey<L, N>,
    rng: &mut impl Rng,
) -> bool {
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let mut skpk = [0u8; MAX_PUBLICKEY_BYTES];
    if pk.to_bytes(&mut pkbuf) != sk.pk.to_bytes(&mut skpk) {
        return false;
    }
    let Some((mut curve, images)) = translate_onto(&sk.secret_ideal, &pk.curve, alg, act, rng)
    else {
        return false;
    };
    let Some((canonical, hint)) = ec_curve_to_basis_2f_to_hint(&mut curve, t, 0) else {
        return false;
    };
    if hint != pk.hint {
        return false;
    }
    let Some(m) = change_of_basis_matrix_tate::<L, N>(&canonical, &images, &mut curve, t) else {
        return false;
    };
    let two_t = Ibz::<N>::one().mul_2exp(t);
    let same = |sign: bool| {
        (0..2).all(|i| {
            (0..2).all(|j| {
                let x = if sign {
                    m.0[i][j].neg().modulo(&two_t)
                } else {
                    m.0[i][j].modulo(&two_t)
                };
                x == sk.msk.0[i][j].modulo(&two_t)
            })
        })
    };
    same(false) || same(true)
}

/// A secret key for the codomain of a known `2^e`-isogeny from `E_0`: the
/// hop-to-ideal step of `RandSK` with the trivial secret ideal, for one
/// hop of any length `e <= f`. `kernel` holds the coordinates of the
/// kernel generator on the basis `[2^(f-e)] (P_0, Q_0)` of `E_0[2^e]`; its
/// `O_0`-ideal is taken (KernelToIdeal; a factor `1 + i` the generator may
/// carry is an endomorphism of `E_0` of degree 2 and leaves the ideal
/// class, hence the codomain, unchanged, so it is dropped), reduced to a
/// prime-norm equivalent as key generation reduces `D_mix`, and translated
/// onto `target`, the codomain in its canonical model; the key is then
/// finished as key generation finishes one (hint and `M_sk` at `2^t`).
/// `None` if the translation does not land on `target` (the kernel is not
/// the walk's, or `target` is the Frobenius conjugate of the codomain), on
/// a translation failure, or if the reduced norm exceeds
/// `equiv_norm_bits`. `rng` feeds the enumeration and the translation, so
/// the key is a function of `(kernel, target, rng)`.
#[allow(clippy::too_many_arguments)]
pub fn secret_key_from_walk<L: FpBackend + PrimePrecomp, const N: usize>(
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    equiv_norm_bits: u32,
    t: u32,
    e: u32,
    kernel: &Vec2<N>,
    target: &EcCurve<L>,
    rng: &mut impl Rng,
) -> Option<SecretKey<L, N>> {
    debug_assert!(e <= L::TWO_ADIC_EXPONENT && t <= L::TWO_ADIC_EXPONENT);
    let two_e = Ibz::<N>::one().mul_2exp(e);
    let mut c = *kernel;
    for x in c.0.iter_mut() {
        *x = x.modulo(&two_e);
    }
    let (ideal_k, _split) = kernel_dlogs_to_ideal_even(&c, e, alg, act)?;
    let (_, mut ideal) = ideal_k.small_equivalent_coprime(Some(&Ibz::zero()), alg, rng)?;
    if ideal.norm.bitsize() > equiv_norm_bits as i32 {
        return None;
    }
    ideal.norm.set_bound(equiv_norm_bits as i32 + 1);
    let (mut curve, images) = translate_onto(&ideal, target, alg, act, rng)?;
    let (canonical, hint) = ec_curve_to_basis_2f_to_hint(&mut curve, t, 0)?;
    let msk: Mat2x2<N> = change_of_basis_matrix_tate(&canonical, &images, &mut curve, t)?;
    let pk = public_key_at(curve, t)?;
    debug_assert_eq!(pk.hint, hint);
    Some(SecretKey {
        pk,
        secret_ideal: ideal,
        msk,
    })
}
