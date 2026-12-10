//! MIKE key compatibility, the verifier's side ("one key, both roles",
//! ePrint 2026/2312, Section 10). A MIKE public key is the Montgomery
//! coefficient of a supersingular curve in MIKE's canonical model; the
//! ECLIPSE public key of the same curve is that curve in ECLIPSE's canonical
//! model with its hint byte. Both directions are arithmetic on a public
//! value: a verifier holding MIKE's encoding of an identity key recomputes
//! ECLIPSE's ([`crate::mike::public_key_from_mike`]), and every ECLIPSE public key has a
//! MIKE encoding ([`crate::mike::public_key_to_mike`]). The reverse direction is an
//! encoding only: it does not make a key from ECLIPSE's key generation a
//! MIKE key, since a MIKE key is the end of a `2^e`-walk from MIKE's `E_0`
//! and an ECLIPSE key is `E_0 / I_sk` for an ideal of prime norm.
//!
//! The two canonical forms. A curve with full rational 2-torsion has six
//! Montgomery coefficients, one per choice of the 2-torsion point sent to
//! `(0, 0)` and of the sign ([`crate::ec::normalize::ec_montgomery_coefficients`]). ECLIPSE keeps
//! the largest of the six under the little-endian comparison of the
//! encoding `re || im`, that is by `(im, re)` (`NormalizeMontgomery` of the
//! SQIsign reference; ours). MIKE keeps the smallest of twelve, the six of
//! the curve and the six of its Frobenius conjugate `E^(p)` (the conjugates
//! of the coefficients), under the same comparison (theirs:
//! `normalize_curve` of mike_rs, `_normalize_montgomery` of mike_py). A
//! MIKE public key therefore names the pair `{E, E^(p)}`, and the published
//! coefficient may belong to the conjugate of the walk's codomain;
//! [`crate::mike::mike_canonical`] says which, and the signer's derivation
//! (`eclipse_rs::mike`) chooses the kernel accordingly. Nothing here
//! depends on MIKE's parameters: the functions take a coefficient on the
//! crate's prime and work on any set that shares it.

use crate::ec::basis::ec_curve_to_basis_2f_to_hint;
use crate::ec::normalize::ec_montgomery_coefficients;
use crate::ec::point::{ec_dbl, ec_dbl_iter};
use crate::ec::EcCurve;
use crate::eclipse::SufLevel;
use crate::fp::{Fp2, FpBackend};
use crate::precomp::PrimePrecomp;
use crate::rk::public_key_at;
use crate::salt_prism::PublicKey;

/// The six Montgomery coefficients of the curve `y^2 = x^3 + A x^2 + x`
/// ([`crate::ec::normalize::ec_montgomery_coefficients`] at a point of order 4 not above
/// `(0, 0)`, found from the deterministic basis of `E[2^f]`). `None` if `A`
/// is singular or the bounded basis search fails on the curve.
pub fn montgomery_coefficients<L: FpBackend + PrimePrecomp>(a: &Fp2<L>) -> Option<[Fp2<L>; 6]> {
    let f = L::TWO_ADIC_EXPONENT;
    let mut curve = EcCurve::<L>::from_a(a)?;
    let (basis, _) = ec_curve_to_basis_2f_to_hint(&mut curve, f, 0)?;
    for pt in [&basis.p, &basis.q, &basis.pmq] {
        let t4 = ec_dbl_iter(pt, (f - 2) as usize, &mut curve);
        let t2 = ec_dbl(&t4, &curve);
        if bool::from(t2.x.ct_is_zero()) {
            continue;
        }
        return ec_montgomery_coefficients(&t4);
    }
    None
}

/// ECLIPSE's canonical coefficient: the largest of the six.
fn largest<L: FpBackend>(six: &[Fp2<L>; 6]) -> Fp2<L> {
    let mut max = six[0].clone();
    for c in &six[1..] {
        let ctl = max.less_than(c);
        max = Fp2::select(&max, c, ctl);
    }
    max
}

/// MIKE's canonical coefficient of the pair `{E, E^(p)}`: the smallest of
/// the six and their conjugates, the first on ties (as mike_rs's
/// `ct_find_smallest_in_array`), and whether it is one of the conjugates.
fn smallest_of_twelve<L: FpBackend>(six: &[Fp2<L>; 6]) -> (Fp2<L>, bool) {
    let mut min = six[0].clone();
    let mut from_conjugate = false;
    for (i, c) in six.iter().enumerate() {
        for (conj, cand) in [(false, c.clone()), (true, c.conjugate())] {
            if i == 0 && !conj {
                continue;
            }
            if bool::from(cand.less_than(&min)) {
                min = cand;
                from_conjugate = conj;
            }
        }
    }
    (min, from_conjugate)
}

/// The canonical model of the curve `A` gives under ECLIPSE's rule
/// (`NormalizeMontgomery`, the largest of the six coefficients), as key
/// generation publishes it, with `A24` left uncomputed. `None` if `A` is
/// singular or the basis search fails on the curve.
pub fn canonical_model<L: FpBackend + PrimePrecomp>(a: &Fp2<L>) -> Option<EcCurve<L>> {
    let six = montgomery_coefficients::<L>(a)?;
    EcCurve::<L>::from_a(&largest(&six))
}

/// MIKE's canonical coefficient of the curve `A` gives: the smallest of the
/// twelve coefficients of the curve and of its Frobenius conjugate, and
/// whether it is a coefficient of the conjugate (so that MIKE, publishing
/// the curve `A` names, would publish `E^(p)` and not `E`). `None` if `A` is
/// singular or the basis search fails on the curve.
pub fn mike_canonical<L: FpBackend + PrimePrecomp>(a: &Fp2<L>) -> Option<(Fp2<L>, bool)> {
    let six = montgomery_coefficients::<L>(a)?;
    Some(smallest_of_twelve(&six))
}

/// The ECLIPSE public key a MIKE public key names: the published curve in
/// ECLIPSE's canonical model with the hint at `2^t`, `t = e' + 2` the
/// torsion of the level `L`. `mike_pk` is MIKE's encoding, `re || im` of the
/// coefficient, `2 FpEncodedBytes` bytes (the crate's own `Fp2` encoding).
/// The input must be MIKE's canonical form of the curve, as MIKE's own
/// decoder requires before a shared secret. `None` if the bytes are not a
/// field element, the coefficient is singular, the encoding is not MIKE's
/// canonical one, or the basis search fails.
pub fn public_key_from_mike<L: SufLevel>(mike_pk: &[u8]) -> Option<PublicKey<L>> {
    let a = Fp2::<L>::decode(mike_pk)?;
    let six = montgomery_coefficients::<L>(&a)?;
    let (canonical, _) = smallest_of_twelve(&six);
    if !bool::from(canonical.ct_equal(&a)) {
        return None;
    }
    let curve = EcCurve::<L>::from_a(&largest(&six))?;
    public_key_at(curve, L::PARAMS.torsion())
}

/// MIKE's encoding of the curve an ECLIPSE public key names: the smallest
/// of the twelve coefficients, `re || im`, written to the front of `out`
/// (`2 FpEncodedBytes` bytes). An encoding only: it does not make a key
/// from ECLIPSE's key generation a MIKE key. `None` if `out` is too short
/// or the basis search fails on the curve.
pub fn public_key_to_mike<'a, L: FpBackend + PrimePrecomp>(
    pk: &PublicKey<L>,
    out: &'a mut [u8],
) -> Option<&'a [u8]> {
    let (canonical, _) = mike_canonical::<L>(&pk.curve.a)?;
    let enc = canonical.encode();
    let n = enc.len();
    if out.len() < n {
        return None;
    }
    out[..n].copy_from_slice(&enc);
    Some(&out[..n])
}

impl<L: SufLevel> PublicKey<L> {
    /// [`crate::mike::public_key_from_mike`] as a constructor: the ECLIPSE
    /// public key a MIKE public key names, with the hint at the level's
    /// torsion.
    pub fn from_mike_bytes(mike_pk: &[u8]) -> Option<Self> {
        public_key_from_mike::<L>(mike_pk)
    }

    /// [`crate::mike::public_key_to_mike`] as a method: MIKE's encoding of the curve this
    /// key names, written to the front of `out`.
    pub fn to_mike_bytes<'a>(&self, out: &'a mut [u8]) -> Option<&'a [u8]> {
        public_key_to_mike::<L>(self, out)
    }
}
