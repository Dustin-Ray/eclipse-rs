//! The wire format of ECLIPSE, canonical and
//! strictly decoded (P15). SUF-CMA is a statement about `(msg, sigma)` as
//! bytes: Algorithms 2 and 3 make the isogeny representation unique, this
//! module makes the bytes unique, so that every accepted signature has
//! exactly one accepted byte string.
//!
//! ```text
//! pk  = A(E_vk)  || hint_vk
//! sig = A(E_sig) || hint_sig || m00 || (m01 || m10  or  m10 || m11) || salt || tag
//! ```
//!
//! Three of the four coefficients are transmitted (wire format v3, P21
//! lever 1); the fourth is recovered from the isotropy of the kernel:
//! `e(P_sig, Q_sig) = e(P_vk, Q_vk)^-1` at order `2^(e'+2)`, so `det M =
//! m00 m11 - m01 m10 = -log_{e(P, Q)} e(P_vk, Q_vk) mod 2^(e'+2)` for the
//! hint bases `(P, Q)` of `E_sig` and `(P_vk, Q_vk)` of `E_vk` (two Weil
//! pairings and one 2-adic discrete logarithm in `F_p^2`, no ambiguity:
//! the pairings live at exactly the coefficients' modulus). `det M` is odd
//! (both pairings are primitive), so either `m00` is odd, and `m11 = (det
//! M + m01 m10) / m00` is recovered from `(m00, m01, m10)`, or `m00` is
//! even, then `m01 m10` is odd and `m01 = (m00 m11 - det M) / m10` is
//! recovered from `(m00, m10, m11)`: the first transmitted coefficient's
//! parity tells the decoder which two follow (ePrint 2026/2312, Section 6).
//!
//! `A` is the canonical Montgomery coefficient (`2 FP_ENCODED_BYTES`,
//! canonical `Fp2`), the hint one byte, the four scalars the coefficients
//! of `(P_sig, Q_sig)` in the deterministic basis `(P, Q)` of
//! `E_sig[2^(e'+2)]` given by the hint (`P_sig = [m00] P + [m10] Q`, `Q_sig
//! = [m01] P + [m11] Q`), each `ceil((e'+2)/8)` bytes little-endian, and
//! the salt `k/8` bytes. Unlike salt-PRISM's format, every bit of the
//! `2^(e'+2)`-torsion coefficients is transmitted: the verifier rejects a
//! signature point moved by the 2-torsion or the 4-torsion above the
//! kernel (P14), so those bits are part of the object, not redundancy. The
//! matrix is normalised as SQIsign's `NormalizeMatrix` (the first entry that
//! negation moves, neither `0` nor `2^(e'+1)`, lies below `2^(e'+1)`): on
//! the Kummer line `(P_sig, Q_sig)` and
//! `(-P_sig, -Q_sig)` are the same data, so `M` and `-M` would otherwise
//! both be accepted. This is where Algorithm 2's canonical sign and
//! Algorithm 3's step 1 live in this implementation.
//!
//! The decoder is strict; each rule closes one way of encoding the same
//! object twice:
//!
//! 1. curve model: `A` must be the canonical coefficient of its curve
//!    (the largest of the six Montgomery coefficients, the model the theta
//!    splitting produces, spec `NormalizeMontgomery`), recomputed from a
//!    4-torsion point of the hint basis and compared; `A = ±2` rejected;
//!    curves with `j` in `{0, 1728}` rejected (their extra automorphisms
//!    would give one kernel several encodings);
//! 2. field elements: exactly `FP_ENCODED_BYTES` per `Fp` element,
//!    little-endian, below `p` (the canonical `Fp2` decoder);
//! 3. hints: the hint must be the one `TorsionBasisToHint` produces for
//!    the curve (recomputed and compared), for the public key and for the
//!    signature; a stray hint whose basis happens to have full order would
//!    encode the same points under other coefficients;
//! 4. coefficients: exactly `e' + 2` bits each, the matrix normalised, the
//!    points they give of order `2^(e'+2)`;
//! 5. salt: exactly `k` bits, no structure;
//! 6. fixed length, no counter, no length prefix, no trailing bytes.
//!
//! Decoding is a bijection onto the encoder's image on the objects the
//! verifier accepts, so `encode(decode(b)) = b` for every accepted `b`
//! (`crates/eclipse-rs/tests/eclipse_encoding.rs`).
//!
//! The tag (P19 D1, width from P21 lever 3) is the first `tag_bytes` of the
//! high half of the `2n`-bit `Hsquares` digest, `n = e' - 1`; `lambda / 8`
//! bytes by default: the BUFF message binding (SQIsign spec 8.4.1),
//! recomputed and compared by the verifier before anything else; message-
//! bound signatures at `(n + 8 tag_bytes) / 2 = 160 / 224 / 288` bits.
//!
//! Sizes: `pk = 2 FP + 1`, `sig = 2 FP + 1 + 3 ceil((e'+2)/8) + k/8 +
//! lambda/8`, so 83 / 129 / 169 and 206 / 300 / 388 bytes at levels I /
//! III / V (wire format v2 carried four coefficients and an `n`-bit tag:
//! 239 / 341 / 437). The decoder needs the public key, for `e(P_vk, Q_vk)`.

use super::{is_canonical, EclipseParams};
use crate::ec::basis::{ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint};
use crate::ec::pairing::{ec_dlog_2_tate, fp2_dlog_2e_fixed, weil, DlogTable};
use crate::ec::point::{ec_biscalar_mul_verif, test_basis_order_twof};
use crate::ec::{has_extra_automorphisms, EcBasis, EcCurve, MAX_ORDER_WORDS};
use crate::fp::{Fp2, FpBackend};
use crate::hash::{MAX_SALT_BYTES, MAX_TAG_BYTES};
use crate::precomp::PrimePrecomp;
use crate::salt_prism::encode::{
    add_mod_2exp, below_2exp, fp2_bytes, inv_mod_2exp, is_normalized, mask_2exp, mul_mod_2exp,
    neg_mod_2exp, scalar_from_bytes, scalar_to_bytes, sub_mod_2exp, Scalar,
};
pub use crate::salt_prism::encode::{
    public_key_bytes, public_key_to_bytes, MAX_SIGNATURE_BYTES, PUBLICKEY_BYTES_LEVEL1,
    PUBLICKEY_BYTES_LEVEL3, PUBLICKEY_BYTES_LEVEL5,
};
pub use crate::salt_prism::MAX_PUBLICKEY_BYTES;
use crate::salt_prism::{PublicKey, Signature};

/// Encoded signature, level I: `83 + 3 * 25 + 32 + 16`.
pub const SIGNATURE_BYTES_LEVEL1: usize = PUBLICKEY_BYTES_LEVEL1 + 3 * 25 + 32 + 16;
/// Encoded signature, level III: `129 + 3 * 33 + 48 + 24`.
pub const SIGNATURE_BYTES_LEVEL3: usize = PUBLICKEY_BYTES_LEVEL3 + 3 * 33 + 48 + 24;
/// Encoded signature, level V: `169 + 3 * 41 + 64 + 32`.
pub const SIGNATURE_BYTES_LEVEL5: usize = PUBLICKEY_BYTES_LEVEL5 + 3 * 41 + 64 + 32;

/// Bits of one coefficient: `e' + 2`, the full torsion of the points.
pub const fn coefficient_bits(params: &EclipseParams) -> u32 {
    params.torsion()
}

/// Bytes of one coefficient: `ceil((e' + 2) / 8)`.
pub const fn coefficient_bytes(params: &EclipseParams) -> usize {
    (coefficient_bits(params) as usize).div_ceil(8)
}

/// Encoded signature length for the prime and level.
pub fn signature_bytes<L: FpBackend>(params: &EclipseParams) -> usize {
    fp2_bytes::<L>()
        + 1
        + 3 * coefficient_bytes(params)
        + params.hsq.salt_bytes
        + params.hsq.tag_bytes()
}

/// The public key's side of the determinant recovery: the hint basis of
/// `E_vk[2^(e'+2)]` (order tested) and the discrete-logarithm table of its
/// Weil pairing `e(P_vk, Q_vk)`. `None` on a malformed key. Computed once
/// per key by [`super::PreparedPublicKey`], per decoding otherwise.
pub fn public_key_dlog_table<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
) -> Option<DlogTable<L>> {
    let t = params.torsion();
    let mut e_vk = pk.curve.clone();
    let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint)?;
    if !test_basis_order_twof(&b_vk, &e_vk, t as usize) {
        return None;
    }
    let z_vk = weil(t, &b_vk.p, &b_vk.q, &b_vk.pmq, &mut e_vk);
    DlogTable::new(&z_vk, t)
}

/// `det M mod 2^(e'+2)` from the two Weil pairings: `-log_{e(P, Q)}
/// e(P_vk, Q_vk)` for the hint basis `(P, Q)` of `E_sig[2^(e'+2)]` and the
/// hint basis of `E_vk[2^(e'+2)]` rebuilt from the public key. `None` if a
/// pairing is not primitive (a basis of the wrong order).
pub fn determinant_mod_2t<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    e_sig: &mut EcCurve<L>,
    b_sig: &EcBasis<L>,
) -> Option<Scalar> {
    let table = public_key_dlog_table(params, pk)?;
    determinant_with_table(params, &table, e_sig, b_sig)
}

/// [`determinant_mod_2t`] with the public key's side given: `z_sig =
/// e(P, Q) = z_vk^y` by the fixed-base logarithm, and `z_sig^det = z_vk^-1`
/// gives `det = -y^-1 mod 2^(e'+2)`. `None` if `y` is even (`z_sig` not
/// primitive) or not in the subgroup.
pub fn determinant_with_table<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    table: &DlogTable<L>,
    e_sig: &mut EcCurve<L>,
    b_sig: &EcBasis<L>,
) -> Option<Scalar> {
    let t = params.torsion();
    if table.bits() != t {
        return None;
    }
    let z_sig = weil(t, &b_sig.p, &b_sig.q, &b_sig.pmq, e_sig);
    let mut y = [0u64; MAX_ORDER_WORDS];
    fp2_dlog_2e_fixed(&mut y[..L::ORDER_WORDS], &z_sig, table)?;
    mask_2exp(&mut y, t);
    let y_inv = inv_mod_2exp(&y, t)?;
    let det = neg_mod_2exp(&y_inv, t);
    if det[0] & 1 == 0 {
        return None;
    }
    Some(det)
}

/// The transmitted three of a normalised matrix and the recovered fourth:
/// `(index of the omitted entry, the three in order)`. `m00` odd: omit
/// `m11`; else omit `m01` (`m10` is then odd).
pub(crate) fn omitted_index(m: &[Scalar; 4]) -> usize {
    if m[0][0] & 1 == 1 {
        3
    } else {
        1
    }
}

/// Recover the omitted entry from the other three and `det M`, in place.
/// `None` if the pivot is even (no valid matrix has that shape).
pub(crate) fn recover_coefficient(
    m: &mut [Scalar; 4],
    omitted: usize,
    det: &Scalar,
    t: u32,
) -> Option<()> {
    match omitted {
        // m11 = (det + m01 m10) / m00
        3 => {
            let inv = inv_mod_2exp(&m[0], t)?;
            let num = add_mod_2exp(det, &mul_mod_2exp(&m[1], &m[2], t), t);
            m[3] = mul_mod_2exp(&num, &inv, t);
        }
        // m01 = (m00 m11 - det) / m10
        1 => {
            let inv = inv_mod_2exp(&m[2], t)?;
            let num = sub_mod_2exp(&mul_mod_2exp(&m[0], &m[3], t), det, t);
            m[1] = mul_mod_2exp(&num, &inv, t);
        }
        _ => return None,
    }
    Some(())
}

/// Rules 1 and 3 for a curve given with a hint: the hint is the canonical
/// one, its basis has order `2^t`, and `A` is the canonical coefficient.
/// Returns the basis.
pub(crate) fn check_curve<L: FpBackend + PrimePrecomp>(
    curve: &mut EcCurve<L>,
    hint: u8,
    t: u32,
) -> Option<EcBasis<L>> {
    // j in {0, 1728}: automorphisms beyond the sign would let one kernel
    // have several accepted encodings
    if has_extra_automorphisms(curve) {
        return None;
    }
    let (_, canonical_hint) =
        ec_curve_to_basis_2f_to_hint(&mut curve.clone(), L::TWO_ADIC_EXPONENT, t)?;
    if hint != canonical_hint {
        return None;
    }
    let b = ec_curve_to_basis_2f_from_hint(curve, t, hint)?;
    if !test_basis_order_twof(&b, curve, t as usize) {
        return None;
    }
    if !is_canonical(curve, &b, t) {
        return None;
    }
    Some(b)
}

/// Strict `public_key_from_bytes`: exact length, canonical `A` (`Fp2` and
/// curve model), `A != ±2`, the canonical hint.
pub fn public_key_from_bytes<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    bytes: &[u8],
) -> Option<PublicKey<L>> {
    let n = fp2_bytes::<L>();
    if bytes.len() != n + 1 {
        return None;
    }
    let a = Fp2::<L>::decode(&bytes[..n])?;
    let mut curve = EcCurve::<L>::from_a(&a)?;
    let hint = bytes[n];
    check_curve(&mut curve, hint, params.torsion())?;
    let mut curve_out = EcCurve::<L>::from_a(&a)?;
    curve_out.is_a24_computed_and_normalized = false;
    Some(PublicKey {
        curve: curve_out,
        hint,
    })
}

/// The coefficient matrix of `(P_sig, Q_sig)` in the hint basis of
/// `E_sig[2^(e'+2)]`, normalised, with the hint. `None` if the points are
/// not in the span (a malformed signature).
pub fn signature_matrix<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    sig: &Signature<L>,
) -> Option<([Scalar; 4], u8)> {
    signature_matrix_at(params.torsion(), sig)
}

/// [`signature_matrix`] at the torsion `2^t` given as a value.
pub fn signature_matrix_at<L: FpBackend + PrimePrecomp>(
    t: u32,
    sig: &Signature<L>,
) -> Option<([Scalar; 4], u8)> {
    let mut e = sig.curve.clone();
    let (b_can, hint) = ec_curve_to_basis_2f_to_hint(&mut e, L::TWO_ADIC_EXPONENT, t)?;
    let d = ec_dlog_2_tate(&b_can, &sig.basis, &mut e, t)?;
    // P_sig = [r1] P + [r2] Q, Q_sig = [s1] P + [s2] Q, modulo 2^(e'+2)
    let mut m = [d[0], d[2], d[1], d[3]];
    for x in m.iter_mut() {
        mask_2exp(x, t);
    }
    match is_normalized(&m, t) {
        Some(true) => {}
        Some(false) => {
            for x in m.iter_mut() {
                *x = neg_mod_2exp(x, t);
            }
        }
        None => return None,
    }
    Some((m, hint))
}

/// `signature_to_bytes`. Returns the length written, `None` if the
/// signature's points are not a pair of order `2^(e'+2)` in the span of
/// the hint basis. The encoder does not check canonicality of `A` (the
/// signer's curves are canonical); the decoder does.
pub fn signature_to_bytes<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    sig: &Signature<L>,
    out: &mut [u8],
) -> Option<usize> {
    let (m, hint) = signature_matrix(params, sig)?;
    let cb = coefficient_bytes(params);
    let a = sig.curve.a.mul(&sig.curve.c.inv());
    let enc = a.encode();
    let mut n = enc.len();
    out[..n].copy_from_slice(&enc[..]);
    out[n] = hint;
    n += 1;
    let omitted = omitted_index(&m);
    for (i, x) in m.iter().enumerate() {
        if i == omitted {
            continue;
        }
        scalar_to_bytes(x, &mut out[n..n + cb]);
        n += cb;
    }
    let sb = params.hsq.salt_bytes;
    out[n..n + sb].copy_from_slice(&sig.salt[..sb]);
    n += sb;
    let tb = params.hsq.tag_bytes();
    out[n..n + tb].copy_from_slice(&sig.tag[..tb]);
    Some(n + tb)
}

/// Strict `signature_from_bytes`: see the module documentation for the
/// six rules. The public key (already decoded, so canonical) supplies
/// `e(P_vk, Q_vk)` for the recovery of the omitted coefficient.
pub fn signature_from_bytes<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    bytes: &[u8],
) -> Option<Signature<L>> {
    let table = public_key_dlog_table(params, pk)?;
    signature_from_bytes_with_table(params, &table, bytes)
}

/// [`signature_from_bytes`] with the public key's determinant table given
/// (the prepared key's, P25), so that the key's basis and pairing are not
/// recomputed per signature.
pub fn signature_from_bytes_with_table<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    table: &DlogTable<L>,
    bytes: &[u8],
) -> Option<Signature<L>> {
    if bytes.len() != signature_bytes::<L>(params) {
        return None;
    }
    let t = params.torsion();
    let cb = coefficient_bytes(params);
    let n = fp2_bytes::<L>();
    let a = Fp2::<L>::decode(&bytes[..n])?;
    let mut curve = EcCurve::<L>::from_a(&a)?;
    let hint = bytes[n];
    let mut pos = n + 1;
    let mut m = [[0u64; MAX_ORDER_WORDS]; 4];
    // the three transmitted coefficients: m00, then (m01, m10) if m00 is
    // odd, else (m10, m11)
    m[0] = scalar_from_bytes(&bytes[pos..pos + cb]);
    pos += cb;
    let omitted = omitted_index(&m);
    let slots: [usize; 2] = if omitted == 3 { [1, 2] } else { [2, 3] };
    for &i in &slots {
        m[i] = scalar_from_bytes(&bytes[pos..pos + cb]);
        pos += cb;
    }
    for &i in &[0, slots[0], slots[1]] {
        if !below_2exp(&m[i], t) {
            return None;
        }
    }
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.hsq.salt_bytes;
    salt[..sb].copy_from_slice(&bytes[pos..pos + sb]);
    pos += sb;
    let mut tag = [0u8; MAX_TAG_BYTES];
    let tb = params.hsq.tag_bytes();
    tag[..tb].copy_from_slice(&bytes[pos..pos + tb]);

    let b = check_curve(&mut curve, hint, t)?;
    // the fourth coefficient from the isotropy of the kernel, then the
    // normalisation rule on the whole matrix
    let det = determinant_with_table(params, table, &mut curve, &b)?;
    recover_coefficient(&mut m, omitted, &det, t)?;
    if is_normalized(&m, t) != Some(true) {
        return None;
    }
    let w = L::ORDER_WORDS;
    let tb = t as usize;
    let p = ec_biscalar_mul_verif(&m[0][..w], &m[2][..w], tb, &b, &mut curve)?;
    let q = ec_biscalar_mul_verif(&m[1][..w], &m[3][..w], tb, &b, &mut curve)?;
    let d0 = sub_mod_2exp(&m[0], &m[1], t);
    let d1 = sub_mod_2exp(&m[2], &m[3], t);
    let pmq = ec_biscalar_mul_verif(&d0[..w], &d1[..w], tb, &b, &mut curve)?;
    let basis = EcBasis::new(p, q, pmq);
    if !test_basis_order_twof(&basis, &curve, t as usize) {
        return None;
    }
    let mut curve_out = EcCurve::<L>::from_a(&a)?;
    curve_out.is_a24_computed_and_normalized = false;
    Some(Signature {
        curve: curve_out,
        basis,
        salt,
        tag,
    })
}
