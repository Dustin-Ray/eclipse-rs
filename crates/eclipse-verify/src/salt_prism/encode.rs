//! The salt-PRISM wire format (paper Section 7.2, coefficient encoding),
//! canonical and strictly decoded:
//!
//! ```text
//! pk  = A(E_vk) || hint_vk
//! sig = A(E_sig) || hint_sig || m00 || m01 || m10 || m11 || salt || tag
//! ```
//!
//! `A` is the normalised Montgomery coefficient (`2 FP_ENCODED_BYTES`,
//! canonical `Fp2`), the hint one byte, and the four scalars are the
//! coefficients of `(P_sig, Q_sig)` in the deterministic basis `(P, Q)` of
//! `E_sig[2^(a+2)]` given by the hint, reduced modulo `2^(a+1)`: `P_sig =
//! [m00] P + [m10] Q`, `Q_sig = [m01] P + [m11] Q`, each `ceil((a+1)/8)`
//! bytes little-endian. The bit `2^(a+1)` of a coefficient is redundant:
//! it moves a signature point by a 2-torsion point, which changes neither
//! the kernel `[4] <(P_vk, P_sig), (Q_vk, Q_sig)>` nor the 8-torsion the
//! chain glues with, so the decoder lifts it as zero. (The bit `2^a` is
//! not free in general: a 4-torsion shift of one point breaks the isotropy
//! of the pair unless matched on the other, so it is transmitted; the
//! remaining freedom is the known malleability of salt-PRISM and is
//! settled for ECLIPSE in P15.) x-only arithmetic sees `(P_sig,
//! Q_sig)` only up to a common sign, so the matrix is normalised as
//! SQIsign's `NormalizeMatrix`: the first non-zero entry (in the order
//! above) lies below `2^a`. The decoder rejects anything else: wrong
//! length, a non-canonical field element, `A = ±2`, a matrix that is not
//! normalised, a hint other than the canonical one for `E_sig` (a stray
//! hint whose basis happens to have full order would encode the same
//! points under different bytes), or coefficients that do not give points
//! of order `2^(a+2)`. Decoding is a
//! bijection onto the encoder's image, so `encode(decode(b)) = b` for every
//! accepted `b`.
//!
//! The tag (wire format v2, P19 D1) is the high `n = a` bits of the
//! `2n`-bit hash digest, `a/8` bytes: it binds the signature to its message
//! with `n` bits of collision resistance (SQIsign spec 8.4.1's BUFF
//! device); the verifier recomputes it and compares before anything else.
//!
//! Sizes: `pk = 2 FP + 1`, `sig = 2 FP + 1 + 4 ceil((a+1)/8) + k/8 + a/8`,
//! so 83 / 129 / 169 and 239 / 341 / 437 bytes at levels I / III / V.

use super::{PublicKey, SaltPrismParams, Signature};
use crate::ec::basis::{ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint};
use crate::ec::pairing::ec_dlog_2_tate;
use crate::ec::point::{ec_biscalar_mul_verif, test_basis_order_twof};
use crate::ec::{EcBasis, EcCurve, MAX_ORDER_WORDS};
use crate::fp::{Fp2, FpBackend};
use crate::hash::{MAX_SALT_BYTES, MAX_TAG_BYTES};
use crate::precomp::PrimePrecomp;
use hybrid_array::typenum::Unsigned;

/// Encoded public key, level I (`p324_3`).
pub const PUBLICKEY_BYTES_LEVEL1: usize = 2 * 41 + 1;
/// Encoded public key, level III (`p500_27`).
pub const PUBLICKEY_BYTES_LEVEL3: usize = 2 * 64 + 1;
/// Encoded public key, level V (`p664_17`).
pub const PUBLICKEY_BYTES_LEVEL5: usize = 2 * 84 + 1;
/// Encoded signature, level I: `83 + 4 * 25 + 32 + 16` (format v3: `lambda`-bit tag).
pub const SIGNATURE_BYTES_LEVEL1: usize = PUBLICKEY_BYTES_LEVEL1 + 4 * 25 + 32 + 16;
/// Encoded signature, level III: `129 + 4 * 33 + 48 + 24`.
pub const SIGNATURE_BYTES_LEVEL3: usize = PUBLICKEY_BYTES_LEVEL3 + 4 * 33 + 48 + 24;
/// Encoded signature, level V: `169 + 4 * 41 + 64 + 32`.
pub const SIGNATURE_BYTES_LEVEL5: usize = PUBLICKEY_BYTES_LEVEL5 + 4 * 41 + 64 + 32;

/// Largest encoded signature of any level.
pub const MAX_SIGNATURE_BYTES: usize = 2 * 84 + 1 + 4 * 41 + MAX_SALT_BYTES + MAX_TAG_BYTES;

pub(crate) type Scalar = [u64; MAX_ORDER_WORDS];

/// `2 FP_ENCODED_BYTES` of the prime.
pub fn fp2_bytes<L: FpBackend>() -> usize {
    L::Fp2EncodedBytes::USIZE
}

/// Bits of one coefficient: `a + 1`.
pub const fn coefficient_bits(params: &SaltPrismParams) -> u32 {
    params.a() + 1
}

/// Bytes of one coefficient: `ceil((a + 1) / 8)`.
pub const fn coefficient_bytes(params: &SaltPrismParams) -> usize {
    (coefficient_bits(params) as usize).div_ceil(8)
}

/// Encoded public-key length for the prime.
pub fn public_key_bytes<L: FpBackend>() -> usize {
    fp2_bytes::<L>() + 1
}

/// Encoded signature length for the prime and level.
pub fn signature_bytes<L: FpBackend>(params: &SaltPrismParams) -> usize {
    fp2_bytes::<L>()
        + 1
        + 4 * coefficient_bytes(params)
        + params.h2p.salt_bytes
        + params.h2p.tag_bytes()
}

pub(crate) fn scalar_to_bytes(x: &Scalar, out: &mut [u8]) {
    for (i, b) in out.iter_mut().enumerate() {
        *b = (x[i / 8] >> (8 * (i % 8))) as u8;
    }
}

pub(crate) fn scalar_from_bytes(bytes: &[u8]) -> Scalar {
    let mut x = [0u64; MAX_ORDER_WORDS];
    for (i, b) in bytes.iter().enumerate() {
        x[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    x
}

/// `x < 2^t`.
pub(crate) fn below_2exp(x: &Scalar, t: u32) -> bool {
    let w = (t / 64) as usize;
    if x[w + 1..].iter().any(|&v| v != 0) {
        return false;
    }
    t % 64 == 0 && x[w] == 0 || t % 64 != 0 && x[w] >> (t % 64) == 0
}

/// `2^t - x mod 2^t` for `0 < x < 2^t` (and `0` for `x = 0`).
pub(crate) fn neg_mod_2exp(x: &Scalar, t: u32) -> Scalar {
    let mut out = [0u64; MAX_ORDER_WORDS];
    let mut borrow = 0u64;
    for i in 0..MAX_ORDER_WORDS {
        let (d1, b1) = 0u64.overflowing_sub(x[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    mask_2exp(&mut out, t);
    out
}

/// `a - b mod 2^t`.
pub(crate) fn sub_mod_2exp(a: &Scalar, b: &Scalar, t: u32) -> Scalar {
    let mut out = [0u64; MAX_ORDER_WORDS];
    let mut borrow = 0u64;
    for i in 0..MAX_ORDER_WORDS {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    mask_2exp(&mut out, t);
    out
}

pub(crate) fn mask_2exp(x: &mut Scalar, t: u32) {
    for (i, w) in x.iter_mut().enumerate() {
        let lo = 64 * i as u32;
        if lo >= t {
            *w = 0;
        } else if lo + 64 > t {
            *w &= (1u64 << (t - lo)) - 1;
        }
    }
}

pub(crate) fn is_zero(x: &Scalar) -> bool {
    x.iter().all(|&w| w == 0)
}

/// `a * b mod 2^t` (schoolbook on the limbs below `t`).
pub(crate) fn mul_mod_2exp(a: &Scalar, b: &Scalar, t: u32) -> Scalar {
    let n = (t as usize).div_ceil(64);
    let mut out = [0u64; MAX_ORDER_WORDS];
    for i in 0..n {
        let mut carry = 0u128;
        for j in 0..n - i {
            let cur = out[i + j] as u128 + (a[i] as u128) * (b[j] as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
        }
    }
    mask_2exp(&mut out, t);
    out
}

/// `a^-1 mod 2^t` for odd `a` (Newton iteration, `None` for even `a`).
pub fn inv_mod_2exp(a: &Scalar, t: u32) -> Option<Scalar> {
    if a[0] & 1 == 0 {
        return None;
    }
    // x = a mod 8 is its own inverse mod 8; each step doubles the precision
    let mut x = [0u64; MAX_ORDER_WORDS];
    x[0] = a[0];
    let mut two = [0u64; MAX_ORDER_WORDS];
    two[0] = 2;
    let mut bits = 3u32;
    while bits < t {
        // x <- x (2 - a x) mod 2^t
        let ax = mul_mod_2exp(a, &x, t);
        let f = sub_mod_2exp(&two, &ax, t);
        x = mul_mod_2exp(&x, &f, t);
        bits *= 2;
    }
    Some(x)
}

/// `a + b mod 2^t`.
pub(crate) fn add_mod_2exp(a: &Scalar, b: &Scalar, t: u32) -> Scalar {
    let mut out = [0u64; MAX_ORDER_WORDS];
    let mut carry = 0u64;
    for i in 0..MAX_ORDER_WORDS {
        let (s1, c1) = a[i].overflowing_add(b[i]);
        let (s2, c2) = s1.overflowing_add(carry);
        out[i] = s2;
        carry = (c1 | c2) as u64;
    }
    mask_2exp(&mut out, t);
    out
}

/// Whether `x == 2^(t-1)`, the one non-zero residue that negation modulo
/// `2^t` fixes.
fn is_half(x: &Scalar, t: u32) -> bool {
    let w = ((t - 1) / 64) as usize;
    x[w] == 1u64 << ((t - 1) % 64) && x.iter().enumerate().all(|(j, &v)| j == w || v == 0)
}

/// `NormalizeMatrix` (SQIsign specification, Algorithm 3.10): whether the
/// first entry that negation moves lies below `2^(t-1)`. Entries equal to
/// `0` or to `2^(t-1)` are fixed by negation and are skipped, as the
/// specification's loop skips them. `None` when every entry is fixed (no
/// valid matrix has that shape; the decoders reject it).
pub(crate) fn is_normalized(m: &[Scalar; 4], t: u32) -> Option<bool> {
    for x in m {
        if !is_zero(x) && !is_half(x, t) {
            return Some(below_2exp(x, t - 1));
        }
    }
    None
}

/// `public_key_to_bytes`: `A(E_vk) || hint`. Returns the length written.
pub fn public_key_to_bytes<L: FpBackend>(pk: &PublicKey<L>, out: &mut [u8]) -> usize {
    let a = pk.curve.a.mul(&pk.curve.c.inv());
    let enc = a.encode();
    let n = enc.len();
    out[..n].copy_from_slice(&enc[..]);
    out[n] = pk.hint;
    n + 1
}

/// Strict `public_key_from_bytes`: exact length, canonical `A`, `A != ±2`.
pub fn public_key_from_bytes<L: FpBackend>(bytes: &[u8]) -> Option<PublicKey<L>> {
    let n = fp2_bytes::<L>();
    if bytes.len() != n + 1 {
        return None;
    }
    let a = Fp2::<L>::decode(&bytes[..n])?;
    let curve = EcCurve::<L>::from_a(&a)?;
    Some(PublicKey {
        curve,
        hint: bytes[n],
    })
}

/// The coefficient matrix of `(P_sig, Q_sig)` in the hint basis of
/// `E_sig[2^(a+2)]`, reduced modulo `2^(a+1)` and normalised, with the
/// hint. `None` if the points are
/// not in the span (a malformed signature).
pub fn signature_matrix<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    sig: &Signature<L>,
) -> Option<([Scalar; 4], u8)> {
    let t = params.torsion();
    let mut e = sig.curve.clone();
    // the full-order canonical basis whose [2^(f-t)] multiple is the
    // hint basis at order 2^t
    let (b_can, hint) = ec_curve_to_basis_2f_to_hint(&mut e, L::TWO_ADIC_EXPONENT, t)?;
    let d = ec_dlog_2_tate(&b_can, &sig.basis, &mut e, t)?;
    // P_sig = [r1] P + [r2] Q, Q_sig = [s1] P + [s2] Q, modulo 2^(a+1)
    let a = coefficient_bits(params);
    let mut m = [d[0], d[2], d[1], d[3]];
    for x in m.iter_mut() {
        mask_2exp(x, a);
    }
    match is_normalized(&m, a) {
        Some(true) => {}
        Some(false) => {
            for x in m.iter_mut() {
                *x = neg_mod_2exp(x, a);
            }
        }
        None => return None,
    }
    Some((m, hint))
}

/// `signature_to_bytes`. Returns the length written, `None` if the
/// signature's points are not a pair of order `2^(a+2)` in the span of the
/// hint basis.
pub fn signature_to_bytes<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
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
    for x in &m {
        scalar_to_bytes(x, &mut out[n..n + cb]);
        n += cb;
    }
    let sb = params.h2p.salt_bytes;
    out[n..n + sb].copy_from_slice(&sig.salt[..sb]);
    n += sb;
    let tb = params.h2p.tag_bytes();
    out[n..n + tb].copy_from_slice(&sig.tag[..tb]);
    Some(n + tb)
}

/// Strict `signature_from_bytes`: see the module documentation for what is
/// rejected.
pub fn signature_from_bytes<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    bytes: &[u8],
) -> Option<Signature<L>> {
    if bytes.len() != signature_bytes::<L>(params) {
        return None;
    }
    let t = params.torsion();
    let a_bits = coefficient_bits(params);
    let cb = coefficient_bytes(params);
    let n = fp2_bytes::<L>();
    let a = Fp2::<L>::decode(&bytes[..n])?;
    let mut curve = EcCurve::<L>::from_a(&a)?;
    let hint = bytes[n];
    let mut pos = n + 1;
    let mut m = [[0u64; MAX_ORDER_WORDS]; 4];
    for x in m.iter_mut() {
        *x = scalar_from_bytes(&bytes[pos..pos + cb]);
        if !below_2exp(x, a_bits) {
            return None;
        }
        pos += cb;
    }
    if is_normalized(&m, a_bits) != Some(true) {
        return None;
    }
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.h2p.salt_bytes;
    salt[..sb].copy_from_slice(&bytes[pos..pos + sb]);
    pos += sb;
    let mut tag = [0u8; MAX_TAG_BYTES];
    let tb = params.h2p.tag_bytes();
    tag[..tb].copy_from_slice(&bytes[pos..pos + tb]);

    // the hint must be the canonical one: a different hint whose basis
    // happens to have full order would encode the same points differently
    let (_, canonical_hint) =
        ec_curve_to_basis_2f_to_hint(&mut curve.clone(), L::TWO_ADIC_EXPONENT, t)?;
    if hint != canonical_hint {
        return None;
    }
    // the points
    let b = ec_curve_to_basis_2f_from_hint(&mut curve, t, hint)?;
    if !test_basis_order_twof(&b, &curve, t as usize) {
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
