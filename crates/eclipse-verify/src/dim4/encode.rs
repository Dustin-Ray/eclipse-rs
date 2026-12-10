//! The wire format of the dimension-4 variant, canonical and strictly
//! decoded. It is ECLIPSE's ([`crate::eclipse::encode`]) at half the
//! torsion:
//!
//! ```text
//! sig = A(E_sig) || hint_sig || m00 || (m01 || m10  or  m10 || m11) || salt || tag
//! ```
//!
//! `M` is the matrix of `(phi(P_vk), phi(Q_vk))` in the hint basis `(P, Q)`
//! of `E_sig[2^r]`, `r = e/2 + 2`, for the basis `(P_vk, Q_vk)` of
//! `E_vk[2^r]` the key defines ([`super::Dim4Key`]): `phi(P_vk) = [m00] P +
//! [m10] Q`, `phi(Q_vk) = [m01] P + [m11] Q`. Each coefficient is `ceil(r /
//! 8)` bytes, little-endian, below `2^r`. Three are sent; the fourth
//! follows from the degree: `e(phi(P_vk), phi(Q_vk)) = e(P_vk, Q_vk)^q`, so
//! `det M = q / log_{e(P_vk, Q_vk)} e(P, Q) mod 2^r`, with `q` recomputed
//! from the hash before the decoder runs. The first coefficient's parity
//! says which two follow, as in ECLIPSE.
//!
//! The decoder's rules are ECLIPSE's six: the canonical Montgomery
//! coefficient of the curve, no curve with `j` in `{0, 1728}`, canonical
//! field elements, the canonical hint, coefficients below `2^r` with the
//! matrix normalised (`M` and `-M` are the same points on the Kummer line),
//! points of order `2^r`, fixed length.
//!
//! Sizes: `2 FP + 1 + 3 ceil(r / 8) + k/8 + lambda/8`, so 170 / 252 / 328
//! bytes at levels I / III / V, against ECLIPSE's 206 / 300 / 388.

use super::Dim4Params;
use crate::ec::basis::ec_curve_to_basis_2f_from_hint;
use crate::ec::pairing::{fp2_dlog_2e_fixed, weil, DlogTable};
use crate::ec::point::{ec_biscalar_mul_verif, test_basis_order_twof};
use crate::ec::{EcBasis, EcCurve, MAX_ORDER_WORDS};
use crate::eclipse::encode::{
    check_curve, omitted_index, recover_coefficient, signature_matrix_at,
};
use crate::fp::{Fp2, FpBackend};
use crate::hash::{Degree, MAX_SALT_BYTES, MAX_TAG_BYTES};
use crate::precomp::PrimePrecomp;
use crate::salt_prism::encode::{
    below_2exp, fp2_bytes, inv_mod_2exp, is_normalized, mask_2exp, mul_mod_2exp, scalar_from_bytes,
    scalar_to_bytes, sub_mod_2exp, Scalar,
};
use crate::salt_prism::Signature;

/// Encoded signature, level I: `83 + 3 * 13 + 32 + 16`.
pub const SIGNATURE_BYTES_LEVEL1: usize = 83 + 3 * 13 + 32 + 16;
/// Encoded signature, level III: `129 + 3 * 17 + 48 + 24`.
pub const SIGNATURE_BYTES_LEVEL3: usize = 129 + 3 * 17 + 48 + 24;
/// Encoded signature, level V: `169 + 3 * 21 + 64 + 32`.
pub const SIGNATURE_BYTES_LEVEL5: usize = 169 + 3 * 21 + 64 + 32;
/// The largest encoded signature.
pub const MAX_SIGNATURE_BYTES: usize = SIGNATURE_BYTES_LEVEL5;

/// Bytes of one coefficient: `ceil(r / 8)`.
pub const fn coefficient_bytes(params: &Dim4Params) -> usize {
    (params.torsion() as usize).div_ceil(8)
}

/// Encoded signature length for the prime and level.
pub fn signature_bytes<L: FpBackend>(params: &Dim4Params) -> usize {
    fp2_bytes::<L>()
        + 1
        + 3 * coefficient_bytes(params)
        + params.hash.salt_bytes
        + params.hash.tag_bytes
}

/// The fields of an encoded signature, by offset: `(name, bytes)` in wire
/// order.
pub fn signature_layout<L: FpBackend>(params: &Dim4Params) -> [(&'static str, usize); 5] {
    [
        ("A(E_sig)", fp2_bytes::<L>()),
        ("hint", 1),
        ("three coefficients", 3 * coefficient_bytes(params)),
        ("salt", params.hash.salt_bytes),
        ("tag", params.hash.tag_bytes),
    ]
}

/// The salt and the tag of an encoded signature of the right length, read
/// before anything is decoded (the hash needs the salt, and the decoder
/// needs the hash's `q`).
pub fn salt_and_tag<'a, L: FpBackend>(
    params: &Dim4Params,
    bytes: &'a [u8],
) -> Option<(&'a [u8], &'a [u8])> {
    if bytes.len() != signature_bytes::<L>(params) {
        return None;
    }
    let at = fp2_bytes::<L>() + 1 + 3 * coefficient_bytes(params);
    let (salt, tag) = bytes[at..].split_at(params.hash.salt_bytes);
    Some((salt, tag))
}

/// `q mod 2^r` as a scalar.
fn degree_mod_2r(q: &Degree, r: u32) -> Scalar {
    let mut s = [0u64; MAX_ORDER_WORDS];
    let n = s.len().min(q.len());
    s[..n].copy_from_slice(&q[..n]);
    mask_2exp(&mut s, r);
    s
}

/// `det M mod 2^r`: with `z_sig = e(P, Q) = z_vk^y` by the fixed-base
/// logarithm, `z_sig^det = z_vk^q` gives `det = q / y`. `None` if `y` is
/// even (`z_sig` not primitive) or not in the subgroup.
pub fn determinant_with_table<L: FpBackend + PrimePrecomp>(
    params: &Dim4Params,
    table: &DlogTable<L>,
    q: &Degree,
    e_sig: &mut EcCurve<L>,
    b_sig: &EcBasis<L>,
) -> Option<Scalar> {
    let r = params.torsion();
    if table.bits() != r {
        return None;
    }
    let z_sig = weil(r, &b_sig.p, &b_sig.q, &b_sig.pmq, e_sig);
    let mut y = [0u64; MAX_ORDER_WORDS];
    fp2_dlog_2e_fixed(&mut y[..L::ORDER_WORDS], &z_sig, table)?;
    mask_2exp(&mut y, r);
    let y_inv = inv_mod_2exp(&y, r)?;
    let det = mul_mod_2exp(&degree_mod_2r(q, r), &y_inv, r);
    (det[0] & 1 == 1).then_some(det)
}

/// `signature_to_bytes`. Returns the length written, `None` if the
/// signature's points are not a pair of order `2^r` in the span of the
/// hint basis. As ECLIPSE's encoder it does not check canonicality of `A`;
/// the decoder does.
pub fn signature_to_bytes<L: FpBackend + PrimePrecomp>(
    params: &Dim4Params,
    sig: &Signature<L>,
    out: &mut [u8],
) -> Option<usize> {
    let (m, hint) = signature_matrix_at(params.torsion(), sig)?;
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
    let sb = params.hash.salt_bytes;
    out[n..n + sb].copy_from_slice(&sig.salt[..sb]);
    n += sb;
    let tb = params.hash.tag_bytes;
    out[n..n + tb].copy_from_slice(&sig.tag[..tb]);
    Some(n + tb)
}

/// Strict `signature_from_bytes`: the rules of the module. `table` is the
/// key's ([`super::Dim4Key`]: the logarithm table of `e(P_vk, Q_vk)` at
/// `2^r`), `q` the degree the hash of the signature's salt gives. The
/// points of the result are `(phi(P_vk), phi(Q_vk))` and their difference,
/// of order `2^r`.
pub fn signature_from_bytes<L: FpBackend + PrimePrecomp>(
    params: &Dim4Params,
    table: &DlogTable<L>,
    q: &Degree,
    bytes: &[u8],
) -> Option<Signature<L>> {
    if bytes.len() != signature_bytes::<L>(params) {
        return None;
    }
    let r = params.torsion();
    let cb = coefficient_bytes(params);
    let n = fp2_bytes::<L>();
    let a = Fp2::<L>::decode(&bytes[..n])?;
    let mut curve = EcCurve::<L>::from_a(&a)?;
    let hint = bytes[n];
    let mut pos = n + 1;
    let mut m = [[0u64; MAX_ORDER_WORDS]; 4];
    m[0] = scalar_from_bytes(&bytes[pos..pos + cb]);
    pos += cb;
    let omitted = omitted_index(&m);
    let slots: [usize; 2] = if omitted == 3 { [1, 2] } else { [2, 3] };
    for &i in &slots {
        m[i] = scalar_from_bytes(&bytes[pos..pos + cb]);
        pos += cb;
    }
    for &i in &[0, slots[0], slots[1]] {
        if !below_2exp(&m[i], r) {
            return None;
        }
    }
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.hash.salt_bytes;
    salt[..sb].copy_from_slice(&bytes[pos..pos + sb]);
    pos += sb;
    let mut tag = [0u8; MAX_TAG_BYTES];
    let tb = params.hash.tag_bytes;
    tag[..tb].copy_from_slice(&bytes[pos..pos + tb]);

    let b = check_curve(&mut curve, hint, r)?;
    let det = determinant_with_table(params, table, q, &mut curve, &b)?;
    recover_coefficient(&mut m, omitted, &det, r)?;
    if is_normalized(&m, r) != Some(true) {
        return None;
    }
    let w = L::ORDER_WORDS;
    let rb = r as usize;
    let p = ec_biscalar_mul_verif(&m[0][..w], &m[2][..w], rb, &b, &mut curve)?;
    let qq = ec_biscalar_mul_verif(&m[1][..w], &m[3][..w], rb, &b, &mut curve)?;
    let d0 = sub_mod_2exp(&m[0], &m[1], r);
    let d1 = sub_mod_2exp(&m[2], &m[3], r);
    let pmq = ec_biscalar_mul_verif(&d0[..w], &d1[..w], rb, &b, &mut curve)?;
    let basis = EcBasis::new(p, qq, pmq);
    if !test_basis_order_twof(&basis, &curve, rb) {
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

/// The hint basis of `E[2^r]` for a hint, as the decoder rebuilds it
/// (without its checks): for tests that need the basis the coefficients
/// refer to.
pub fn hint_basis<L: FpBackend + PrimePrecomp>(
    params: &Dim4Params,
    curve: &mut EcCurve<L>,
    hint: u8,
) -> Option<EcBasis<L>> {
    ec_curve_to_basis_2f_from_hint(curve, params.torsion(), hint)
}
