//! Byte encodings of keys and signatures (`encode_public.c`,
//! `encode_secret.c`): little-endian digits, `Fp2` as `re || im`.

use crate::params::Params;
use crate::protocol::{PublicKey, Scalar, SecretKey, Signature};
use eclipse_rs::mp::Ibz;
use eclipse_rs::quat::{Mat2x2, QuatIdeal};
use eclipse_verify::ec::{EcCurve, MAX_ORDER_WORDS};
use eclipse_verify::fp::{Fp2, FpBackend};

fn digits_to_bytes(x: &Scalar, out: &mut [u8]) {
    for (i, b) in out.iter_mut().enumerate() {
        *b = (x[i / 8] >> (8 * (i % 8))) as u8;
    }
}

fn digits_from_bytes(bytes: &[u8]) -> Scalar {
    let mut x = [0u64; MAX_ORDER_WORDS];
    for (i, b) in bytes.iter().enumerate() {
        x[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    x
}

/// `sig_ibz_from_bytes`: `ceil(nbytes / 8)` digits copied with
/// `ibz_copy_digits`, so the bound is `64 * ndigits + 1`.
fn ibz_from_bytes<const N: usize>(bytes: &[u8]) -> Ibz<N> {
    let d = digits_from_bytes(bytes);
    Ibz::from_digits(&d[..bytes.len().div_ceil(8)])
}

fn ibz_to_bytes<const N: usize>(x: &Ibz<N>, out: &mut [u8]) {
    assert!(x.is_positive() && x.bitsize() <= 8 * out.len() as i32);
    x.to_le_bytes(out);
}

/// `public_key_to_bytes`: `A / C` then the hint.
pub fn public_key_to_bytes<L: FpBackend>(pk: &PublicKey<L>) -> Vec<u8> {
    let a = pk.curve.a.mul(&pk.curve.c.inv());
    let mut out = a.encode()[..].to_vec();
    out.push(pk.hint_pk);
    out
}

/// `public_key_from_bytes`. `None` if the length or a field element is
/// not canonical.
pub fn public_key_from_bytes<L: FpBackend, const N: usize>(
    params: &Params<N>,
    bytes: &[u8],
) -> Option<PublicKey<L>> {
    if bytes.len() != params.publickey_bytes {
        return None;
    }
    let n = 2 * params.fp_encoded_bytes;
    let a = Fp2::<L>::decode(&bytes[..n])?;
    Some(PublicKey {
        curve: EcCurve {
            a,
            ..EcCurve::default()
        },
        hint_pk: bytes[n],
    })
}

/// `secret_key_to_bytes`: the public key, the inert form of the secret
/// ideal, the basis-change matrix.
pub fn secret_key_to_bytes<L: FpBackend, const N: usize>(
    params: &Params<N>,
    sk: &SecretKey<L, N>,
    pk: &PublicKey<L>,
) -> Vec<u8> {
    let mut out = public_key_to_bytes(pk);
    let fp = params.fp_encoded_bytes;
    let cb = params.challenge_bytes;
    let mut push = |x: &Ibz<N>, n: usize| {
        let start = out.len();
        out.resize(start + n, 0);
        ibz_to_bytes(x, &mut out[start..]);
    };
    push(&sk.secret_ideal.norm, fp);
    push(&sk.secret_ideal.x, fp);
    push(&sk.secret_ideal.y, fp);
    for entry in sk.mat_bacan_to_ba0_two.0.iter().flatten() {
        push(entry, cb);
    }
    assert_eq!(out.len(), params.secretkey_bytes);
    out
}

/// `secret_key_from_bytes`, also returning the embedded public key.
pub fn secret_key_from_bytes<L: FpBackend, const N: usize>(
    params: &Params<N>,
    bytes: &[u8],
) -> Option<(SecretKey<L, N>, PublicKey<L>)> {
    if bytes.len() != params.secretkey_bytes {
        return None;
    }
    let pk = public_key_from_bytes::<L, N>(params, &bytes[..params.publickey_bytes])?;
    let fp = params.fp_encoded_bytes;
    let cb = params.challenge_bytes;
    let mut pos = params.publickey_bytes;
    let mut next = |n: usize| {
        let x = ibz_from_bytes::<N>(&bytes[pos..pos + n]);
        pos += n;
        x
    };
    let norm = next(fp);
    let x = next(fp);
    let y = next(fp);
    let mut mat = Mat2x2::<N>::zero();
    for entry in mat.0.iter_mut().flatten() {
        *entry = next(cb);
    }
    Some((
        SecretKey {
            curve: pk.curve.clone(),
            secret_ideal: QuatIdeal { x, y, norm },
            mat_bacan_to_ba0_two: mat,
        },
        pk,
    ))
}

/// `signature_to_bytes`: `A_aux`, the four matrix entries, the challenge,
/// the two hints.
pub fn signature_to_bytes<L: FpBackend, const N: usize>(
    params: &Params<N>,
    sig: &Signature<L>,
) -> Vec<u8> {
    let mut out = sig.e_aux_a.encode()[..].to_vec();
    let rb = params.response_bytes;
    let mut push = |x: &Scalar, n: usize| {
        let start = out.len();
        out.resize(start + n, 0);
        digits_to_bytes(x, &mut out[start..]);
    };
    for entry in sig.mat_bchall_can_to_bchall.iter().flatten() {
        push(entry, rb);
    }
    push(&sig.chall_coeff, params.challenge_bytes);
    out.push(sig.hint_aux);
    out.push(sig.hint_chall);
    assert_eq!(out.len(), params.signature_bytes);
    out
}

/// `signature_from_bytes`. `None` if the length or `A_aux` is not canonical.
pub fn signature_from_bytes<L: FpBackend, const N: usize>(
    params: &Params<N>,
    bytes: &[u8],
) -> Option<Signature<L>> {
    if bytes.len() != params.signature_bytes {
        return None;
    }
    let mut pos = 2 * params.fp_encoded_bytes;
    let e_aux_a = Fp2::<L>::decode(&bytes[..pos])?;
    let rb = params.response_bytes;
    let mut next = |n: usize| {
        let x = digits_from_bytes(&bytes[pos..pos + n]);
        pos += n;
        x
    };
    let mut mat = [[[0u64; MAX_ORDER_WORDS]; 2]; 2];
    for row in mat.iter_mut() {
        for x in row.iter_mut() {
            *x = next(rb);
        }
    }
    let chall_coeff = next(params.challenge_bytes);
    let hint_aux = bytes[pos];
    let hint_chall = bytes[pos + 1];
    Some(Signature {
        e_aux_a,
        mat_bchall_can_to_bchall: mat,
        chall_coeff,
        hint_aux,
        hint_chall,
    })
}
