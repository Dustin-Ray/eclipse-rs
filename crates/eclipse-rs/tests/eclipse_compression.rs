//! P21: the compressed SUF wire format. Lever 1 (the fourth coefficient
//! recovered from the two Weil pairings): the determinant relation holds on
//! every honest signature (1000 per level in release), the recovered
//! coefficient equals the signer's, so the residual ambiguity is 0 bits; the
//! canonicality negatives (negated transmitted triple, a triple with no odd
//! pivot, wrong coefficient bits); levers 2 and 3 as parameters (shorter
//! salt, `n`-bit tag) round-trip through encode, decode and verify.

use eclipse_rs::eclipse::{keygen, sign, Level, SecretKey, SignStats};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::pairing::ec_dlog_2_tate;
use eclipse_verify::eclipse::encode::{
    coefficient_bytes, determinant_mod_2t, signature_bytes, signature_matrix, MAX_SIGNATURE_BYTES,
};
use eclipse_verify::eclipse::{signature_from_bytes, signature_to_bytes, verify, VerifyStats};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"p21")
}

fn runs() -> usize {
    std::env::var("ECLIPSE_P21_SIGS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(if cfg!(debug_assertions) { 3 } else { 1000 })
}

/// `a - b mod 2^t` on little-endian limbs (for the determinant check).
fn mul_mod(a: &[u64], b: &[u64], t: u32) -> Vec<u64> {
    let n = (t as usize).div_ceil(64);
    let mut out = vec![0u64; n + 1];
    for i in 0..n {
        let mut carry = 0u128;
        for j in 0..n - i {
            let cur = out[i + j] as u128 + (a[i] as u128) * (b[j] as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
        }
    }
    out.truncate(n);
    mask(&mut out, t);
    out
}
fn mask(x: &mut [u64], t: u32) {
    for (i, w) in x.iter_mut().enumerate() {
        let lo = 64 * i as u32;
        if lo >= t {
            *w = 0;
        } else if lo + 64 > t {
            *w &= (1u64 << (t - lo)) - 1;
        }
    }
}
fn sub_mod(a: &[u64], b: &[u64], t: u32) -> Vec<u64> {
    let mut out = vec![0u64; a.len()];
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    mask(&mut out, t);
    out
}

/// Lever 1 on honest signatures: determinant relation, zero ambiguity,
/// re-encode identity, verification through the compressed bytes.
fn lever1<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, label: &str) {
    let params = &level.params;
    let t = params.torsion();
    let n = (t as usize).div_ceil(64);
    let mut r = rng(label);
    let mut vr = rng("verifier");
    let sk: SecretKey<L, N> = keygen(level, &mut r).unwrap();
    let (mut odd_pivot, mut even_pivot) = (0usize, 0usize);
    let total = runs();
    for i in 0..total {
        let msg = format!("{label} {i}");
        let sig = sign::<L, N, ShakeRng>(
            level,
            &sk,
            msg.as_bytes(),
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .unwrap();
        // the signer's matrix and its determinant
        let (m, _) = signature_matrix(params, &sig).unwrap();
        let det_signer = sub_mod(
            &mul_mod(&m[0][..n], &m[3][..n], t),
            &mul_mod(&m[1][..n], &m[2][..n], t),
            t,
        );
        // the pairing determinant
        let mut e_sig = sig.curve.clone();
        let b_sig = ec_curve_to_basis_2f_from_hint(&mut e_sig, t, {
            let (_, h) = eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint(
                &mut sig.curve.clone(),
                <L as eclipse_verify::params::Prime>::TWO_ADIC_EXPONENT,
                t,
            )
            .expect("basis");
            h
        })
        .expect("basis");
        let det =
            determinant_mod_2t(params, &sk.pk, &mut e_sig, &b_sig).expect("primitive pairings");
        assert_eq!(
            &det[..n],
            &det_signer[..],
            "{label} {i}: det M = -log e(P_vk, Q_vk), no ambiguity"
        );
        assert_eq!(det[0] & 1, 1, "det odd");
        if m[0][0] & 1 == 1 {
            odd_pivot += 1;
        } else {
            even_pivot += 1;
            assert_eq!(m[2][0] & 1, 1, "m00 even forces m10 odd");
        }
        // bytes: three coefficients, decode recovers the fourth, re-encode identity, verifies
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let nb = signature_to_bytes(params, &sig, &mut buf).unwrap();
        assert_eq!(nb, signature_bytes::<L>(params));
        let dec = signature_from_bytes::<L>(params, &sk.pk, &buf[..nb]).expect("decode");
        let (m2, _) = signature_matrix(params, &dec).unwrap();
        assert_eq!(m2, m, "{label} {i}: recovered matrix equals the signer's");
        let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
        let nb2 = signature_to_bytes(params, &dec, &mut buf2).unwrap();
        assert_eq!(&buf2[..nb2], &buf[..nb], "re-encode identity");
        assert!(verify(
            params,
            &sk.pk,
            &dec,
            msg.as_bytes(),
            &mut vr,
            &mut VerifyStats::default()
        ));
        let _ = ec_dlog_2_tate::<L>; // (the matrix comes from it)
    }
    eprintln!("{label}: {total} signatures, determinant recovered exactly on all (0 ambiguity bits); pivot m00 odd {odd_pivot}, even {even_pivot}");
}

/// The canonicality negatives of the compressed format.
fn negatives<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, label: &str) {
    let params = &level.params;
    let t = params.torsion();
    let cb = coefficient_bytes(params);
    let fp2 = eclipse_verify::salt_prism::encode::fp2_bytes::<L>();
    let mut r = rng(&format!("{label}-neg"));
    let mut vr = rng("verifier");
    let sk: SecretKey<L, N> = keygen(level, &mut r).unwrap();
    let msg = b"compression negatives";
    let sig = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let nb = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..nb].to_vec();
    let (m, _) = signature_matrix(params, &sig).unwrap();
    let coeff = |k: usize| fp2 + 1 + k * cb;
    // 1. the negated triple: the recovered fourth is negated too (det(-M) =
    //    det M), the matrix is -M, non-normalised: rejected
    {
        let mut neg = bytes.clone();
        for k in 0..3 {
            let mut x = [0u64; 11];
            for (i, b) in neg[coeff(k)..coeff(k + 1)].iter().enumerate() {
                x[i / 8] |= (*b as u64) << (8 * (i % 8));
            }
            // 2^t - x
            let mut out = [0u64; 11];
            let mut borrow = 0u64;
            for i in 0..11 {
                let (d1, b1) = 0u64.overflowing_sub(x[i]);
                let (d2, b2) = d1.overflowing_sub(borrow);
                out[i] = d2;
                borrow = (b1 | b2) as u64;
            }
            mask(&mut out, t);
            for (i, b) in neg[coeff(k)..coeff(k + 1)].iter_mut().enumerate() {
                *b = (out[i / 8] >> (8 * (i % 8))) as u8;
            }
        }
        assert!(
            signature_from_bytes::<L>(params, &sk.pk, &neg).is_none(),
            "{label}: negated triple rejected (normalisation)"
        );
    }
    // 2. a triple with no odd pivot: m00 even and m10 even can belong to no
    //    invertible matrix; the decoder rejects before any curve work
    {
        let mut bad = bytes.clone();
        bad[coeff(0)] &= !1; // m00 even: the next two are read as (m10, m11)
        bad[coeff(1)] &= !1; // m10 even: no pivot
        assert!(
            signature_from_bytes::<L>(params, &sk.pk, &bad).is_none(),
            "{label}: no invertible pivot rejected"
        );
    }
    // 3. wrong coefficient bits: every single-bit flip in the transmitted
    //    coefficients decodes to a different matrix (or is rejected) and never
    //    verifies; the recovered entry moves with the flipped one
    {
        let mut decoded = 0;
        for bit in (0..3 * cb * 8).step_by(if cfg!(debug_assertions) { 97 } else { 7 }) {
            let mut mut_ = bytes.clone();
            mut_[coeff(0) + bit / 8] ^= 1 << (bit % 8);
            if let Some(d) = signature_from_bytes::<L>(params, &sk.pk, &mut_) {
                decoded += 1;
                let (m3, _) = signature_matrix(params, &d).unwrap();
                assert_ne!(m3, m, "a flipped coefficient decodes to another matrix");
                assert!(
                    !verify(
                        params,
                        &sk.pk,
                        &d,
                        msg,
                        &mut vr,
                        &mut VerifyStats::default()
                    ),
                    "{label}: flipped coefficient bit {bit} verified"
                );
                let mut b3 = [0u8; MAX_SIGNATURE_BYTES];
                let n3 = signature_to_bytes(params, &d, &mut b3).unwrap();
                assert_eq!(
                    &b3[..n3],
                    &mut_[..],
                    "re-encode identity on a decoded mutant"
                );
            }
        }
        eprintln!("{label}: coefficient bit flips: {decoded} decoded, none verified");
    }
    // 4. the decoder is bound to the public key: another key's basis gives
    //    another determinant, so the signature does not decode to the same
    //    matrix under another key (and never verifies there)
    {
        let sk2: SecretKey<L, N> = keygen(level, &mut r).unwrap();
        if let Some(d) = signature_from_bytes::<L>(params, &sk2.pk, &bytes) {
            assert!(!verify(
                params,
                &sk2.pk,
                &d,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
        }
    }
}

/// Levers 2 and 3 as parameters: shorter salt (the Theorem 2 bound) and the
/// `n`-bit tag both round-trip; sizes follow the parameters.
fn params_variants<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    label: &str,
    short_salt: usize,
    n_tag: usize,
) {
    let mut r = rng(&format!("{label}-params"));
    let mut vr = rng("verifier");
    let base = signature_bytes::<L>(&level.params);
    for (lv, expect) in [
        (
            Level {
                params: level.params.with_salt_bytes(short_salt),
                ..level.clone()
            },
            base - (level.params.hsq.salt_bytes - short_salt),
        ),
        (
            Level {
                params: level.params.with_tag_bytes(n_tag),
                ..level.clone()
            },
            base + (n_tag - level.params.hsq.tag_bytes()),
        ),
        (
            Level {
                params: level
                    .params
                    .with_salt_bytes(short_salt)
                    .with_tag_bytes(n_tag),
                ..level.clone()
            },
            base - (level.params.hsq.salt_bytes - short_salt)
                + (n_tag - level.params.hsq.tag_bytes()),
        ),
    ] {
        let params = &lv.params;
        assert_eq!(signature_bytes::<L>(params), expect);
        let sk: SecretKey<L, N> = keygen(&lv, &mut r).unwrap();
        let msg = b"parameter variant";
        let sig = sign::<L, N, ShakeRng>(
            &lv,
            &sk,
            msg,
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .unwrap();
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let nb = signature_to_bytes(params, &sig, &mut buf).unwrap();
        assert_eq!(nb, expect);
        let dec = signature_from_bytes::<L>(params, &sk.pk, &buf[..nb]).unwrap();
        assert!(verify(
            params,
            &sk.pk,
            &dec,
            msg,
            &mut vr,
            &mut VerifyStats::default()
        ));
        assert!(!verify(
            params,
            &sk.pk,
            &dec,
            b"other",
            &mut vr,
            &mut VerifyStats::default()
        ));
        // a signature under these parameters is not one under the defaults (size)
        assert!(
            signature_from_bytes::<L>(&level.params, &sk.pk, &buf[..nb]).is_none()
                || expect == base
        );
        eprintln!(
            "{label}: salt {} B, tag {} B: {} B signature round-trips",
            params.hsq.salt_bytes,
            params.hsq.tag_bytes(),
            nb
        );
    }
}

macro_rules! tests {
    ($modname:ident, $level:ident, $prime:ident, $short:expr, $ntag:expr) => {
        mod $modname {
            type P = eclipse_verify::params::$prime;
            const N: usize = eclipse_rs::precomp::$modname::IBZ_NLIMBS;
            #[test]
            fn lever1_determinant_recovery() {
                super::lever1::<P, N>(&eclipse_rs::eclipse::$level(), stringify!($modname));
            }
            #[test]
            fn negatives() {
                super::negatives::<P, N>(&eclipse_rs::eclipse::$level(), stringify!($modname));
            }
            #[test]
            fn salt_and_tag_parameters() {
                super::params_variants::<P, N>(
                    &eclipse_rs::eclipse::$level(),
                    stringify!($modname),
                    $short,
                    $ntag,
                );
            }
        }
    };
}
tests!(p324_3, level1, P324_3, 25, 24);
tests!(p500_27, level3, P500_27, 33, 32);
tests!(p664_17, level5, P664_17, 41, 40);
