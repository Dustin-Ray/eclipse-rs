//! The salt-PRISM wire format (P10): sizes, byte round trips through the
//! strict decoder, canonical re-encoding, and rejection of malformed
//! encodings.

use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::{keygen, sign, Level, SaltMode, SecretKey, SignStats};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::salt_prism::encode::{
    coefficient_bytes, public_key_bytes, signature_bytes, MAX_SIGNATURE_BYTES,
};
use eclipse_verify::salt_prism::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes, verify,
    MAX_PUBLICKEY_BYTES,
};

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"enc")
}

fn run<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    expected: (usize, usize, usize),
    label: &str,
) {
    let params = &level.params;
    let mut r = rng(label);
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let mut vr = rng("verifier");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkn = public_key_to_bytes(&sk.pk, &mut pkbuf);
    let pk_bytes = &pkbuf[..pkn];
    assert_eq!(pkn, public_key_bytes::<L>());
    // secret key
    let mut skbuf = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
    let sk_bytes = sk
        .to_bytes_with(params, level.fp_bytes, &mut skbuf)
        .to_vec();
    let sk2 = SecretKey::<L, N>::from_bytes_with(level, &sk_bytes).expect("sk decode");
    let mut skbuf2 = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
    assert_eq!(
        sk2.to_bytes_with(params, level.fp_bytes, &mut skbuf2),
        &sk_bytes[..]
    );
    assert!(SecretKey::<L, N>::from_bytes_with(level, &sk_bytes[..sk_bytes.len() - 1]).is_none());
    eprintln!(
        "{label}: pk {} bytes, sk {} bytes, sig {} bytes",
        pkn,
        sk_bytes.len(),
        signature_bytes::<L>(params)
    );
    assert_eq!(
        (pkn, sk_bytes.len(), signature_bytes::<L>(params)),
        expected,
        "{label}: sizes"
    );

    let pk = public_key_from_bytes::<L>(pk_bytes).expect("pk decode");
    let mut pkbuf3 = [0u8; MAX_PUBLICKEY_BYTES];
    let n3 = public_key_to_bytes(&pk, &mut pkbuf3);
    assert_eq!(&pkbuf3[..n3], pk_bytes, "pk re-encodes");
    assert!(public_key_from_bytes::<L>(&pk_bytes[..pkn - 1]).is_none());
    // a non-canonical field element: p itself in the real part
    let mut bad = pk_bytes.to_vec();
    let fp = level.fp_bytes;
    bad[..fp].copy_from_slice(<L as eclipse_verify::params::Prime>::prime_le_bytes());
    assert!(
        public_key_from_bytes::<L>(&bad).is_none(),
        "A with a limb equal to p"
    );

    for i in 0..4u32 {
        let msg = format!("{label} encoding message {i}");
        let sig = sign::<L, N, ShakeRng>(
            level,
            &sk2,
            msg.as_bytes(),
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .expect("sign");
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let n = signature_to_bytes(params, &sig, &mut buf).expect("encode");
        assert_eq!(n, signature_bytes::<L>(params));
        let bytes = buf[..n].to_vec();
        let dec = signature_from_bytes::<L>(params, &bytes).expect("decode");
        assert!(
            verify(params, &pk, &dec, msg.as_bytes(), &mut vr),
            "{label}: decoded verifies"
        );
        // canonical: re-encoding gives the same bytes
        let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
        let n2 = signature_to_bytes(params, &dec, &mut buf2).expect("re-encode");
        assert_eq!(&buf2[..n2], &bytes[..], "{label}: re-encode");
        // the decoded points are the signer's up to a common sign and a
        // 2-torsion shift (the dropped top bit), so their doubles agree
        let same = |a: &eclipse_verify::ec::EcPoint<L>, b: &eclipse_verify::ec::EcPoint<L>| {
            bool::from(a.x.mul(&b.z).ct_equal(&b.x.mul(&a.z)))
        };
        let mut e = sig.curve.clone();
        let dbl = |p: &eclipse_verify::ec::EcPoint<L>, e: &mut eclipse_verify::ec::EcCurve<L>| {
            eclipse_verify::ec::point::ec_dbl_iter(p, 1, e)
        };
        assert!(same(&dbl(&dec.basis.p, &mut e), &dbl(&sig.basis.p, &mut e)));
        assert!(same(&dbl(&dec.basis.q, &mut e), &dbl(&sig.basis.q, &mut e)));
        assert!(same(
            &dbl(&dec.basis.pmq, &mut e),
            &dbl(&sig.basis.pmq, &mut e)
        ));

        // malformed encodings: the decoder rejects them, or the result
        // re-encodes to exactly the same bytes (decoding is injective);
        // outside the coefficients' bit 2^a, which carries the known
        // 4-torsion malleability of salt-PRISM, a mutation must also fail
        // to verify
        assert!(signature_from_bytes::<L>(params, &bytes[..n - 1]).is_none());
        let cb = coefficient_bytes(params);
        let a2 = 2 * fp;
        let positions = [
            (0usize, true),           // A, low byte
            (a2 - 1, true),           // A, top byte
            (a2, true),               // hint
            (a2 + 1, true),           // m00 low byte
            (a2 + 1 + cb - 1, false), // m00 top byte (bit 2^a: malleable)
            (a2 + 1 + 2 * cb, true),  // m10 low byte
            (a2 + 1 + 4 * cb, true),  // salt
            (n - 1, true),            // last salt byte
        ];
        for &(pos, must_fail) in &positions {
            let mut m = bytes.clone();
            m[pos] ^= 1;
            match signature_from_bytes::<L>(params, &m) {
                None => {}
                Some(d) => {
                    let ok = verify(params, &pk, &d, msg.as_bytes(), &mut vr);
                    assert!(!(ok && must_fail), "{label}: mutated byte {pos} verifies");
                    let mut buf3 = [0u8; MAX_SIGNATURE_BYTES];
                    let n3 = signature_to_bytes(params, &d, &mut buf3).expect("re-encode");
                    assert_eq!(
                        &buf3[..n3],
                        &m[..],
                        "{label}: mutated byte {pos} re-encodes differently"
                    );
                }
            }
        }
        // a set top bit (2^(a+1)) in a coefficient is rejected
        let mut hi = bytes.clone();
        let top_byte = a2 + 1 + cb - 1;
        hi[top_byte] |= 1u8 << ((params.a() + 1) % 8);
        assert!(
            signature_from_bytes::<L>(params, &hi).is_none(),
            "{label}: top bit accepted"
        );
        // the non-normalised twin (all four coefficients negated) is rejected
        let mut twin = bytes.clone();
        let t = params.a() + 1;
        for k in 0..4 {
            let start = a2 + 1 + k * cb;
            let mut x = [0u64; 11];
            for (j, b) in twin[start..start + cb].iter().enumerate() {
                x[j / 8] |= (*b as u64) << (8 * (j % 8));
            }
            // 2^t - x
            let mut borrow = 0u64;
            for w in x.iter_mut() {
                let (d1, b1) = 0u64.overflowing_sub(*w);
                let (d2, b2) = d1.overflowing_sub(borrow);
                *w = d2;
                borrow = (b1 | b2) as u64;
            }
            for (j, w) in x.iter_mut().enumerate() {
                let lo = 64 * j as u32;
                if lo >= t {
                    *w = 0;
                } else if lo + 64 > t {
                    *w &= (1u64 << (t - lo)) - 1;
                }
            }
            for (j, b) in twin[start..start + cb].iter_mut().enumerate() {
                *b = (x[j / 8] >> (8 * (j % 8))) as u8;
            }
        }
        assert!(
            signature_from_bytes::<L>(params, &twin).is_none(),
            "{label}: negated matrix accepted"
        );
    }
}

macro_rules! enc_tests {
    ($modname:ident, $level:ident, $prime:ident, $sizes:expr) => {
        mod $modname {
            type P = eclipse_verify::params::$prime;
            const N: usize = eclipse_rs::precomp::$modname::IBZ_NLIMBS;
            #[test]
            fn encoding() {
                super::run::<P, N>(
                    &eclipse_rs::salt_prism::$level(),
                    $sizes,
                    stringify!($modname),
                );
            }
        }
    };
}

enc_tests!(p324_3, level1, P324_3, (83, 306, 231));
enc_tests!(p500_27, level3, P500_27, (129, 453, 333));
enc_tests!(p664_17, level5, P664_17, (169, 585, 429));
