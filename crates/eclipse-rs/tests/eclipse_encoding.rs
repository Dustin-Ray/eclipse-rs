//! The SUF wire format (P15): sizes, byte round trips through the strict
//! decoder, the re-encode identity on everything that verifies, and one
//! rejected byte string per canonicality rule (curve model, field
//! element, hint, coefficients and sign, salt length, framing), each
//! describing the same isogeny where the rule allows it.

use eclipse_rs::eclipse::{
    keygen, public_key_from_bytes, public_key_to_bytes, secret_key_from_bytes, sign,
    signature_from_bytes, signature_to_bytes, Level, SecretKey, SignStats, Signature, VerifyStats,
    MAX_PUBLICKEY_BYTES, MAX_SECRETKEY_BYTES,
};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::pairing::ec_dlog_2_tate;
use eclipse_verify::ec::point::test_basis_order_twof;
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::eclipse::encode::{
    coefficient_bits, coefficient_bytes, public_key_bytes, signature_bytes, MAX_SIGNATURE_BYTES,
};
use eclipse_verify::eclipse::verify;
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::precomp::PrimePrecomp;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"senc")
}

/// Another Montgomery model of the signature's curve (not the canonical
/// one), with the points moved along: `x -> (x - g) / l`, `l^2 = g (g - g')`
/// for a 2-torsion point `(g, 0)`, or `x -> -x`.
fn other_model<L: FpBackend>(sig: &Signature<L>) -> Signature<L> {
    let a = sig.curve.a.clone();
    let disc = a.sqr().sub(&Fp2::from_small(4));
    let sq = disc.sqrt();
    assert!(bool::from(sq.sqr().ct_equal(&disc)));
    let alpha = a.neg().add(&sq).half();
    let beta = a.neg().sub(&sq).half();
    let mut candidates: Vec<(Fp2<L>, Fp2<L>, Fp2<L>)> =
        vec![(Fp2::zero(), Fp2::one().neg(), a.neg())];
    for (g, g2) in [(alpha.clone(), beta.clone()), (beta, alpha)] {
        let l2 = g.mul(&g.sub(&g2));
        let l = l2.sqrt();
        assert!(bool::from(l.sqr().ct_equal(&l2)));
        let a_new = g.add(&g).sub(&g2).mul(&l.inv());
        candidates.push((g.clone(), l.clone(), a_new.clone()));
        candidates.push((g, l.neg(), a_new.neg()));
    }
    let (g, l, a_new) = candidates
        .into_iter()
        .find(|(_, _, a_new)| !bool::from(a_new.ct_equal(&a)))
        .expect("another model");
    let map = |p: &EcPoint<L>| EcPoint::new(p.x.sub(&g.mul(&p.z)), l.mul(&p.z));
    let mut out = sig.clone();
    out.curve = EcCurve::<L>::from_a(&a_new).expect("curve");
    out.basis = EcBasis::new(map(&sig.basis.p), map(&sig.basis.q), map(&sig.basis.pmq));
    out
}

fn same<L: FpBackend>(a: &EcPoint<L>, b: &EcPoint<L>) -> bool {
    bool::from(a.ct_equal(b))
}

fn run<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    expected: (usize, usize, usize),
    label: &str,
) {
    let params = &level.params;
    let t = params.torsion();
    let mut r = rng(label);
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let mut vr = rng("verifier");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkn = public_key_to_bytes(&sk.pk, &mut pkbuf);
    let pk_bytes = &pkbuf[..pkn];
    assert_eq!(pkn, public_key_bytes::<L>());
    // secret key round trip at the ECLIPSE torsion
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let sk_bytes = sk.to_bytes_torsion(t, level.fp_bytes, &mut skbuf).to_vec();
    let sk2 = secret_key_from_bytes::<L, N>(level, &sk_bytes).expect("sk decode");
    let mut skbuf2 = [0u8; MAX_SECRETKEY_BYTES];
    assert_eq!(
        sk2.to_bytes_torsion(t, level.fp_bytes, &mut skbuf2),
        &sk_bytes[..]
    );
    assert!(secret_key_from_bytes::<L, N>(level, &sk_bytes[..sk_bytes.len() - 1]).is_none());
    eprintln!(
        "{label}: pk {} bytes, sk {} bytes, sig {} bytes ({} bits per coefficient)",
        pkn,
        sk_bytes.len(),
        signature_bytes::<L>(params),
        coefficient_bits(params)
    );
    assert_eq!(
        (pkn, sk_bytes.len(), signature_bytes::<L>(params)),
        expected,
        "{label}: sizes"
    );

    // public key: decode, re-encode, and the rejections
    let pk = public_key_from_bytes::<L>(params, pk_bytes).expect("pk decode");
    let mut pkbuf3 = [0u8; MAX_PUBLICKEY_BYTES];
    let n3 = public_key_to_bytes(&pk, &mut pkbuf3);
    assert_eq!(&pkbuf3[..n3], pk_bytes, "pk re-encodes");
    assert!(public_key_from_bytes::<L>(params, &pk_bytes[..pkn - 1]).is_none());
    let mut bad = pk_bytes.to_vec();
    let fp = level.fp_bytes;
    bad[..fp].copy_from_slice(<L as eclipse_verify::params::Prime>::prime_le_bytes());
    assert!(
        public_key_from_bytes::<L>(params, &bad).is_none(),
        "A with a limb equal to p"
    );
    let mut bad_hint = pk_bytes.to_vec();
    bad_hint[pkn - 1] ^= 2;
    assert!(
        public_key_from_bytes::<L>(params, &bad_hint).is_none(),
        "pk with another hint"
    );
    // pk with another Montgomery model of E_vk
    {
        let fake = Signature {
            curve: sk.pk.curve.clone(),
            basis: ec_curve_to_basis_2f_from_hint(&mut sk.pk.curve.clone(), t, sk.pk.hint)
                .expect("basis"),
            salt: [0u8; 64],
            tag: [0u8; 40],
        };
        let other = other_model(&fake);
        let (_, hint) = eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint(
            &mut other.curve.clone(),
            <L as eclipse_verify::params::Prime>::TWO_ADIC_EXPONENT,
            t,
        )
        .expect("basis");
        let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
        let n = public_key_to_bytes(
            &eclipse_rs::eclipse::PublicKey {
                curve: other.curve.clone(),
                hint,
            },
            &mut buf,
        );
        assert!(
            public_key_from_bytes::<L>(params, &buf[..n]).is_none(),
            "{label}: non-canonical A accepted for the public key"
        );
    }

    let mut vs = VerifyStats::default();
    for i in 0..4u32 {
        let msg = format!("{label} SUF encoding message {i}");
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
        let dec = signature_from_bytes::<L>(params, &pk, &bytes).expect("decode");
        assert!(
            verify(params, &pk, &dec, msg.as_bytes(), &mut vr, &mut vs),
            "{label}: decoded verifies"
        );
        // the re-encode identity
        let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
        let n2 = signature_to_bytes(params, &dec, &mut buf2).expect("re-encode");
        assert_eq!(&buf2[..n2], &bytes[..], "{label}: re-encode");
        // the decoded points are exactly the signer's (up to the common
        // sign the Kummer line does not see): every coefficient bit counts
        assert!(same(&dec.basis.p, &sig.basis.p));
        assert!(same(&dec.basis.q, &sig.basis.q));
        assert!(same(&dec.basis.pmq, &sig.basis.pmq));

        let cb = coefficient_bytes(params);
        let a2 = 2 * fp;
        let coeff = |bytes: &[u8], k: usize| -> [u64; 11] {
            let mut x = [0u64; 11];
            for (j, b) in bytes[a2 + 1 + k * cb..a2 + 1 + (k + 1) * cb]
                .iter()
                .enumerate()
            {
                x[j / 8] |= (*b as u64) << (8 * (j % 8));
            }
            x
        };
        let set_coeff = |bytes: &mut [u8], k: usize, x: &[u64; 11]| {
            for (j, b) in bytes[a2 + 1 + k * cb..a2 + 1 + (k + 1) * cb]
                .iter_mut()
                .enumerate()
            {
                *b = (x[j / 8] >> (8 * (j % 8))) as u8;
            }
        };
        let add_pow2 = |x: &mut [u64; 11], e: u32| {
            let mut carry = 1u64 << (e % 64);
            for w in x.iter_mut().skip((e / 64) as usize) {
                let (s, c) = w.overflowing_add(carry);
                *w = s;
                carry = c as u64;
                if carry == 0 {
                    break;
                }
            }
        };

        // rule 6: framing
        assert!(signature_from_bytes::<L>(params, &pk, &bytes[..n - 1]).is_none());
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(signature_from_bytes::<L>(params, &pk, &longer).is_none());

        // rule 1: another Montgomery model of E_sig, same isogeny
        let other = other_model(&sig);
        let mut buf_o = [0u8; MAX_SIGNATURE_BYTES];
        let n_o = signature_to_bytes(params, &other, &mut buf_o).expect("encode other model");
        assert!(
            signature_from_bytes::<L>(params, &pk, &buf_o[..n_o]).is_none(),
            "{label}: non-canonical A accepted"
        );

        // rule 2: a field element equal to p (non-canonical Fp)
        let mut bad_fp = bytes.clone();
        bad_fp[..fp].copy_from_slice(<L as eclipse_verify::params::Prime>::prime_le_bytes());
        assert!(signature_from_bytes::<L>(params, &pk, &bad_fp).is_none());

        // rule 3: another hint whose basis has full order, the same points
        // re-expressed on it
        {
            let mut e = sig.curve.clone();
            let f = <L as eclipse_verify::params::Prime>::TWO_ADIC_EXPONENT;
            let canonical_hint = bytes[a2];
            let mut found = false;
            for h in 0..=255u8 {
                if h == canonical_hint {
                    continue;
                }
                let b_t = ec_curve_to_basis_2f_from_hint(&mut e, t, h).expect("basis");
                if !test_basis_order_twof(&b_t, &e, t as usize) {
                    continue;
                }
                let b_f = ec_curve_to_basis_2f_from_hint(&mut e, f, h).expect("basis");
                if !test_basis_order_twof(&b_f, &e, f as usize) {
                    continue;
                }
                let Some(d) = ec_dlog_2_tate(&b_f, &sig.basis, &mut e, t) else {
                    continue;
                };
                let mut alt = bytes.clone();
                alt[a2] = h;
                let mut m = [d[0], d[2], d[1], d[3]];
                // normalise as the encoder would
                let first = m.iter().position(|x| x.iter().any(|&w| w != 0)).unwrap();
                let top = (m[first][((t - 1) / 64) as usize] >> ((t - 1) % 64)) & 1;
                if top == 1 {
                    for x in m.iter_mut() {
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
                    }
                }
                for (k, x) in m.iter().enumerate() {
                    let mut y = [0u64; 11];
                    y[..x.len().min(11)].copy_from_slice(&x[..x.len().min(11)]);
                    set_coeff(&mut alt, k, &y);
                }
                assert!(
                    signature_from_bytes::<L>(params, &pk, &alt).is_none(),
                    "{label}: alternative hint {h} accepted"
                );
                found = true;
                break;
            }
            assert!(found, "{label}: no alternative full-order hint found");
        }

        // rule 4: a coefficient plus 2^(e'+2) (out of range) and the
        // negated matrix (the other sign)
        let mut hi = bytes.clone();
        let mut x = coeff(&bytes, 0);
        add_pow2(&mut x, t);
        set_coeff(&mut hi, 0, &x);
        assert!(
            signature_from_bytes::<L>(params, &pk, &hi).is_none(),
            "{label}: coefficient + 2^(e'+2) accepted"
        );
        let mut twin = bytes.clone();
        for k in 0..4 {
            let mut x = coeff(&bytes, k);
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
            set_coeff(&mut twin, k, &x);
        }
        assert!(
            signature_from_bytes::<L>(params, &pk, &twin).is_none(),
            "{label}: negated matrix accepted"
        );
        // a 2-torsion shift of P_sig (coefficient + 2^(e'+1)) is a
        // well-formed encoding of a different, invalid signature
        let mut shifted = bytes.clone();
        let mut x = coeff(&bytes, 0);
        add_pow2(&mut x, t - 1);
        set_coeff(&mut shifted, 0, &x);
        match signature_from_bytes::<L>(params, &pk, &shifted) {
            None => {}
            Some(d) => {
                assert!(
                    !verify(params, &pk, &d, msg.as_bytes(), &mut vr, &mut vs),
                    "{label}: 2-torsion shift verifies"
                );
                let mut buf3 = [0u8; MAX_SIGNATURE_BYTES];
                let n3 = signature_to_bytes(params, &d, &mut buf3).expect("re-encode");
                assert_eq!(&buf3[..n3], &shifted[..]);
            }
        }

        // curves with j in {0, 1728} (A = 0, 2 A^2 = 9: j = 1728; A^2 = 3:
        // j = 0): the predicate detects them and both decoders reject them
        if i == 0 {
            use eclipse_verify::ec::has_extra_automorphisms;
            let three = Fp2::<L>::from_small(3);
            let nine_halves = Fp2::<L>::from_small(9).mul(&Fp2::<L>::from_small(2).inv());
            for a in [Fp2::<L>::zero(), three.sqrt(), nine_halves.sqrt()] {
                let c = EcCurve::<L>::from_a(&a).expect("curve");
                assert!(
                    has_extra_automorphisms(&c),
                    "{label}: j in {{0, 1728}} not detected"
                );
                let enc = a.encode();
                let mut pkb = pk_bytes.to_vec();
                pkb[..enc.len()].copy_from_slice(&enc[..]);
                for h in [0u8, 1, 7, 255] {
                    pkb[pkn - 1] = h;
                    assert!(
                        public_key_from_bytes::<L>(params, &pkb).is_none(),
                        "{label}: public key with j in {{0, 1728}} accepted"
                    );
                }
                let mut sb = bytes.clone();
                sb[..enc.len()].copy_from_slice(&enc[..]);
                assert!(
                    signature_from_bytes::<L>(params, &pk, &sb).is_none(),
                    "{label}: signature curve with j in {{0, 1728}} accepted"
                );
            }
            assert!(!has_extra_automorphisms(&sk.pk.curve));
            assert!(!has_extra_automorphisms(&sig.curve));
        }

        // the sign rule at the boundary (NormalizeMatrix): an entry equal to
        // 2^(e'+1) is fixed by negation and skipped, so of a matrix with
        // m00 = 2^(e'+1) and its negation exactly one decodes, and the
        // decoded signature re-encodes to it
        if i == 0 {
            use eclipse_verify::eclipse::encode::determinant_mod_2t;
            let mut e = sig.curve.clone();
            let b = ec_curve_to_basis_2f_from_hint(&mut e, t, bytes[a2]).expect("hint basis");
            let det = determinant_mod_2t(params, &pk, &mut e, &b).expect("determinant");
            let mut det11 = [0u64; 11];
            let dn = det.len().min(11);
            det11[..dn].copy_from_slice(&det[..dn]);
            let mask = |x: &mut [u64; 11]| {
                for (j, w) in x.iter_mut().enumerate() {
                    let lo = 64 * j as u32;
                    if lo >= t {
                        *w = 0;
                    } else if lo + 64 > t {
                        *w &= (1u64 << (t - lo)) - 1;
                    }
                }
            };
            let neg = |x: &[u64; 11]| -> [u64; 11] {
                let mut y = [0u64; 11];
                let mut borrow = 0u64;
                for j in 0..11 {
                    let (d1, b1) = 0u64.overflowing_sub(x[j]);
                    let (d2, b2) = d1.overflowing_sub(borrow);
                    y[j] = d2;
                    borrow = (b1 | b2) as u64;
                }
                mask(&mut y);
                y
            };
            let add = |x: &[u64; 11], y: &[u64; 11]| -> [u64; 11] {
                let mut z = [0u64; 11];
                let mut carry = 0u64;
                for j in 0..11 {
                    let (s1, c1) = x[j].overflowing_add(y[j]);
                    let (s2, c2) = s1.overflowing_add(carry);
                    z[j] = s2;
                    carry = (c1 | c2) as u64;
                }
                mask(&mut z);
                z
            };
            // M = (m00 m01; m10 m11) = (2^(e'+1), 2^(e'+1) - det; 1, 3), so that
            // m00 m11 - m01 m10 = det modulo 2^(e'+2) and every point has
            // full order; -M keeps m00 and negates the rest
            let mut half = [0u64; 11];
            half[((t - 1) / 64) as usize] = 1u64 << ((t - 1) % 64);
            let m01 = add(&half, &neg(&det11));
            let one = {
                let mut x = [0u64; 11];
                x[0] = 1;
                x
            };
            let three = {
                let mut x = [0u64; 11];
                x[0] = 3;
                x
            };
            let m = [half, m01, one, three];
            let m_neg = [half, neg(&m01), neg(&one), neg(&three)];
            // m00 is even, so the wire carries (m00, m10, m11)
            let write = |mm: &[[u64; 11]; 4]| -> Vec<u8> {
                let mut out = bytes.clone();
                set_coeff(&mut out, 0, &mm[0]);
                set_coeff(&mut out, 1, &mm[2]);
                set_coeff(&mut out, 2, &mm[3]);
                out
            };
            let top = (m01[((t - 1) / 64) as usize] >> ((t - 1) % 64)) & 1;
            let (good, bad) = if top == 0 {
                (write(&m), write(&m_neg))
            } else {
                (write(&m_neg), write(&m))
            };
            let d = signature_from_bytes::<L>(params, &pk, &good)
                .expect("the normalised matrix with m00 = 2^(e'+1) decodes");
            assert!(
                signature_from_bytes::<L>(params, &pk, &bad).is_none(),
                "{label}: both signs accepted at the boundary"
            );
            let mut buf3 = [0u8; MAX_SIGNATURE_BYTES];
            let n3 = signature_to_bytes(params, &d, &mut buf3).expect("re-encode");
            assert_eq!(
                &buf3[..n3],
                &good[..],
                "{label}: boundary matrix re-encodes differently"
            );
        }

        // rule 5: the salt is opaque; a changed salt decodes and fails to
        // verify, a truncated one is a framing error (rule 6)
        let mut salted = bytes.clone();
        salted[n - 1] ^= 1;
        let d = signature_from_bytes::<L>(params, &pk, &salted).expect("decodes");
        assert!(!verify(params, &pk, &d, msg.as_bytes(), &mut vr, &mut vs));

        // single-byte mutations: rejected, or re-encode identically and
        // fail to verify
        for pos in [
            0usize,
            a2 - 1,
            a2,
            a2 + 1,
            a2 + 1 + cb - 1,
            a2 + 1 + 2 * cb,
            n - 1,
        ] {
            let mut m = bytes.clone();
            m[pos] ^= 1;
            if let Some(d) = signature_from_bytes::<L>(params, &pk, &m) {
                assert!(
                    !verify(params, &pk, &d, msg.as_bytes(), &mut vr, &mut vs),
                    "{label}: mutated byte {pos} verifies"
                );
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
}

macro_rules! enc_tests {
    ($modname:ident, $level:ident, $prime:ident, $sizes:expr) => {
        mod $modname {
            type P = eclipse_verify::params::$prime;
            const N: usize = eclipse_rs::precomp::$modname::IBZ_NLIMBS;
            #[test]
            fn encoding() {
                super::run::<P, N>(&eclipse_rs::eclipse::$level(), $sizes, stringify!($modname));
            }
        }
    };
}

enc_tests!(p324_3, level1, P324_3, (83, 306, 206));
enc_tests!(p500_27, level3, P500_27, (129, 453, 300));
enc_tests!(p664_17, level5, P664_17, (169, 585, 388));
