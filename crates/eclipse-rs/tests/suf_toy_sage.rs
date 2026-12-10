//! The Rust ECLIPSE verifier on the P11 Sage model's toy signatures (feature
//! `toy`, `p = 5 * 2^14 - 1`, `e' = 8`): every honest Sage signature must
//! verify and every Sage negative (wrong `s`, swapped points, wrong key)
//! must be rejected, with the same verdicts the Sage verifier gave.
//!
//! The model's points come on the Sage deterministic basis of
//! `E_vk[2^(e'+2)]`; the Rust verifier rebuilds SQIsign's hint basis, so
//! the signature points are re-expressed on it (two-dimensional discrete
//! logarithms by Tate pairings), and both curves are moved to their
//! canonical Montgomery models first (the model's are not).
#![cfg(feature = "toy")]

use eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint;
use eclipse_verify::ec::normalize::ec_theta_to_montgomery;
use eclipse_verify::ec::point::{ec_biscalar_mul, ec_dbl_iter, test_basis_order_twof};
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::eclipse::{
    ver_isogeny_strong, ver_isogeny_strong_with, Dual, EclipseParams, VerifyStats,
};
use eclipse_verify::fp::Fp2;
use eclipse_verify::hash::{Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::HashSquaresParams;
use eclipse_verify::params::P14_5 as L;
use eclipse_verify::salt_prism::{PublicKey, Signature};

const EP: u32 = 8;
const T: u32 = EP + 2;
const PARAMS: EclipseParams = EclipseParams {
    lambda: 0,
    hsq: HashSquaresParams {
        ep: EP,
        salt_bytes: 4,
        mr_rounds: 8,
        mr_rounds_derived: 8,
        tag_bytes: 1,
    },
};

fn fp2(h: &str) -> Fp2<L> {
    let bytes: Vec<u8> = (0..h.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
        .collect();
    Fp2::<L>::decode(&bytes).expect("canonical Fp2")
}

/// A curve with a basis, moved to the canonical Montgomery model (the
/// Montgomery isomorphisms `x -> -x` and `x -> (x - g) / l`, `l^2 = g (g -
/// g')`, with `(g, 0)` another 2-torsion point).
fn canonical(a: &Fp2<L>, basis: &EcBasis<L>) -> (EcCurve<L>, EcBasis<L>) {
    let mut curve = EcCurve::<L>::from_a(a).expect("curve");
    let mut target = None;
    for pt in [&basis.p, &basis.q, &basis.pmq] {
        let four = ec_dbl_iter(pt, (T - 2) as usize, &mut curve);
        let two = ec_dbl_iter(&four, 1, &mut curve);
        if bool::from(two.x.ct_is_zero()) {
            continue;
        }
        target = Some(ec_theta_to_montgomery(&four).expect("theta").0.a);
        break;
    }
    let target = target.expect("a 4-torsion point not above (0, 0)");
    if bool::from(target.ct_equal(a)) {
        return (curve, basis.clone());
    }
    let disc = a.sqr().sub(&Fp2::from_small(4));
    let sq = disc.sqrt();
    assert!(bool::from(sq.sqr().ct_equal(&disc)));
    let alpha = a.neg().add(&sq).half();
    let beta = a.neg().sub(&sq).half();
    let mut maps: Vec<(Fp2<L>, Fp2<L>, Fp2<L>)> = vec![(Fp2::zero(), Fp2::one().neg(), a.neg())];
    for (g, g2) in [(alpha.clone(), beta.clone()), (beta, alpha)] {
        let l2 = g.mul(&g.sub(&g2));
        let l = l2.sqrt();
        assert!(bool::from(l.sqr().ct_equal(&l2)));
        let a_new = g.add(&g).sub(&g2).mul(&l.inv());
        maps.push((g.clone(), l.clone(), a_new.clone()));
        maps.push((g, l.neg(), a_new.neg()));
    }
    let (g, l, a_new) = maps
        .into_iter()
        .find(|(_, _, a_new)| bool::from(a_new.ct_equal(&target)))
        .expect("one of the six models is canonical");
    let map = |p: &EcPoint<L>| EcPoint::new(p.x.sub(&g.mul(&p.z)), l.mul(&p.z));
    let curve = EcCurve::<L>::from_a(&a_new).expect("canonical curve");
    (
        curve,
        EcBasis::new(map(&basis.p), map(&basis.q), map(&basis.pmq)),
    )
}

/// Coefficients of `b` (a basis of `E[2^T]`) on `s` (another): `b.p = m00
/// s.p + m01 s.q`, `b.q = m10 s.p + m11 s.q` modulo `2^T`, by enumerating
/// the `2^(2T)` combinations on the Kummer line (`T = 10`, a million
/// x-coordinates by differential additions), with the relative sign of the
/// rows fixed by the difference point.
fn change_of_basis(curve: &mut EcCurve<L>, b: &EcBasis<L>, s: &EcBasis<L>) -> [[u64; 2]; 2] {
    use eclipse_verify::ec::point::{ec_mul, xadd};
    use std::collections::HashMap;
    curve.normalize_curve_and_a24();
    let n = 1u64 << T;
    let key = |p: &EcPoint<L>| -> [u8; 6] {
        let mut q = p.clone();
        q.normalize();
        q.x.encode().as_slice().try_into().unwrap()
    };
    let mut table: HashMap<[u8; 6], (u64, u64)> = HashMap::new();
    for a in 0..n {
        // R_b = [a] P + [b] Q by the ladder R_{b+1} = xADD(R_b, Q, R_{b-1})
        let r0 = ec_mul(&s.p, &[a], T as usize, curve);
        let r1 = ec_biscalar_mul(&[a], &[1], T as usize, s, curve).expect("biladder");
        let mut prev = r0.clone();
        let mut cur = r1;
        table.entry(key(&prev)).or_insert((a, 0));
        for bb in 1..n {
            table.entry(key(&cur)).or_insert((a, bb));
            let next = xadd(&cur, &s.q, &prev);
            prev = cur;
            cur = next;
        }
    }
    let (a1, b1) = *table.get(&key(&b.p)).expect("P in the span");
    let (a2, b2) = *table.get(&key(&b.q)).expect("Q in the span");
    // the table gives each row up to sign; the difference point fixes the
    // relative sign
    let mask = n - 1;
    let neg = |x: u64| (n - x) & mask;
    for (c2, d2) in [(a2, b2), (neg(a2), neg(b2))] {
        let diff = ec_biscalar_mul(
            &[(a1 + neg(c2)) & mask],
            &[(b1 + neg(d2)) & mask],
            T as usize,
            s,
            curve,
        )
        .expect("biladder");
        if bool::from(diff.ct_equal(&b.pmq)) {
            return [[a1, b1], [c2, d2]];
        }
    }
    panic!("difference point matches neither sign");
}

/// Every line of a vector file through the Rust verifier: the verdicts must
/// agree with the Sage model's, and at least three lines tagged
/// `honest_tag` must verify.
fn check_vectors(text: &str, honest_tag: &str) {
    let (mut n, mut agree, mut honest) = (0, 0, 0);
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let f: Vec<&str> = line.split(' ').collect();
        let tag = f[0];
        let (a_vk, xp, xq, xpmq, a_sig, xps, xqs, xpmqs) = (
            fp2(f[1]),
            fp2(f[2]),
            fp2(f[3]),
            fp2(f[4]),
            fp2(f[5]),
            fp2(f[6]),
            fp2(f[7]),
            fp2(f[8]),
        );
        let s_val = u64::from_str_radix(f[9], 16).unwrap();
        let expected = f[10] == "1";
        let sage_vk = EcBasis::new(
            EcPoint::from_x(xp),
            EcPoint::from_x(xq),
            EcPoint::from_x(xpmq),
        );
        let sage_sig = EcBasis::new(
            EcPoint::from_x(xps),
            EcPoint::from_x(xqs),
            EcPoint::from_x(xpmqs),
        );
        let (mut e_vk, sage_vk) = canonical(&a_vk, &sage_vk);
        let (e_sig, sage_sig) = canonical(&a_sig, &sage_sig);
        assert!(test_basis_order_twof(&sage_vk, &e_vk, T as usize));
        assert!(test_basis_order_twof(&sage_sig, &e_sig, T as usize));
        // Rust's hint basis of E_vk[2^T], and the signature points on it
        let mut hint_curve = e_vk.clone();
        let (rust_vk, hint) = ec_curve_to_basis_2f_to_hint(&mut hint_curve, T, 0).expect("basis");
        let m = change_of_basis(&mut e_vk, &rust_vk, &sage_vk);
        let mut sig_curve = e_sig.clone();
        let combo = |k1: u64, k2: u64, curve: &EcCurve<L>| {
            ec_biscalar_mul(&[k1], &[k2], T as usize, &sage_sig, curve).expect("biladder")
        };
        let mask = (1u64 << T) - 1;
        let p = combo(m[0][0], m[0][1], &sig_curve);
        let q = combo(m[1][0], m[1][1], &sig_curve);
        let pmq = combo(
            (m[0][0] + (1 << T) - m[1][0]) & mask,
            (m[0][1] + (1 << T) - m[1][1]) & mask,
            &sig_curve,
        );
        sig_curve.normalize();
        sig_curve.is_a24_computed_and_normalized = false;
        let pk = PublicKey {
            curve: e_vk.clone(),
            hint,
        };
        let sig = Signature {
            curve: sig_curve,
            basis: EcBasis::new(p, q, pmq),
            salt: [0u8; 64],
            tag: [0u8; 40],
        };
        let mut s = [0u64; MAX_DEGREE_WORDS];
        s[0] = s_val;
        let s: Degree = s;
        let mut vs = VerifyStats::default();
        let got = ver_isogeny_strong(&PARAMS, &pk, &sig, &s, &mut vs);
        // the return trip by a second chain gives the same
        // verdict on every vector
        let mut cs = VerifyStats::default();
        let chain = ver_isogeny_strong_with(&PARAMS, &pk, &sig, &s, Dual::SecondChain, &mut cs);
        assert_eq!(
            got, chain,
            "{tag}: pull-back {got} (stage {}), second chain {chain} (stage {})",
            vs.stage, cs.stage
        );
        eprintln!(
            "{tag}: Sage {expected}, Rust {got} (stage {}), second chain {chain} (stage {})",
            vs.stage, cs.stage
        );
        // the wire format at toy size (P15): the honest signatures encode,
        // decode to the same points and re-encode to the same bytes
        if got {
            use eclipse_verify::eclipse::encode::{signature_bytes, MAX_SIGNATURE_BYTES};
            use eclipse_verify::eclipse::{signature_from_bytes, signature_to_bytes};
            let mut buf = [0u8; MAX_SIGNATURE_BYTES];
            let n = signature_to_bytes(&PARAMS, &sig, &mut buf).expect("encode");
            assert_eq!(n, signature_bytes::<L>(&PARAMS));
            let dec = signature_from_bytes::<L>(&PARAMS, &pk, &buf[..n]).expect("decode");
            assert!(ver_isogeny_strong(
                &PARAMS,
                &pk,
                &dec,
                &s,
                &mut VerifyStats::default()
            ));
            assert!(ver_isogeny_strong_with(
                &PARAMS,
                &pk,
                &dec,
                &s,
                Dual::SecondChain,
                &mut VerifyStats::default()
            ));
            let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
            let n2 = signature_to_bytes(&PARAMS, &dec, &mut buf2).expect("re-encode");
            assert_eq!(&buf2[..n2], &buf[..n], "{tag}: re-encode");
            eprintln!("  encoded in {n} bytes, re-encode identical");
        }
        n += 1;
        agree += (got == expected) as u32;
        honest += (tag == honest_tag && got) as u32;
    }
    eprintln!(
        "{agree}/{n} verdicts agree with the Sage model ({honest} honest signatures verified)"
    );
    assert_eq!(agree, n);
    assert!(honest >= 3);
}

#[test]
fn sage_toy_signatures() {
    check_vectors(include_str!("vectors/suf_toy_sage.txt"), "honest");
}

/// Signatures under `RandSK`-derived toy keys (R02, `sage/toy/checks_rk.py`):
/// they verify under the derived key and not under the master key or under
/// another derived key.
#[test]
fn sage_toy_derived_key_signatures() {
    check_vectors(include_str!("vectors/rk_toy_sage.txt"), "derived");
}
