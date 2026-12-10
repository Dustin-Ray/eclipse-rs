//! ECLIPSE in dimension 4 (feature `dim4`, experimental): the checks.
//!
//! (1) Honest signatures at level I verify, re-encode to themselves, and
//! fail under another key and for another message, at the hash and at the
//! isogeny check.
//! (2) Every single-bit flip of a signature is rejected.
//! (3) The changes tried by name: the two points negated, exchanged, moved
//! by the 2-torsion and the 4-torsion, multiplied by `1 + 2^(r-1)`; the
//! squares exchanged; each sign change of a square; another degree.
//! (4) Levels III and V: signatures verify, re-encode, and a sample of
//! bit flips is rejected.
//!
//! Counts by default: 100 signatures in (1), all flips of 3 signatures in
//! (2). `ECLIPSE_DIM4_SIGS` and `ECLIPSE_DIM4_FLIP_SIGS` change them; the
//! run recorded in `docs/DIM4.md` used 100 and 100:
//!
//!     ECLIPSE_DIM4_FLIP_SIGS=100 cargo test --release -p eclipse-rs \
//!         --features dim4 --test dim4 -- --nocapture
#![cfg(feature = "dim4")]

use eclipse_rs::dim4::{sign, Dim4SignStats};
use eclipse_rs::eclipse::{Level1Key, SecretKey, SigningLevel};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::dim4::encode::{
    coefficient_bytes, signature_bytes, signature_from_bytes, signature_layout, signature_to_bytes,
    MAX_SIGNATURE_BYTES, SIGNATURE_BYTES_LEVEL1, SIGNATURE_BYTES_LEVEL3, SIGNATURE_BYTES_LEVEL5,
};
use eclipse_verify::dim4::hash::{hash_to_two_squares, TwoSquares};
use eclipse_verify::dim4::{
    check_isogeny, verify_bytes, Dim4Key, Dim4Level, Dim4Options, Dim4Reject, HdReject,
};
use eclipse_verify::eclipse::encode::signature_matrix_at;
use eclipse_verify::hash::MAX_DEGREE_WORDS;
use eclipse_verify::params::{Level1, Level3, Level5};
use eclipse_verify::salt_prism::Signature;
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

fn env(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

const CHECKED: Dim4Options = Dim4Options {
    kernel_points: eclipse_verify::dim4::KernelPoints::TwoWithImageCheck,
    half_chains: eclipse_verify::dim4::HalfChains::One,
    check_points: true,
    bind_images: true,
};

/// A key pair, its prepared key, and signatures of `count` messages.
struct Batch<L: Dim4Level, const N: usize> {
    sk: SecretKey<L, N>,
    key: Dim4Key<L>,
    msgs: Vec<Vec<u8>>,
    sigs: Vec<Vec<u8>>,
    stats: Vec<Dim4SignStats>,
}

fn batch<L: SigningLevel<N> + Dim4Level, const N: usize>(label: &str, count: usize) -> Batch<L, N> {
    let mut rng = ShakeRng::new(label.as_bytes(), b"tst");
    let sk = SecretKey::<L, N>::generate(&mut rng).expect("keygen");
    let key = Dim4Key::<L>::new(sk.public_key()).expect("the key prepares");
    let (mut msgs, mut sigs, mut stats) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..count {
        let msg = format!("{label}, message {i}").into_bytes();
        let mut st = Dim4SignStats::default();
        let sig = sign::<L, N, ShakeRng>(&L::level(), &sk, &msg, SaltMode::Deterministic, &mut st)
            .expect("sign");
        msgs.push(msg);
        sigs.push(sig.as_bytes().to_vec());
        stats.push(st);
    }
    Batch {
        sk,
        key,
        msgs,
        sigs,
        stats,
    }
}

/// The hash's output for a signature's salt, and the decoded signature.
fn decode<L: Dim4Level>(key: &Dim4Key<L>, msg: &[u8], sig: &[u8]) -> (TwoSquares, Signature<L>) {
    let params = &L::DIM4;
    let (salt, _) = eclipse_verify::dim4::encode::salt_and_tag::<L>(params, sig).unwrap();
    let h = hash_to_two_squares(&params.hash, key.coefficient(), key.encoded(), msg, salt)
        .expect("in the set");
    let s = signature_from_bytes::<L>(params, key.dlog_table(), &h.q, sig).expect("decodes");
    (h, s)
}

/// (1) for one batch against another key.
fn honest<L: SigningLevel<N> + Dim4Level, const N: usize>(
    b: &Batch<L, N>,
    other: &Dim4Key<L>,
    tally: &mut BTreeMap<String, usize>,
) {
    let params = &L::DIM4;
    let mut bump = |k: &str| *tally.entry(k.to_string()).or_default() += 1;
    for (i, (msg, sig)) in b.msgs.iter().zip(&b.sigs).enumerate() {
        assert_eq!(sig.len(), signature_bytes::<L>(params));
        let report = verify_bytes::<L>(&b.key, msg, sig, &Dim4Options::default());
        assert!(report.is_ok(), "signature {i}: {report:?}");
        assert!(b.key.verify(msg, sig));
        bump("verified");
        if report.unwrap().fell_back {
            bump("fell back to four points");
        }
        // the same with the points' orders and pairings tested again
        assert!(
            verify_bytes::<L>(&b.key, msg, sig, &CHECKED).is_ok(),
            "signature {i}, checked"
        );

        // decode, encode: the same bytes
        let (h, s) = decode::<L>(&b.key, msg, sig);
        let mut again = [0u8; MAX_SIGNATURE_BYTES];
        let n = signature_to_bytes::<L>(params, &s, &mut again).expect("encodes");
        assert_eq!(&again[..n], &sig[..], "signature {i} re-encodes to itself");
        bump("re-encoded to itself");

        // another message: the hash or the tag
        let wrong = verify_bytes::<L>(&b.key, b"another message", sig, &Dim4Options::default());
        assert!(
            matches!(wrong, Err(Dim4Reject::NotInSet) | Err(Dim4Reject::Tag)),
            "signature {i}, another message: {wrong:?}"
        );
        bump("rejected for another message");

        // another key: the hash or the tag, and below them the isogeny
        // check itself with this signature's own squares and degree
        let wrong = verify_bytes::<L>(other, msg, sig, &Dim4Options::default());
        assert!(
            matches!(wrong, Err(Dim4Reject::NotInSet) | Err(Dim4Reject::Tag)),
            "signature {i}, another key: {wrong:?}"
        );
        for opts in [Dim4Options::default(), CHECKED] {
            let wrong = check_isogeny::<L>(other, &s, &h.a1, &h.a2, &h.q, &opts);
            assert!(
                matches!(wrong, Err(Dim4Reject::Chain(_))),
                "signature {i}, another key, isogeny check: {wrong:?}"
            );
        }
        bump("rejected under another key");
    }
    for st in &b.stats {
        *tally.entry("hash candidates".into()).or_default() += st.hash_attempts as usize;
        *tally.entry("restarts".into()).or_default() += st.restarts as usize;
    }
}

#[test]
fn honest_signatures_level1() {
    let total = env("ECLIPSE_DIM4_SIGS", 100);
    let keys = 5usize;
    let batches: Vec<Batch<Level1, _>> = (0..keys)
        .map(|k| batch::<Level1, _>(&format!("dim4 honest I, key {k}"), total.div_ceil(keys)))
        .collect();
    let mut tally = BTreeMap::new();
    for (k, b) in batches.iter().enumerate() {
        honest(b, &batches[(k + 1) % keys].key, &mut tally);
    }
    println!("level I, {keys} keys: {tally:?}");
    assert!(tally["verified"] >= total);
    assert_eq!(tally["verified"], tally["re-encoded to itself"]);
    assert_eq!(tally["verified"], tally["rejected for another message"]);
    assert_eq!(tally["verified"], tally["rejected under another key"]);
}

#[test]
fn signing_is_a_function_of_key_and_message() {
    let mut rng = ShakeRng::new(b"dim4 determinism", b"tst");
    let sk = Level1Key::generate(&mut rng).unwrap();
    let key = Dim4Key::<Level1>::new(sk.public_key()).unwrap();
    let a = sk.sign_dim4(b"message").unwrap();
    let b = sk.sign_dim4(b"message").unwrap();
    assert_eq!(a.as_bytes(), b.as_bytes());
    let c = sk.sign_dim4_randomized(b"message", &mut rng).unwrap();
    assert_ne!(a.as_bytes(), c.as_bytes());
    assert!(key.verify(b"message", c.as_bytes()));
    // not ECLIPSE's signature of the same message, and not of its length
    let mut buf = [0u8; eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES];
    let ecl = sk.sign(b"message").unwrap();
    let ecl = ecl.to_bytes(&mut buf).unwrap();
    assert_ne!(ecl.len(), a.as_bytes().len());
    assert!(!key.verify(b"message", ecl));
}

#[test]
fn sizes() {
    assert_eq!(
        signature_bytes::<Level1>(&Level1::DIM4),
        SIGNATURE_BYTES_LEVEL1
    );
    assert_eq!(
        signature_bytes::<Level3>(&Level3::DIM4),
        SIGNATURE_BYTES_LEVEL3
    );
    assert_eq!(
        signature_bytes::<Level5>(&Level5::DIM4),
        SIGNATURE_BYTES_LEVEL5
    );
    assert_eq!(
        (
            SIGNATURE_BYTES_LEVEL1,
            SIGNATURE_BYTES_LEVEL3,
            SIGNATURE_BYTES_LEVEL5
        ),
        (170, 252, 328)
    );
    let sum = |l: [(&str, usize); 5]| l.iter().map(|f| f.1).sum::<usize>();
    assert_eq!(sum(signature_layout::<Level1>(&Level1::DIM4)), 170);
    assert_eq!(sum(signature_layout::<Level3>(&Level3::DIM4)), 252);
    assert_eq!(sum(signature_layout::<Level5>(&Level5::DIM4)), 328);
    println!(
        "level I layout: {:?}",
        signature_layout::<Level1>(&Level1::DIM4)
    );
    println!(
        "level III layout: {:?}",
        signature_layout::<Level3>(&Level3::DIM4)
    );
    println!(
        "level V layout: {:?}",
        signature_layout::<Level5>(&Level5::DIM4)
    );
}

/// Every flip of the bits `step * k` of `sig`, with the reasons counted.
/// Panics on an accepted flip.
fn flips<L: Dim4Level>(
    key: &Dim4Key<L>,
    msg: &[u8],
    sig: &[u8],
    step: usize,
) -> BTreeMap<String, usize> {
    let mut reasons = BTreeMap::new();
    for bit in (0..8 * sig.len()).step_by(step) {
        let mut flipped = sig.to_vec();
        flipped[bit / 8] ^= 1 << (bit % 8);
        match verify_bytes::<L>(key, msg, &flipped, &Dim4Options::default()) {
            Ok(_) => panic!("bit {bit} flipped and the signature still verifies"),
            Err(e) => *reasons.entry(format!("{e:?}")).or_default() += 1,
        }
    }
    reasons
}

#[test]
fn every_single_bit_flip_is_rejected_level1() {
    let count = env("ECLIPSE_DIM4_FLIP_SIGS", 3);
    let keys = 5usize.min(count);
    let per_key = count.div_ceil(keys);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut total: BTreeMap<String, usize> = BTreeMap::new();
    let mut signatures = 0usize;
    for k in 0..keys {
        let b = batch::<Level1, _>(&format!("dim4 honest I, key {k}"), per_key);
        let jobs: Vec<(usize, &Vec<u8>, &Vec<u8>)> = b
            .msgs
            .iter()
            .zip(&b.sigs)
            .enumerate()
            .map(|(i, (m, s))| (i, m, s))
            .collect();
        let key = &b.key;
        let results: Vec<BTreeMap<String, usize>> = std::thread::scope(|scope| {
            let handles: Vec<_> = jobs
                .chunks(jobs.len().div_ceil(threads).max(1))
                .map(|chunk| {
                    scope.spawn(move || {
                        chunk
                            .iter()
                            .map(|(_, m, s)| flips::<Level1>(key, m, s, 1))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().expect("no flip verifies"))
                .collect()
        });
        signatures += results.len();
        for r in results {
            for (reason, n) in r {
                *total.entry(reason).or_default() += n;
            }
        }
    }
    let flips_total: usize = total.values().sum();
    println!(
        "level I: {signatures} signatures, {flips_total} single-bit flips, all rejected: {total:?}"
    );
    assert_eq!(flips_total, signatures * 8 * SIGNATURE_BYTES_LEVEL1);
}

// (3) the changes tried by name

fn big(x: &[u64]) -> BigUint {
    let mut bytes = Vec::new();
    for w in x {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    BigUint::from_bytes_le(&bytes)
}

fn limbs(x: &BigUint) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    for (i, w) in x.to_u64_digits().into_iter().enumerate() {
        out[i] = w;
    }
    out
}

/// The matrix `[m00, m01, m10, m11]` of a decoded signature.
fn matrix<L: Dim4Level>(s: &Signature<L>) -> [BigUint; 4] {
    let (m, _) = signature_matrix_at::<L>(L::DIM4.torsion(), s).expect("the matrix");
    core::array::from_fn(|i| big(&m[i]))
}

/// `sig` with the three coefficients of `m` in the place of its own.
fn with_matrix<L: Dim4Level>(sig: &[u8], m: &[BigUint; 4]) -> Vec<u8> {
    let params = &L::DIM4;
    let cb = coefficient_bytes(params);
    let mut out = sig.to_vec();
    let mut pos = signature_layout::<L>(params)[0].1 + 1;
    let omitted = if m[0].bit(0) { 3 } else { 1 };
    for (i, x) in m.iter().enumerate() {
        if i == omitted {
            continue;
        }
        let mut b = x.to_bytes_le();
        assert!(b.len() <= cb);
        b.resize(cb, 0);
        out[pos..pos + cb].copy_from_slice(&b);
        pos += cb;
    }
    out
}

fn det(m: &[BigUint; 4], modulus: &BigUint) -> BigUint {
    (&m[0] * &m[3] + modulus * modulus - &m[1] * &m[2]) % modulus
}

#[test]
fn named_changes_are_rejected_level1() {
    let b = batch::<Level1, _>("dim4 named changes I", 4);
    let other = batch::<Level1, _>("dim4 named changes I, second key", 1);
    let params = &Level1::DIM4;
    let r = params.torsion();
    let two_r = BigUint::one() << r as usize;
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    let mut bump = |k: &str, e: &dyn std::fmt::Debug| {
        *tally.entry(format!("{k}: {e:?}")).or_default() += 1;
    };
    let default = Dim4Options::default();
    for (i, (msg, sig)) in b.msgs.iter().zip(&b.sigs).enumerate() {
        let (h, s) = decode::<Level1>(&b.key, msg, sig);
        let m = matrix::<Level1>(&s);
        // the helper writes back what it read
        assert_eq!(with_matrix::<Level1>(sig, &m), *sig, "signature {i}");

        // the two points negated: -M, the same points on the Kummer line
        let neg: [BigUint; 4] = core::array::from_fn(|k| (&two_r - &m[k]) % &two_r);
        let res = verify_bytes::<Level1>(&b.key, msg, &with_matrix::<Level1>(sig, &neg), &default);
        assert_eq!(res, Err(Dim4Reject::Decode), "signature {i}: -M");
        bump("both points negated", &res);

        // the two points multiplied by c = 1 + 2^(r-1), c^2 = 1 modulo 2^r.
        // Of cM and -cM the normalised one decodes. The chain and its image
        // condition on the squares accept it; the comparison of the third
        // component with the signature's points refuses it.
        let half = BigUint::one() << (r - 1) as usize;
        let scaled: [BigUint; 4] =
            core::array::from_fn(|k| (&m[k] + &half * (&m[k] % 2u32)) % &two_r);
        let scaled_neg: [BigUint; 4] = core::array::from_fn(|k| (&two_r - &scaled[k]) % &two_r);
        let unbound = Dim4Options {
            bind_images: false,
            ..default
        };
        let mut decoded = 0;
        for cand in [&scaled, &scaled_neg] {
            let bytes = with_matrix::<Level1>(sig, cand);
            let res = verify_bytes::<Level1>(&b.key, msg, &bytes, &default);
            assert!(res.is_err(), "signature {i}: scaled: {res:?}");
            let Some(s2) = signature_from_bytes::<Level1>(params, b.key.dlog_table(), &h.q, &bytes)
            else {
                continue;
            };
            decoded += 1;
            assert_eq!(res, Err(Dim4Reject::Chain(HdReject::HdImageMismatch)));
            bump("points multiplied by 1 + 2^(r-1)", &res);
            let res = check_isogeny::<Level1>(&b.key, &s2, &h.a1, &h.a2, &h.q, &unbound);
            assert!(res.is_ok(), "signature {i}: scaled, unbound: {res:?}");
            bump(
                "points multiplied by 1 + 2^(r-1), third component not compared",
                &res,
            );
        }
        assert_eq!(decoded, 1, "signature {i}: one of cM and -cM is normalised");

        // one point negated; the two points exchanged
        for (name, mm) in [
            (
                "first point negated",
                [neg[0].clone(), m[1].clone(), neg[2].clone(), m[3].clone()],
            ),
            (
                "second point negated",
                [m[0].clone(), neg[1].clone(), m[2].clone(), neg[3].clone()],
            ),
            (
                "points exchanged",
                [m[1].clone(), m[0].clone(), m[3].clone(), m[2].clone()],
            ),
        ] {
            let res =
                verify_bytes::<Level1>(&b.key, msg, &with_matrix::<Level1>(sig, &mm), &default);
            assert!(res.is_err(), "signature {i}: {name}: {res:?}");
            bump(name, &res);
        }

        // the points moved by the 2-torsion and by the 4-torsion: M + 2^(r-k) N
        // for every N modulo 2^k that keeps the determinant, k = 1, 2
        for k in [1u32, 2] {
            let shift = BigUint::one() << (r - k) as usize;
            let (mut tried, base) = (0usize, 1u32 << k);
            for code in 1..base.pow(4) {
                let n: [u32; 4] = core::array::from_fn(|j| code / base.pow(j as u32) % base);
                let mm: [BigUint; 4] = core::array::from_fn(|j| (&m[j] + &shift * n[j]) % &two_r);
                if det(&mm, &two_r) != det(&m, &two_r) {
                    continue;
                }
                tried += 1;
                let bytes = with_matrix::<Level1>(sig, &mm);
                let res = verify_bytes::<Level1>(&b.key, msg, &bytes, &default);
                assert!(
                    res.is_err(),
                    "signature {i}: moved by 2^(r-{k}) {n:?}: {res:?}"
                );
                bump(&format!("points moved by the {}-torsion", base), &res);
            }
            assert!(tried > 0);
        }

        // the squares exchanged; each sign change, modulo 2^r and as an
        // integer of the limbs' width; another degree
        let (a1, a2, q) = (big(&h.a1), big(&h.a2), big(&h.q));
        let wide = BigUint::one() << 192usize;
        let check = |a1: &BigUint, a2: &BigUint, q: &BigUint| {
            check_isogeny::<Level1>(&b.key, &s, &limbs(a1), &limbs(a2), &limbs(q), &default)
        };
        assert!(
            check(&a1, &a2, &q).is_ok(),
            "signature {i}: the hash's own values"
        );
        let res = check(&a2, &a1, &q);
        assert_eq!(
            res,
            Err(Dim4Reject::Chain(HdReject::NormEquation)),
            "signature {i}"
        );
        bump("squares exchanged", &res);
        for modulus in [&two_r, &wide] {
            for (name, x1, x2) in [
                ("-a1", modulus - &a1, a2.clone()),
                ("-a2", a1.clone(), modulus - &a2),
                ("-a1 and -a2", modulus - &a1, modulus - &a2),
            ] {
                let res = check(&x1, &x2, &q);
                assert_eq!(
                    res,
                    Err(Dim4Reject::Chain(HdReject::NormEquation)),
                    "signature {i}: {name}"
                );
                bump(name, &res);
            }
        }
        let res = check(&a1, &a2, &(&q + 8u32));
        assert_eq!(
            res,
            Err(Dim4Reject::Chain(HdReject::NormEquation)),
            "signature {i}"
        );
        bump("q + 8", &res);

        // another signature's squares and degree, a consistent triple: the
        // chain itself refuses
        let j = (i + 1) % b.sigs.len();
        let (hj, _) = decode::<Level1>(&b.key, &b.msgs[j], &b.sigs[j]);
        let res = check(&big(&hj.a1), &big(&hj.a2), &big(&hj.q));
        assert!(
            matches!(res, Err(Dim4Reject::Chain(_))),
            "signature {i}: {res:?}"
        );
        bump("another signature's squares and degree", &res);

        // the signature's points under another key's basis
        let res = check_isogeny::<Level1>(&other.key, &s, &h.a1, &h.a2, &h.q, &default);
        assert!(
            matches!(res, Err(Dim4Reject::Chain(_))),
            "signature {i}: {res:?}"
        );
        bump("another key's basis", &res);
    }
    assert!(!a_zero_matrix_is_a_signature(&b));
    println!("level I, {} signatures, the named changes:", b.sigs.len());
    for (k, n) in &tally {
        println!("  {n:4}  {k}");
    }
}

/// The all-zero coefficients, and the all-zero signature: refused.
fn a_zero_matrix_is_a_signature<const N: usize>(b: &Batch<Level1, N>) -> bool {
    let zero: [BigUint; 4] = core::array::from_fn(|_| BigUint::zero());
    let z = with_matrix::<Level1>(&b.sigs[0], &zero);
    b.key.verify(&b.msgs[0], &z) || b.key.verify(&b.msgs[0], &vec![0u8; b.sigs[0].len()])
}

/// (4) at one level.
fn other_level<L: SigningLevel<N> + Dim4Level, const N: usize>(tag: &str, count: usize) {
    let b = batch::<L, N>(&format!("dim4 honest {tag}"), count);
    let other = batch::<L, N>(&format!("dim4 honest {tag}, second key"), 1);
    let mut tally = BTreeMap::new();
    honest(&b, &other.key, &mut tally);
    // one bit in eleven of the first signature, and every bit of its
    // coefficients
    let (msg, sig) = (&b.msgs[0], &b.sigs[0]);
    let mut reasons = flips::<L>(&b.key, msg, sig, 11);
    let layout = signature_layout::<L>(&L::DIM4);
    let start = 8 * (layout[0].1 + 1);
    for bit in start..start + 8 * layout[2].1 {
        let mut flipped = sig.clone();
        flipped[bit / 8] ^= 1 << (bit % 8);
        let res = verify_bytes::<L>(&b.key, msg, &flipped, &Dim4Options::default());
        assert!(res.is_err(), "level {tag}: coefficient bit {bit}");
        *reasons
            .entry(format!("{:?}", res.unwrap_err()))
            .or_default() += 1;
    }
    println!("level {tag}: {tally:?}; flips rejected: {reasons:?}");
    let _ = &b.sk;
}

#[test]
fn levels_3_and_5() {
    let count = env("ECLIPSE_DIM4_SIGS_35", 3);
    other_level::<Level3, _>("III", count);
    other_level::<Level5, _>("V", count);
}
