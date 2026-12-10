//! The verifier's change of theta structure at stage 6 (ePrint 2026/2312
//! Section 4, the completeness lemma; Appendix A, the constant): the
//! shipped verifier tries the derived constant only and rejects when it
//! does not carry the one null point to the other or when the point check
//! fails under it.
//!
//! - Under the shipped verifier every known-answer signature of the eight
//!   files (the three levels and the second level I prime, both chain
//!   profiles) is accepted with one candidate tested, under both return
//!   trips at level I.
//! - The wrong-s variants of every level I known-answer signature (the
//!   mirror degree, the next member of Squares_e', s + 2^k, random odd s),
//!   whose chain and null-point match pass, are rejected at the point
//!   check with one candidate tested and no enumeration; the negatives
//!   that change the kernel (swapped basis, another codomain, tampered
//!   points) are rejected with at most one candidate tested.
//! - Under the `omega-search` feature (not shipped) the enumeration of `G`
//!   after the constant is compiled in and the two tests at the end force
//!   it: with the identity or another element tried first the same
//!   signatures are accepted at the derived constant's position in the
//!   enumeration, and the tampering suite is rejected on that path.

use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_verify::ec::point::ec_biscalar_mul;
use eclipse_verify::ec::EcBasis;
#[cfg(feature = "omega-search")]
use eclipse_verify::eclipse::{find_omega, ver_isogeny_strong_with_first, Omega, OMEGA};
use eclipse_verify::eclipse::{
    public_key_from_bytes, signature_from_bytes, ver_isogeny_strong_with, Dual, EclipseParams,
    PublicKey, Signature, VerifyStats, LEVEL1, MAX_PUBLICKEY_BYTES,
};
use eclipse_verify::hash::{Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::{hash_to_squares, is_in_squares};
use eclipse_verify::params::P324_3;
#[cfg(feature = "omega-search")]
use eclipse_verify::theta::group::{ThetaChange, ORDER};

type L1 = P324_3;

struct Kat {
    pk: Vec<u8>,
    sig: Vec<u8>,
    msg: Vec<u8>,
}

fn kats(name: &str) -> Vec<Kat> {
    let path = format!("tests/kat/ECLIPSE_{name}.rsp");
    let on_disk = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    on_disk
        .split("\n\n")
        .filter(|b| b.starts_with("count"))
        .map(|block| {
            let field = |key: &str| -> String {
                block
                    .lines()
                    .find_map(|l| l.strip_prefix(&format!("{key} = ")))
                    .unwrap_or_else(|| panic!("{key}"))
                    .trim()
                    .to_string()
            };
            let mlen: usize = field("mlen").parse().unwrap();
            let sm = hex::decode(field("sm")).unwrap();
            let msg = hex::decode(field("msg")).unwrap();
            Kat {
                pk: hex::decode(field("pk")).unwrap(),
                sig: sm[..sm.len() - mlen].to_vec(),
                msg,
            }
        })
        .collect()
}

/// The accepted `s` of an honest signature.
fn accepted_s(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
    msg: &[u8],
) -> Degree {
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let mut vr = ShakeRng::new(b"omega search", b"verifier");
    let (s, _d, _tag) = hash_to_squares(
        &params.hsq,
        &evk,
        msg,
        &sig.salt[..params.hsq.salt_bytes],
        &mut vr,
    )
    .expect("member");
    s
}

/// The `s` of a signature whose salt or tag may be tampered: `None` when
/// the membership test or the tag comparison (lines 2 and 3 of the
/// verifier) already rejects it, before the isogeny checks.
#[cfg(feature = "omega-search")]
fn member_s(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
    msg: &[u8],
) -> Option<Degree> {
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let mut vr = ShakeRng::new(b"omega search", b"verifier");
    hash_to_squares(
        &params.hsq,
        &evk,
        msg,
        &sig.salt[..params.hsq.salt_bytes],
        &mut vr,
    )
    .and_then(|(s, _d, tag)| {
        // line 3 of the verifier: the tag must match the digest's
        eclipse_verify::hash::tag_matches(params.hsq.tag_bytes(), &tag, &sig.tag).then_some(s)
    })
}

fn pow2(k: u32) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out[(k / 64) as usize] = 1u64 << (k % 64);
    out
}

/// The signature with `P_sig` replaced by `[k1] P_sig + [k2] Q_sig`.
fn tamper_p(
    sig: &Signature<L1>,
    k1: &[u64; MAX_DEGREE_WORDS],
    k2: &[u64; MAX_DEGREE_WORDS],
    t: usize,
) -> Signature<L1> {
    let curve = sig.curve.clone();
    let p = ec_biscalar_mul(k1, k2, t, &sig.basis, &curve).expect("biladder");
    let mut k2m1 = *k2;
    if k2m1 == [0u64; MAX_DEGREE_WORDS] {
        k2m1 = pow2(t as u32);
    }
    k2m1[0] -= 1;
    let pmq = ec_biscalar_mul(k1, &k2m1, t, &sig.basis, &curve).expect("biladder");
    let mut out = sig.clone();
    out.basis = EcBasis::new(p, sig.basis.q.clone(), pmq);
    out
}

/// The verdict and stats with `first` tried before `G`, under `dual`.
#[cfg(feature = "omega-search")]
fn forced(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
    s: &Degree,
    dual: Dual,
    first: &Omega,
) -> (bool, VerifyStats) {
    let mut stats = VerifyStats::default();
    let ok = ver_isogeny_strong_with_first(params, pk, sig, s, dual, first, &mut stats);
    (ok, stats)
}

/// The position of the derived constant in the enumeration of `G`
/// (1-based), so that a search starting elsewhere reaches it after that
/// many candidates plus the one tried first.
#[cfg(feature = "omega-search")]
fn position_of_omega() -> u32 {
    let mut pos = 0u32;
    for k in 0..ORDER {
        pos += 1;
        if ThetaChange::element(k) == OMEGA {
            return pos;
        }
    }
    panic!("the derived constant is not in the table");
}

/// The shipped verifier at level I, both return trips: every known-answer
/// signature accepted with the constant as the only candidate, and its
/// wrong-s variants (the mirror degree, the next member of Squares_e',
/// s + 2^k, random odd s), whose chain and null-point match pass, rejected
/// at the point check with one candidate tested and one match; the
/// negatives that change the kernel rejected with one candidate tested.
/// Debug builds take the first two signatures. Not under the `omega-search`
/// feature, which compiles the enumeration in.
#[cfg(not(feature = "omega-search"))]
#[test]
fn constant_only_accepts_honest_and_rejects_wrong_s() {
    let params = &LEVEL1;
    let t = params.torsion() as usize;
    let ep = params.ep();
    let sw = params.hsq.s_words();
    let take = if cfg!(debug_assertions) {
        2
    } else {
        usize::MAX
    };
    let mut r = ShakeRng::new(b"omega search", b"wrong s");
    let mut vr = ShakeRng::new(b"omega search", b"wrong s verifier");
    let verdict = |pk: &PublicKey<L1>, sig: &Signature<L1>, s: &Degree, dual: Dual| {
        let mut stats = VerifyStats::default();
        let ok = ver_isogeny_strong_with(params, pk, sig, s, dual, &mut stats);
        (ok, stats)
    };
    let mut n = 0usize;
    let mut wrong_s = 0usize;
    let mut kernel_negatives = 0usize;
    for (i, k) in kats("p324_3").iter().take(take).enumerate() {
        let pk = public_key_from_bytes::<L1>(params, &k.pk).expect("KAT pk");
        let sig = signature_from_bytes::<L1>(params, &pk, &k.sig).expect("KAT sig");
        let s = accepted_s(params, &pk, &sig, &k.msg);
        // the wrong-s variants: the mirror, the next member, s + 2^k, random odd s
        let mut variants: Vec<(String, Degree)> = vec![];
        let mut mirror = pow2(ep - 1);
        let mut borrow = 0u64;
        for (m, w) in mirror.iter_mut().zip(s.iter()) {
            let (x, b1) = m.overflowing_sub(*w);
            let (y, b2) = x.overflowing_sub(borrow);
            *m = y;
            borrow = (b1 | b2) as u64;
        }
        variants.push(("the mirror s' = 2^(e'-1) - s".into(), mirror));
        let mut next = s;
        loop {
            next[0] += 2;
            if is_in_squares(&next[..sw], &params.hsq, &mut vr) {
                break;
            }
        }
        variants.push(("the next member of Squares_e'".into(), next));
        for kk in [1u32, 2, 8, 64, ep - 2] {
            let mut sk2 = s;
            let p = pow2(kk);
            let mut carry = 0u64;
            for (w, a) in sk2.iter_mut().zip(p.iter()) {
                let (x, c1) = w.overflowing_add(*a);
                let (y, c2) = x.overflowing_add(carry);
                *w = y;
                carry = (c1 | c2) as u64;
            }
            if eclipse_verify::hash::bit_length(&sk2[..sw]) < ep {
                variants.push((format!("s + 2^{kk}"), sk2));
            }
        }
        for j in 0..2 {
            variants.push((format!("random odd s #{j}"), random_odd(&mut r, ep)));
        }
        for dual in [Dual::PullBack, Dual::SecondChain] {
            let (ok, stats) = verdict(&pk, &sig, &s, dual);
            assert!(ok, "KAT {i} {dual:?}: accepted");
            assert_eq!(
                (stats.omega_candidates, stats.omega_matches, stats.stage),
                (1, 1, 11),
                "KAT {i} {dual:?}: the constant is the only candidate"
            );
            for (what, v) in &variants {
                let (ok, stats) = verdict(&pk, &sig, v, dual);
                assert!(!ok, "KAT {i} {dual:?}: {what} is rejected");
                assert_eq!(
                    (stats.omega_candidates, stats.omega_matches, stats.stage),
                    (1, 1, 9),
                    "KAT {i} {dual:?}: {what} is rejected at the point check under the constant, no enumeration"
                );
                wrong_s += 1;
            }
            // the negatives that change the kernel: one candidate tested
            let mut swapped = sig.clone();
            swapped.basis = EcBasis::new(
                sig.basis.q.clone(),
                sig.basis.p.clone(),
                sig.basis.pmq.clone(),
            );
            let mut other = sig.clone();
            other.curve = pk.curve.clone();
            let mut bytes = [0u8; 16];
            assert!(r.fill(&mut bytes));
            let mut k1 = [0u64; MAX_DEGREE_WORDS];
            let mut k2 = [0u64; MAX_DEGREE_WORDS];
            k1[0] = u64::from_le_bytes(bytes[..8].try_into().unwrap()) | 1;
            k2[0] = u64::from_le_bytes(bytes[8..].try_into().unwrap()) & !1;
            let tampered = tamper_p(&sig, &k1, &k2, t);
            for (what, bad) in [
                ("swapped (P_sig, Q_sig)", &swapped),
                ("E_sig replaced by E_vk", &other),
                ("random [k1] P_sig + [k2] Q_sig", &tampered),
            ] {
                let (ok, stats) = verdict(&pk, bad, &s, dual);
                assert!(!ok, "KAT {i} {dual:?}: {what} is rejected");
                assert!(
                    stats.omega_candidates <= 1,
                    "KAT {i} {dual:?}: {what}: at most one candidate tested (none when the chain itself fails), no enumeration"
                );
                kernel_negatives += 1;
            }
        }
        n += 1;
    }
    eprintln!(
        "constant only: {n} level I known-answer signatures accepted at (1, 1, 11) under both return trips; {wrong_s} wrong-s variants rejected at (1, 1, 9); {kernel_negatives} kernel negatives rejected with at most one candidate tested"
    );
}

#[cfg(feature = "omega-search")]
#[test]
fn search_accepts_honest_signatures_and_rejects_tampered_ones() {
    let params = &LEVEL1;
    let t = params.torsion() as usize;
    let ep = params.ep();
    let take = if cfg!(debug_assertions) { 2 } else { 6 };
    let omega_pos = position_of_omega();
    let wrong_firsts: Vec<Omega> = [ThetaChange::IDENTITY]
        .into_iter()
        .chain((0..ORDER).step_by(2777).map(ThetaChange::element))
        .filter(|g| *g != OMEGA)
        .collect();
    let mut r = ShakeRng::new(b"omega search", b"tamper");
    for (i, k) in kats("p324_3").iter().take(take).enumerate() {
        let pk = public_key_from_bytes::<L1>(params, &k.pk).expect("KAT pk");
        let sig = signature_from_bytes::<L1>(params, &pk, &k.sig).expect("KAT sig");
        let s = accepted_s(params, &pk, &sig, &k.msg);
        for dual in [Dual::PullBack, Dual::SecondChain] {
            // the honest path: the derived constant, one candidate
            let mut stats = VerifyStats::default();
            assert!(ver_isogeny_strong_with(
                params, &pk, &sig, &s, dual, &mut stats
            ));
            assert_eq!(
                (stats.omega_candidates, stats.omega_matches, stats.stage),
                (1, 1, 11),
                "KAT {i}"
            );
            let (ok, stats) = forced(params, &pk, &sig, &s, dual, &OMEGA);
            assert!(
                ok && stats.omega_candidates == 1,
                "KAT {i}: forced with the constant itself"
            );

            // the fallback: another element first, the search reaches the constant
            for first in &wrong_firsts {
                let (ok, stats) = forced(params, &pk, &sig, &s, dual, first);
                assert!(
                    ok,
                    "KAT {i} {dual:?}: accepted through the search (first {:#x})",
                    first.key()
                );
                assert_eq!(
                    stats.omega_candidates,
                    1 + omega_pos,
                    "KAT {i} {dual:?}: the search's deciding candidate is the derived constant"
                );
                assert_eq!(
                    stats.omega_matches, 1,
                    "KAT {i} {dual:?}: one match on the way"
                );
                assert_eq!(stats.stage, 11);
            }
            eprintln!(
                "KAT {i} {dual:?}: accepted under the constant (1 candidate) and through the search ({} candidates, {} wrong first elements)",
                1 + omega_pos,
                wrong_firsts.len()
            );

            // the negatives, through the forced search
            let first = &ThetaChange::IDENTITY;
            let mut mirror = pow2(ep - 1);
            let mut borrow = 0u64;
            for (m, w) in mirror.iter_mut().zip(s.iter()) {
                let (x, b1) = m.overflowing_sub(*w);
                let (y, b2) = x.overflowing_sub(borrow);
                *m = y;
                borrow = (b1 | b2) as u64;
            }
            let (ok, stats) = forced(params, &pk, &sig, &mirror, dual, first);
            assert!(!ok, "KAT {i} {dual:?}: the mirror s is rejected");
            assert_eq!(
                stats.omega_candidates as usize,
                1 + ORDER,
                "every element was tried"
            );
            assert!(
                stats.omega_matches >= 1,
                "the null points still match under the wrong s"
            );

            let mut swapped = sig.clone();
            swapped.basis = EcBasis::new(
                sig.basis.q.clone(),
                sig.basis.p.clone(),
                sig.basis.pmq.clone(),
            );
            let (ok, _) = forced(params, &pk, &swapped, &s, dual, first);
            assert!(!ok, "KAT {i} {dual:?}: swapped (P_sig, Q_sig) is rejected");

            let mut other = sig.clone();
            other.curve = pk.curve.clone();
            let (ok, _) = forced(params, &pk, &other, &s, dual, first);
            assert!(!ok, "KAT {i} {dual:?}: E_sig replaced by E_vk is rejected");

            for j in 0..2 {
                let mut bytes = [0u8; 16];
                assert!(r.fill(&mut bytes));
                let mut k1 = [0u64; MAX_DEGREE_WORDS];
                let mut k2 = [0u64; MAX_DEGREE_WORDS];
                k1[0] = u64::from_le_bytes(bytes[..8].try_into().unwrap()) | 1;
                k2[0] = u64::from_le_bytes(bytes[8..].try_into().unwrap()) & !1;
                if j == 1 {
                    k2[0] |= 1;
                }
                let (ok, _) = forced(params, &pk, &tamper_p(&sig, &k1, &k2, t), &s, dual, first);
                assert!(
                    !ok,
                    "KAT {i} {dual:?}: random [k1] P_sig + [k2] Q_sig #{j} is rejected"
                );
            }
        }
        // the public search helper agrees with the verifier's first match
        let (found, tested) = find_omega(
            &eclipse_verify::theta::ThetaPoint::<L1> {
                x: eclipse_verify::fp::Fp2::one(),
                y: eclipse_verify::fp::Fp2::one(),
                z: eclipse_verify::fp::Fp2::one(),
                t: eclipse_verify::fp::Fp2::one(),
            },
            &OMEGA.apply(&eclipse_verify::theta::ThetaPoint::<L1> {
                x: eclipse_verify::fp::Fp2::one(),
                y: eclipse_verify::fp::Fp2::one(),
                z: eclipse_verify::fp::Fp2::one(),
                t: eclipse_verify::fp::Fp2::one(),
            }),
        )
        .expect("a match");
        assert_eq!((found, tested), (OMEGA, 1));
    }
}

/// A random odd scalar of fewer than `bits` bits.
fn random_odd(r: &mut ShakeRng, bits: u32) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    let mut bytes = [0u8; 8 * MAX_DEGREE_WORDS];
    assert!(r.fill(&mut bytes));
    for (w, c) in out.iter_mut().zip(bytes.chunks(8)) {
        *w = u64::from_le_bytes(c.try_into().unwrap());
    }
    let keep = bits - 1;
    for (i, w) in out.iter_mut().enumerate() {
        let lo = 64 * i as u32;
        if lo >= keep {
            *w = 0;
        } else if lo + 64 > keep {
            *w &= (1u64 << (keep - lo)) - 1;
        }
    }
    out[0] |= 1;
    out
}

/// The level I tampering suite of `verify_profiles.rs`, on the forced
/// search path (the identity tried first, so every rejection goes through
/// the enumeration of G): every bit flip of the first known-answer
/// signature and of its public key that still decodes, the wrong-degree
/// negatives (s + 2^k, the mirror, random odd s) and the point negatives
/// ([3] P_sig, P_sig plus 2- or 4-torsion, P_sig + Q_sig, swapped basis,
/// another codomain, random combinations), under both return trips.
#[cfg(feature = "omega-search")]
#[test]
fn forced_search_rejects_the_tampering_suite() {
    use eclipse_rs::eclipse::{keygen, sign, Level, SecretKey, SignStats};
    use eclipse_rs::salt_prism::SaltMode;
    let level: Level<{ eclipse_rs::precomp::p324_3::IBZ_NLIMBS }> = eclipse_rs::eclipse::level1();
    let params = &level.params;
    let ep = params.ep();
    let t = params.torsion() as usize;
    let sw = params.hsq.s_words();
    let release = !cfg!(debug_assertions);
    let (step, mutations) = if release { (4, 4) } else { (64, 1) };
    let first = &ThetaChange::IDENTITY;
    let mut r = ShakeRng::new(b"omega search", b"suite");
    let mut vr = ShakeRng::new(b"omega search", b"suite verifier");
    let mut rejected = 0u32;
    let mut by_membership = 0u32;
    let mut reject = |pk: &PublicKey<L1>, sig: &Signature<L1>, s: &Degree, what: &str| {
        for dual in [Dual::PullBack, Dual::SecondChain] {
            let (ok, stats) = forced(params, pk, sig, s, dual, first);
            assert!(!ok, "{what} ({dual:?}): accepted, stage {}", stats.stage);
        }
        rejected += 1;
    };

    // bit flips of the first known-answer signature and of its public key
    let k = &kats("p324_3")[0];
    let pk = public_key_from_bytes::<L1>(params, &k.pk).expect("KAT pk");
    for bit in (0..8 * k.sig.len()).step_by(step) {
        let mut m = k.sig.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        if let Some(d) = signature_from_bytes::<L1>(params, &pk, &m) {
            // the hash is not rerun here: the isogeny checks alone must
            // reject a flipped signature whose salt and tag still decode
            let Some(s2) = member_s(params, &pk, &d, &k.msg) else {
                by_membership += 1;
                continue;
            };
            reject(&pk, &d, &s2, &format!("signature bit {bit} flipped"));
        }
    }
    for bit in (0..8 * k.pk.len()).step_by(step) {
        let mut m = k.pk.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        if let Some(pk2) = public_key_from_bytes::<L1>(params, &m) {
            if let Some(d) = signature_from_bytes::<L1>(params, &pk2, &k.sig) {
                let Some(s2) = member_s(params, &pk2, &d, &k.msg) else {
                    by_membership += 1;
                    continue;
                };
                reject(&pk2, &d, &s2, &format!("public key bit {bit} flipped"));
            }
        }
    }

    // wrong degrees on the honest isogeny of a fresh key, as in the suite
    const N1: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    let mut sk_rng = ShakeRng::new(b"omega search", b"fresh key");
    let sk: SecretKey<L1, N1> = keygen(&level, &mut sk_rng).expect("keygen");
    let pk = sk.public_key().clone();
    let sig: Signature<L1> = sign::<L1, N1, ShakeRng>(
        &level,
        &sk,
        b"forced search",
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .expect("sign");
    let s = accepted_s(params, &pk, &sig, b"forced search");
    assert!(ver_isogeny_strong_with(
        params,
        &pk,
        &sig,
        &s,
        Dual::PullBack,
        &mut VerifyStats::default()
    ));
    let mut s2 = s;
    loop {
        s2[0] += 2;
        if is_in_squares(&s2[..sw], &params.hsq, &mut vr) {
            break;
        }
    }
    reject(&pk, &sig, &s2, "wrong s (next member of Squares_e')");
    for kk in [1u32, 2, 8, 64, ep - 2] {
        let mut sk2 = s;
        let p = pow2(kk);
        let mut carry = 0u64;
        for (w, a) in sk2.iter_mut().zip(p.iter()) {
            let (x, c1) = w.overflowing_add(*a);
            let (y, c2) = x.overflowing_add(carry);
            *w = y;
            carry = (c1 | c2) as u64;
        }
        if eclipse_verify::hash::bit_length(&sk2[..sw]) < ep {
            reject(&pk, &sig, &sk2, &format!("s + 2^{kk}"));
        }
    }
    let mut mirror = pow2(ep - 1);
    let mut borrow = 0u64;
    for (m, w) in mirror.iter_mut().zip(s.iter()) {
        let (x, b1) = m.overflowing_sub(*w);
        let (y, b2) = x.overflowing_sub(borrow);
        *m = y;
        borrow = (b1 | b2) as u64;
    }
    reject(&pk, &sig, &mirror, "the mirror s' = 2^(e'-1) - s");
    for j in 0..mutations {
        let sr = random_odd(&mut r, ep);
        reject(&pk, &sig, &sr, &format!("random odd s #{j}"));
    }

    // the point negatives
    let mut swapped = sig.clone();
    swapped.basis = EcBasis::new(
        sig.basis.q.clone(),
        sig.basis.p.clone(),
        sig.basis.pmq.clone(),
    );
    reject(&pk, &swapped, &s, "swapped (P_sig, Q_sig)");
    let one = pow2(0);
    let three = {
        let mut x = pow2(0);
        x[0] = 3;
        x
    };
    let zero = [0u64; MAX_DEGREE_WORDS];
    reject(&pk, &tamper_p(&sig, &three, &zero, t), &s, "[3] P_sig");
    reject(
        &pk,
        &tamper_p(&sig, &one, &pow2(t as u32 - 1), t),
        &s,
        "P_sig + 2-torsion",
    );
    reject(
        &pk,
        &tamper_p(&sig, &one, &pow2(t as u32 - 2), t),
        &s,
        "P_sig + 4-torsion",
    );
    reject(&pk, &tamper_p(&sig, &one, &one, t), &s, "P_sig + Q_sig");
    let mut other = sig.clone();
    other.curve = pk.curve.clone();
    reject(&pk, &other, &s, "E_sig replaced by E_vk");
    for j in 0..mutations {
        let k1 = random_odd(&mut r, t as u32);
        let mut k2 = random_odd(&mut r, t as u32);
        k2[0] &= !1u64;
        if j % 2 == 1 {
            k2[0] |= 1;
        }
        reject(
            &pk,
            &tamper_p(&sig, &k1, &k2, t),
            &s,
            &format!("random [k1] P_sig + [k2] Q_sig #{j}"),
        );
    }
    eprintln!(
        "forced search: {rejected} negatives rejected under both return trips, {by_membership} flips rejected by the membership test or the tag before the chain"
    );
}

/// The shipped verifier (each file's profile, the derived constant tried
/// first) on every known-answer signature of the eight ECLIPSE files: the
/// three levels and the second level I prime, under both chain profiles,
/// 20 signatures each.  Every one is accepted with the statistics
/// (candidates, matches, stage) = (1, 1, 11).  Debug builds take the
/// first two entries per file.
#[test]
fn constant_first_on_every_known_answer_signature() {
    use eclipse_rs::eclipse::{
        level1, level1_chain, level3, level3_chain, level5, level5_chain, mike_rigorous_l1,
        mike_rigorous_l1_chain,
    };
    use eclipse_verify::eclipse::verify;
    use eclipse_verify::fp::FpBackend;
    use eclipse_verify::params::{P374_117, P500_27, P664_17};
    use eclipse_verify::precomp::PrimePrecomp;
    use eclipse_verify::rng::NoRng;

    fn file<L: FpBackend + PrimePrecomp>(params: &EclipseParams, name: &str) -> usize {
        let take = if cfg!(debug_assertions) {
            2
        } else {
            usize::MAX
        };
        let mut n = 0;
        for (i, k) in kats(name).iter().take(take).enumerate() {
            let pk = public_key_from_bytes::<L>(params, &k.pk).expect("KAT pk");
            let sig = signature_from_bytes::<L>(params, &pk, &k.sig).expect("KAT sig");
            let mut stats = VerifyStats::default();
            assert!(
                verify(params, &pk, &sig, &k.msg, &mut NoRng, &mut stats),
                "{name} count {i}: accepted"
            );
            assert_eq!(
                (stats.omega_candidates, stats.omega_matches, stats.stage),
                (1, 1, 11),
                "{name} count {i}: the constant is the first and only candidate"
            );
            n += 1;
        }
        eprintln!(
            "{name}: {n} known-answer signatures accepted at the first candidate, (1, 1, 11) each"
        );
        n
    }

    let total = file::<L1>(&level1().params, "p324_3")
        + file::<P500_27>(&level3().params, "p500_27")
        + file::<P664_17>(&level5().params, "p664_17")
        + file::<P374_117>(&mike_rigorous_l1().params, "p374_117")
        + file::<L1>(&level1_chain().params, "p324_3_chain")
        + file::<P500_27>(&level3_chain().params, "p500_27_chain")
        + file::<P664_17>(&level5_chain().params, "p664_17_chain")
        + file::<P374_117>(&mike_rigorous_l1_chain().params, "p374_117_chain");
    if !cfg!(debug_assertions) {
        assert_eq!(total, 160, "eight files of 20 signatures");
    }
    eprintln!("{total} known-answer signatures over eight files, every one at the first candidate");
}
