//! P24: the return trip through the recorded surfaces against
//! the pre-P24 verifier.
//!
//! The shipped `ver_isogeny_strong` evaluates `Phi_2_hat` step by step as
//! the dual of the forward chain's first `e' - 1` steps, dividing by the
//! null points the forward chain recorded on the way out, and ends with the
//! dual of the gluing in the gluing's own coordinates. The pre-P24 verifier
//! (`ver_isogeny_strong_pre_p24` below, the P14 to P22 code kept here as
//! the reference) ran a second `(2^(e'-1), 2^(e'-1))`-chain from `A_2`
//! with its own kernel (`3 x 2^e'` doublings and the 2-torsion patterns),
//! its own balanced strategy and codomain arithmetic, and a splitting into
//! canonical Montgomery models. Both compute `F = Phi_2_hat o omega o
//! Phi_1` and accept exactly when `F(T, 0) = ([s] T, [s] [s^-1] sigma T)`
//! on the Kummer lines for the three basis points, so they must agree on
//! every input that reaches the return trip. This test asserts that
//! agreement on
//!
//! - every KAT signature of the three levels (accepted by both),
//! - the negatives of the round-trip tests (`crates/eclipse-rs/tests/eclipse.rs`),
//! - honest signatures against wrong degrees (`s + 2^k`, the mirror
//!   `2^(e'-1) - s`, random odd `s`), which pass the forward chain and the
//!   `omega` check and exercise the whole return trip before the point
//!   comparison rejects,
//! - random tampering of the decoded signature points,
//! - every bit flip of the level I KAT signature that still decodes and
//!   still hashes into `Squares_e'` (tag flips excluded: they leave the
//!   isogeny check's input unchanged and `verify` rejects them by the tag),
//! - fresh keys and messages at every level.
//!
//! Inputs on which the two could differ, an intermediate surface whose
//! regular theta null point has a zero coordinate (an intermediate product
//! of elliptic curves), occur with probability about `e' / p` per
//! signature and are rejected by the shipped verifier (ePrint 2026/2312, Appendix A
//! Section 4); none is reachable by a test.

use eclipse_rs::eclipse::{
    keygen, sign, Level, PublicKey, SecretKey, SignStats, Signature, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::point::{ec_biscalar_mul, ec_mul, test_basis_order_twof};
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::eclipse::{
    is_canonical, proj_equal, public_key_from_bytes, signature_from_bytes, ver_isogeny_strong,
    EclipseParams, VerifyStats, OMEGA,
};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::hash::{bit_length, Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::{hash_to_squares, is_in_squares};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::theta::chain::{theta_chain_from_structure, theta_chain_two_stage, ChainStage};
use eclipse_verify::theta::{
    ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints, ThetaPoint,
};

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"p24")
}

fn release() -> bool {
    !cfg!(debug_assertions)
}

// ---------------------------------------------------------------------------
// the pre-P24 verifier, verbatim but for the public building blocks

/// The sign pattern of a 2-torsion theta point `t` (dual coordinates) of
/// the structure with dual null point `n`: `1` for `(x, -y, z, -t)`, `2`
/// for `(x, y, -z, -t)`, `3` for `(x, -y, -z, t)`, `0` for none.
fn two_torsion_pattern<L: FpBackend>(t: &ThetaPoint<L>, n: &ThetaPoint<L>) -> u8 {
    let same = |a: &Fp2<L>, b: &Fp2<L>| bool::from(a.mul(&n.x).ct_equal(&t.x.mul(b)));
    let (sy, sz, st) = (same(&t.y, &n.y), same(&t.z, &n.z), same(&t.t, &n.t));
    let (ny, nz, nt) = (
        same(&t.y, &n.y.neg()),
        same(&t.z, &n.z.neg()),
        same(&t.t, &n.t.neg()),
    );
    if ny && sz && nt {
        1
    } else if sy && nz && nt {
        2
    } else if ny && nz && st {
        3
    } else {
        0
    }
}

/// `VerIsogenyStrong` as shipped from P14 (P22 `omega`) to P24: `Phi_1`
/// with the snapshot after `e' - 1` steps, `omega`, the dual kernel from
/// the doubled pushed points ordered by their 2-torsion patterns, the
/// second chain with splitting, the product identified with `E_vk x E_sig`
/// in either order, and the point comparison.
fn ver_isogeny_strong_pre_p24<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
) -> bool {
    let ep = params.ep();
    let t = params.torsion();
    let sw = params.hsq.s_words();
    if bit_length(&s[..sw]) >= ep || s[0] & 1 == 0 {
        return false;
    }
    if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
        return false;
    }
    if !bool::from(sig.curve.c.ct_is_one()) {
        return false;
    }
    let mut e_vk = pk.curve.clone();
    let Some(mut e_sig) = EcCurve::<L>::from_a(&sig.curve.a) else {
        return false;
    };
    let Some(b_vk) = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint) else {
        return false;
    };
    if !test_basis_order_twof(&b_vk, &e_vk, t as usize) {
        return false;
    }
    let b_sig = sig.basis.clone();
    if !test_basis_order_twof(&b_sig, &e_sig, t as usize) {
        return false;
    }
    if !is_canonical(&mut e_vk, &b_vk, t) || !is_canonical(&mut e_sig, &b_sig, t) {
        return false;
    }
    let push = [
        ThetaCouplePoint::on_e1(b_vk.p.clone()),
        ThetaCouplePoint::on_e1(b_vk.q.clone()),
        ThetaCouplePoint::on_e1(b_vk.pmq.clone()),
    ];
    let mut e12 = ThetaCoupleCurve {
        e1: e_vk.clone(),
        e2: e_sig.clone(),
    };
    let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &b_sig);
    let Some((mut mid, fin)): Option<(ChainStage<L>, ChainStage<L>)> =
        theta_chain_two_stage(ep as u16, &mut e12, &ker, &push)
    else {
        return false;
    };
    let n_fin = fin.structure.dual_null_point();
    let n_mid = mid.structure.dual_null_point();
    if !proj_equal(&OMEGA.apply(&n_fin), &n_mid) {
        return false;
    }
    let n_dual = (ep - 1) as u16;
    let d: [ThetaPoint<L>; 3] = core::array::from_fn(|i| mid.structure.double(&mid.points[i]));
    let mut first = None;
    let mut second = None;
    for (i, di) in d.iter().enumerate() {
        let t2 = mid.structure.double_iter(di, n_dual + 1);
        match two_torsion_pattern(&t2, &n_mid) {
            1 => first = Some(i),
            2 => second = Some(i),
            _ => {}
        }
    }
    let (Some(k1), Some(k2)) = (first, second) else {
        return false;
    };
    let moved: [ThetaPoint<L>; 3] = core::array::from_fn(|i| OMEGA.apply(&fin.points[i]));
    let mut progress = 0u16;
    let Some(out) = theta_chain_from_structure(
        n_dual,
        &mid.structure,
        &d[k1],
        &d[k2],
        &moved,
        false,
        &mut progress,
    ) else {
        return false;
    };
    let (e3, e4) = (&out.codomain.e1, &out.codomain.e2);
    let straight = bool::from(e3.a.ct_equal(&e_vk.a) & e4.a.ct_equal(&e_sig.a));
    let swapped = bool::from(e3.a.ct_equal(&e_sig.a) & e4.a.ct_equal(&e_vk.a));
    if !straight && !swapped {
        return false;
    }
    let sbits = (ep - 1) as usize;
    let expect_vk = [
        ec_mul(&b_vk.p, &s[..sw], sbits, &mut e_vk),
        ec_mul(&b_vk.q, &s[..sw], sbits, &mut e_vk),
        ec_mul(&b_vk.pmq, &s[..sw], sbits, &mut e_vk),
    ];
    let expect_sig = [
        ec_mul(&b_sig.p, &s[..sw], sbits, &mut e_sig),
        ec_mul(&b_sig.q, &s[..sw], sbits, &mut e_sig),
        ec_mul(&b_sig.pmq, &s[..sw], sbits, &mut e_sig),
    ];
    for i in 0..3 {
        let Some(img) = out.images[i].as_ref() else {
            return false;
        };
        let (on_vk, on_sig): (&EcPoint<L>, &EcPoint<L>) = if straight {
            (&img.p1, &img.p2)
        } else {
            (&img.p2, &img.p1)
        };
        if bool::from(on_vk.is_zero() | on_sig.is_zero()) {
            return false;
        }
        if !bool::from(on_vk.ct_equal(&expect_vk[i]) & on_sig.ct_equal(&expect_sig[i])) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// the comparison harness

/// Outcome counters of one level.
#[derive(Default, Debug)]
struct Tally {
    /// Inputs compared.
    compared: u32,
    /// Inputs both verifiers accepted.
    accepted: u32,
    /// Inputs on which the shipped verifier ran the return trip (stage 8
    /// reached or passed), so that the two computations of `Phi_2_hat`
    /// are what decided.
    return_trip: u32,
}

/// Both verifiers on `(pk, sig, s)`; they must agree. `expect` fixes the
/// required outcome when known.
fn compare<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    expect: Option<bool>,
    what: &str,
    tally: &mut Tally,
) -> bool {
    let mut vs = VerifyStats::default();
    let new = ver_isogeny_strong(params, pk, sig, s, &mut vs);
    let old = ver_isogeny_strong_pre_p24(params, pk, sig, s);
    assert_eq!(
        new, old,
        "{what}: shipped verifier {new}, pre-P24 verifier {old} (stage {})",
        vs.stage
    );
    if let Some(e) = expect {
        assert_eq!(new, e, "{what}: expected {e}");
    }
    tally.compared += 1;
    if new {
        tally.accepted += 1;
    }
    if vs.stage >= 8 {
        tally.return_trip += 1;
    }
    new
}

/// `2^k` as limbs.
fn pow2(k: u32) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out[(k / 64) as usize] = 1u64 << (k % 64);
    out
}

/// `x - v` for a small `v` (no underflow).
fn sub_small(x: &mut [u64; MAX_DEGREE_WORDS], v: u64) {
    let (r, mut borrow) = x[0].overflowing_sub(v);
    x[0] = r;
    for w in x.iter_mut().skip(1) {
        if !borrow {
            break;
        }
        let (r, b) = w.overflowing_sub(1);
        *w = r;
        borrow = b;
    }
}

/// The signature with `P_sig` replaced by `[k1] P_sig + [k2] Q_sig` (and the
/// difference point kept consistent).
fn tamper_p<L: FpBackend>(
    sig: &Signature<L>,
    k1: &[u64; MAX_DEGREE_WORDS],
    k2: &[u64; MAX_DEGREE_WORDS],
    t: usize,
) -> Signature<L> {
    let curve = sig.curve.clone();
    let p = ec_biscalar_mul(k1, k2, t, &sig.basis, &curve).expect("biladder");
    let mut k2m1 = *k2;
    if k2m1 == [0u64; MAX_DEGREE_WORDS] {
        k2m1 = pow2(t as u32);
    }
    sub_small(&mut k2m1, 1);
    let pmq = ec_biscalar_mul(k1, &k2m1, t, &sig.basis, &curve).expect("biladder");
    let mut out = sig.clone();
    out.basis = EcBasis::new(p, sig.basis.q.clone(), pmq);
    out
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

/// The wrong-degree and tampering cases on one honest `(pk, sig, s)`:
/// every one rejected by both.
#[allow(clippy::too_many_arguments)]
fn negatives<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    label: &str,
    r: &mut ShakeRng,
    vr: &mut ShakeRng,
    tally: &mut Tally,
    mutations: usize,
) {
    let ep = params.ep();
    let t = params.torsion() as usize;
    let sw = params.hsq.s_words();
    let reject = |sig: &Signature<L>, s: &Degree, what: &str, tally: &mut Tally| {
        compare(
            params,
            pk,
            sig,
            s,
            Some(false),
            &format!("{label}: {what}"),
            tally,
        );
    };

    // wrong degrees on the honest isogeny: the forward chain and omega pass
    let mut s2 = *s;
    loop {
        s2[0] += 2;
        if is_in_squares(&s2[..sw], &params.hsq, vr) {
            break;
        }
    }
    reject(sig, &s2, "wrong s (next member of Squares_e')", tally);
    for k in [1u32, 2, 8, 64, ep - 2] {
        let mut sk = *s;
        let p = pow2(k);
        let mut carry = 0u64;
        for (w, a) in sk.iter_mut().zip(p.iter()) {
            let (x, c1) = w.overflowing_add(*a);
            let (y, c2) = x.overflowing_add(carry);
            *w = y;
            carry = (c1 | c2) as u64;
        }
        if bit_length(&sk[..sw]) < ep {
            reject(sig, &sk, &format!("s + 2^{k}"), tally);
        }
    }
    let mut mirror = pow2(ep - 1);
    let (mut borrow, mut i) = (0u64, 0usize);
    while i < MAX_DEGREE_WORDS {
        let (x, b1) = mirror[i].overflowing_sub(s[i]);
        let (y, b2) = x.overflowing_sub(borrow);
        mirror[i] = y;
        borrow = (b1 | b2) as u64;
        i += 1;
    }
    reject(sig, &mirror, "the mirror s' = 2^(e'-1) - s", tally);
    for j in 0..mutations {
        let sr = random_odd(r, ep);
        reject(sig, &sr, &format!("random odd s #{j}"), tally);
    }

    // the round-trip negatives on the points
    let mut swapped = sig.clone();
    swapped.basis = EcBasis::new(
        sig.basis.q.clone(),
        sig.basis.p.clone(),
        sig.basis.pmq.clone(),
    );
    reject(&swapped, s, "swapped (P_sig, Q_sig)", tally);
    let one = pow2(0);
    let three = {
        let mut x = pow2(0);
        x[0] = 3;
        x
    };
    let zero = [0u64; MAX_DEGREE_WORDS];
    reject(&tamper_p(sig, &three, &zero, t), s, "[3] P_sig", tally);
    reject(
        &tamper_p(sig, &one, &pow2(t as u32 - 1), t),
        s,
        "P_sig + 2-torsion",
        tally,
    );
    reject(
        &tamper_p(sig, &one, &pow2(t as u32 - 2), t),
        s,
        "P_sig + 4-torsion",
        tally,
    );
    reject(&tamper_p(sig, &one, &one, t), s, "P_sig + Q_sig", tally);
    let mut other = sig.clone();
    other.curve = pk.curve.clone();
    reject(&other, s, "E_sig replaced by E_vk", tally);

    // random tampering: P_sig -> [k1] P_sig + [k2] Q_sig with k1 odd
    for j in 0..mutations {
        let k1 = random_odd(r, t as u32);
        let mut k2 = random_odd(r, t as u32);
        k2[0] &= !1u64;
        if j % 2 == 1 {
            k2[0] |= 1;
        }
        reject(
            &tamper_p(sig, &k1, &k2, t),
            s,
            &format!("random [k1] P_sig + [k2] Q_sig #{j}"),
            tally,
        );
    }
}

/// The accepted `s` of an honest signature.
fn accepted_s<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    vr: &mut ShakeRng,
) -> Degree {
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let (s, _d, _tag) = hash_to_squares(
        &params.hsq,
        &evk,
        msg,
        &sig.salt[..params.hsq.salt_bytes],
        vr,
    )
    .expect("member");
    s
}

/// One KAT entry's public key, signature and message.
struct Kat {
    pk: Vec<u8>,
    sig: Vec<u8>,
    msg: Vec<u8>,
}

fn kats(name: &str) -> Vec<Kat> {
    let on_disk =
        std::fs::read_to_string(format!("tests/kat/ECLIPSE_{name}.rsp")).expect("KAT file");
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
            assert_eq!(msg.len(), mlen);
            Kat {
                pk: hex::decode(field("pk")).unwrap(),
                sig: sm[..sm.len() - mlen].to_vec(),
                msg,
            }
        })
        .collect()
}

fn level<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    name: &str,
    kat_entries: usize,
    fresh_keys: usize,
    mutations: usize,
) {
    let params = &level.params;
    let mut r = rng(name);
    let mut vr = rng(&format!("{name} verifier"));
    let mut tally = Tally::default();

    // every KAT signature, and the negatives on the first
    let kat = kats(name);
    assert_eq!(kat.len(), 20, "{name}: KAT entries");
    for (i, k) in kat.iter().take(kat_entries).enumerate() {
        let pk = public_key_from_bytes::<L>(params, &k.pk).expect("KAT pk");
        let sig = signature_from_bytes::<L>(params, &pk, &k.sig).expect("KAT sig");
        let s = accepted_s(params, &pk, &sig, &k.msg, &mut vr);
        compare(
            params,
            &pk,
            &sig,
            &s,
            Some(true),
            &format!("{name}: KAT {i}"),
            &mut tally,
        );
        if i == 0 {
            negatives(
                params,
                &pk,
                &sig,
                &s,
                &format!("{name}: KAT 0"),
                &mut r,
                &mut vr,
                &mut tally,
                mutations,
            );
        }
    }

    // fresh keys and messages, with the negatives on the first
    for kidx in 0..fresh_keys {
        let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
        for m in 0..2 {
            let msg = format!("{name} P24 equivalence key {kidx} message {m}");
            let sig: Signature<L> = sign::<L, N, ShakeRng>(
                level,
                &sk,
                msg.as_bytes(),
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign");
            let s = accepted_s(params, &sk.pk, &sig, msg.as_bytes(), &mut vr);
            compare(
                params,
                &sk.pk,
                &sig,
                &s,
                Some(true),
                &format!("{name}: fresh key {kidx} message {m}"),
                &mut tally,
            );
            if kidx == 0 && m == 0 {
                negatives(
                    params,
                    &sk.pk,
                    &sig,
                    &s,
                    &format!("{name}: fresh key 0"),
                    &mut r,
                    &mut vr,
                    &mut tally,
                    mutations,
                );
            }
        }
    }
    eprintln!(
        "{name}: {} inputs compared, {} accepted by both, {} decided by the return trip",
        tally.compared, tally.accepted, tally.return_trip
    );
    assert!(
        tally.return_trip > tally.accepted,
        "{name}: no rejection decided by the return trip"
    );
}

#[test]
fn level1_equivalence() {
    let (entries, keys, muts) = if release() { (20, 6, 8) } else { (2, 1, 2) };
    level::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level1(),
        "p324_3",
        entries,
        keys,
        muts,
    );
}

#[test]
fn level3_equivalence() {
    let (entries, keys, muts) = if release() { (20, 2, 4) } else { (1, 1, 1) };
    level::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level3(),
        "p500_27",
        entries,
        keys,
        muts,
    );
}

#[test]
fn level5_equivalence() {
    let (entries, keys, muts) = if release() { (20, 2, 4) } else { (1, 1, 1) };
    level::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level5(),
        "p664_17",
        entries,
        keys,
        muts,
    );
}

/// Every bit flip of the level I KAT signature that still decodes and
/// whose salt still hashes into `Squares_e'`: both verifiers agree (and
/// reject).
#[test]
fn level1_bit_flips_agree() {
    type L = eclipse_verify::params::P324_3;
    let lv = eclipse_rs::eclipse::level1();
    let params = &lv.params;
    let mut vr = rng("bit flips");
    let k = &kats("p324_3")[0];
    let pk = public_key_from_bytes::<L>(params, &k.pk).expect("KAT pk");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let step = if release() { 1 } else { 64 };
    let mut tally = Tally::default();
    let (mut decoded, mut hashed, mut tag_flips) = (0u32, 0u32, 0u32);
    for bit in (0..8 * k.sig.len()).step_by(step) {
        let mut m = k.sig.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        let Some(d) = signature_from_bytes::<L>(params, &pk, &m) else {
            continue;
        };
        decoded += 1;
        let Some((s, _d, tag)) = hash_to_squares(
            &params.hsq,
            &evk,
            &k.msg,
            &d.salt[..params.hsq.salt_bytes],
            &mut vr,
        ) else {
            continue;
        };
        hashed += 1;
        // a flip in the tag leaves s and the isogeny intact: `verify`
        // rejects it by the tag comparison before the isogeny check, which
        // is not the verifiers' business here
        let tb = params.hsq.tag_bytes();
        if tag[..tb] != d.tag[..tb] {
            tag_flips += 1;
            continue;
        }
        compare(
            params,
            &pk,
            &d,
            &s,
            Some(false),
            &format!("bit {bit} flipped"),
            &mut tally,
        );
    }
    eprintln!(
        "p324_3 KAT 0: {} bits flipped (step {step}), {decoded} decode, {hashed} hash into Squares_e', {tag_flips} change only the tag, {} compared, {} decided by the return trip, {} accepted",
        (8 * k.sig.len()).div_ceil(step),
        tally.compared,
        tally.return_trip,
        tally.accepted
    );
    assert_eq!(tally.accepted, 0);
    assert!(tally.compared > 0);
}
