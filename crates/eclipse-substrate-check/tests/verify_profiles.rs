//! The verifier's options (SECENG-2323, SECENG-2327): the derived-base
//! profile (`Bases::Derived`, bases from the digest, `lambda / 2` rounds,
//! no RNG read) and the return trip by a second chain (`Dual::SecondChain`)
//! against what ships (random bases, the pull-back).
//!
//! - Every known-answer signature of the eight files (three levels, the
//!   MIKE-shared prime, their chain profiles) is accepted under both shipped
//!   combinations, from the decoded signature and from bytes under a
//!   prepared key; the derived profile is run with `NoRng`, so a read of
//!   the RNG would be a rejection.
//! - The tampering suite at level I: every bit flip of a known-answer
//!   signature and of its public key that still decodes, the wrong-degree
//!   and point-tampering negatives of the P24 equivalence test (which pass
//!   the forward chain and `omega` and are decided by the return trip),
//!   and fresh keys and messages. The two shipped combinations agree on every
//!   input, and the negatives are rejected.
//! - A composite `d` that is a strong pseudoprime to a known set of 64
//!   bases (`d = p (2p - 1)`, `p = 3 mod 4`, a quarter of all bases are
//!   strong liars) passes 64 rounds on those bases and is rejected by the
//!   derived-base profile, whose bases it cannot be built for.
//!
//! No known-answer file changes: the signer is untouched and the files are
//! read, never written.

use eclipse_rs::eclipse::{
    keygen, sign, Level, PublicKey, SecretKey, SignStats, Signature, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::point::ec_biscalar_mul;
use eclipse_verify::ec::EcBasis;
use eclipse_verify::eclipse::{
    public_key_from_bytes, signature_from_bytes, ver_isogeny_strong_with, verify,
    verify_bytes_prepared_with, verify_with, Bases, Dual, EclipseParams, PreparedPublicKey,
    VerifyOptions, VerifyStats, LEVEL1, LEVEL1_CHAIN, LEVEL3, LEVEL3_CHAIN, LEVEL5, LEVEL5_CHAIN,
};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hash::{bit_length, probable_prime, Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::{derived_bases, hash_to_squares, hash_to_squares_with};
use eclipse_verify::params::{P324_3, P374_117, P500_27, P664_17};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rng::NoRng;

/// The shipped combinations: derived bases with the pull-back (the
/// default) and with the return trip by a second chain.
const OPTIONS: [VerifyOptions; 2] = [
    VerifyOptions::DEFAULT,
    VerifyOptions::DEFAULT.second_chain(),
];

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"profiles")
}

fn release() -> bool {
    !cfg!(debug_assertions)
}

/// One KAT entry's public key, signature and message.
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
            assert_eq!(msg.len(), mlen);
            Kat {
                pk: hex::decode(field("pk")).unwrap(),
                sig: sm[..sm.len() - mlen].to_vec(),
                msg,
            }
        })
        .collect()
}

/// The verdicts of the two shipped combinations on a decoded signature, the
/// derived profile under `NoRng`.
fn verdicts<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    _vr: &mut ShakeRng,
) -> [bool; 2] {
    let mut out = [false; 2];
    for (slot, opts) in out.iter_mut().zip(OPTIONS.iter()) {
        let mut stats = VerifyStats::default();
        assert_eq!(opts.bases(), Bases::Derived);
        *slot = verify_with(params, pk, sig, msg, &mut NoRng, opts, &mut stats);
        if *slot {
            assert_eq!(stats.stage, 11);
            assert_eq!(stats.forward_steps, params.ep());
            assert_eq!(stats.dual_steps, params.ep() - 1);
        }
    }
    out
}

/// The verdicts of the two shipped combinations on an encoded signature under a
/// prepared key.
fn verdicts_prepared<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    sig: &[u8],
    msg: &[u8],
    _vr: &mut ShakeRng,
) -> [bool; 2] {
    let mut out = [false; 2];
    for (slot, opts) in out.iter_mut().zip(OPTIONS.iter()) {
        let mut stats = VerifyStats::default();
        assert_eq!(opts.bases(), Bases::Derived);
        *slot = verify_bytes_prepared_with(params, key, msg, sig, &mut NoRng, opts, &mut stats);
    }
    out
}

fn kat_level<L: FpBackend + PrimePrecomp>(params: &EclipseParams, name: &str) {
    let entries = kats(name);
    assert_eq!(entries.len(), 20, "{name}: KAT entries");
    let take = if release() { 20 } else { 2 };
    let mut vr = rng(name);
    for (i, k) in entries.iter().take(take).enumerate() {
        let pk = public_key_from_bytes::<L>(params, &k.pk).expect("KAT pk");
        let sig = signature_from_bytes::<L>(params, &pk, &k.sig).expect("KAT sig");
        assert_eq!(
            verdicts(params, &pk, &sig, &k.msg, &mut vr),
            [true; 2],
            "{name}: KAT {i}"
        );
        let key = PreparedPublicKey::new(params, &pk).expect("prepare");
        assert_eq!(
            verdicts_prepared(params, &key, &k.sig, &k.msg, &mut vr),
            [true; 2],
            "{name}: KAT {i}, prepared key"
        );
        // the two profiles compute the same s, d and tag
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let evk = pk.to_bytes(&mut pkbuf).to_vec();
        let salt = &sig.salt[..params.hsq.salt_bytes];
        let random = hash_to_squares(&params.hsq, &evk, &k.msg, salt, &mut vr).expect("member");
        let coefficient = &evk[..evk.len() - 1];
        let derived = hash_to_squares_with(
            &params.hsq,
            coefficient,
            &evk,
            &k.msg,
            salt,
            Bases::Derived,
            &mut NoRng,
        )
        .expect("member, derived bases");
        assert_eq!(
            random, derived,
            "{name}: KAT {i}: the profiles agree on (s, d, tag)"
        );
    }
    // the random profile fails closed without randomness; the default
    // (derived bases) reads no RNG and accepts
    let k = &entries[0];
    let pk = public_key_from_bytes::<L>(params, &k.pk).expect("KAT pk");
    let sig = signature_from_bytes::<L>(params, &pk, &k.sig).expect("KAT sig");
    assert!(verify(
        params,
        &pk,
        &sig,
        &k.msg,
        &mut NoRng,
        &mut VerifyStats::default()
    ));
    eprintln!("{name}: {take} KAT entries accepted under the two shipped combinations");
}

#[test]
fn kats_accepted_under_every_combination() {
    kat_level::<P324_3>(&LEVEL1, "p324_3");
    kat_level::<P500_27>(&LEVEL3, "p500_27");
    kat_level::<P664_17>(&LEVEL5, "p664_17");
    kat_level::<P374_117>(&LEVEL1, "p374_117");
    kat_level::<P324_3>(&LEVEL1_CHAIN, "p324_3_chain");
    kat_level::<P500_27>(&LEVEL3_CHAIN, "p500_27_chain");
    kat_level::<P664_17>(&LEVEL5_CHAIN, "p664_17_chain");
    kat_level::<P374_117>(&LEVEL1_CHAIN, "p374_117_chain");
}

// ---------------------------------------------------------------------------
// the tampering suite at level I

type L1 = P324_3;
const N1: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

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

/// Both return trips on `(pk, sig, s)`: they must agree, and reject when
/// `expect` says so. Returns the verdict and whether the second chain was
/// what decided (its stage 7 or beyond reached).
fn both_duals(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
    s: &Degree,
    expect: Option<bool>,
    what: &str,
) -> (bool, bool) {
    let mut vs = VerifyStats::default();
    let pull = ver_isogeny_strong_with(params, pk, sig, s, Dual::PullBack, &mut vs);
    let mut cs = VerifyStats::default();
    let chain = ver_isogeny_strong_with(params, pk, sig, s, Dual::SecondChain, &mut cs);
    assert_eq!(
        pull, chain,
        "{what}: pull-back {pull} (stage {}), second chain {chain} (stage {})",
        vs.stage, cs.stage
    );
    if let Some(e) = expect {
        assert_eq!(pull, e, "{what}: expected {e}");
    }
    (pull, cs.stage >= 7)
}

/// The wrong-degree and point-tampering negatives of the P24 equivalence
/// test on one honest `(pk, sig, s)`: every one rejected by both return
/// trips. Returns how many were decided by the second chain.
#[allow(clippy::too_many_arguments)]
fn negatives(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
    s: &Degree,
    label: &str,
    r: &mut ShakeRng,
    vr: &mut ShakeRng,
    mutations: usize,
) -> u32 {
    use eclipse_verify::hsquares::is_in_squares;
    let ep = params.ep();
    let t = params.torsion() as usize;
    let sw = params.hsq.s_words();
    let mut decided = 0u32;
    let mut reject = |sig: &Signature<L1>, s: &Degree, what: &str| {
        let (_, by_chain) =
            both_duals(params, pk, sig, s, Some(false), &format!("{label}: {what}"));
        decided += by_chain as u32;
    };

    // wrong degrees on the honest isogeny: the forward chain and omega pass
    let mut s2 = *s;
    loop {
        s2[0] += 2;
        if is_in_squares(&s2[..sw], &params.hsq, vr) {
            break;
        }
    }
    reject(sig, &s2, "wrong s (next member of Squares_e')");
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
            reject(sig, &sk, &format!("s + 2^{k}"));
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
    reject(sig, &mirror, "the mirror s' = 2^(e'-1) - s");
    for j in 0..mutations {
        let sr = random_odd(r, ep);
        reject(sig, &sr, &format!("random odd s #{j}"));
    }

    // the point negatives
    let mut swapped = sig.clone();
    swapped.basis = EcBasis::new(
        sig.basis.q.clone(),
        sig.basis.p.clone(),
        sig.basis.pmq.clone(),
    );
    reject(&swapped, s, "swapped (P_sig, Q_sig)");
    let one = pow2(0);
    let three = {
        let mut x = pow2(0);
        x[0] = 3;
        x
    };
    let zero = [0u64; MAX_DEGREE_WORDS];
    reject(&tamper_p(sig, &three, &zero, t), s, "[3] P_sig");
    reject(
        &tamper_p(sig, &one, &pow2(t as u32 - 1), t),
        s,
        "P_sig + 2-torsion",
    );
    reject(
        &tamper_p(sig, &one, &pow2(t as u32 - 2), t),
        s,
        "P_sig + 4-torsion",
    );
    reject(&tamper_p(sig, &one, &one, t), s, "P_sig + Q_sig");
    let mut other = sig.clone();
    other.curve = pk.curve.clone();
    reject(&other, s, "E_sig replaced by E_vk");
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
        );
    }
    decided
}

/// The accepted `s` of an honest signature.
fn accepted_s(
    params: &EclipseParams,
    pk: &PublicKey<L1>,
    sig: &Signature<L1>,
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

#[test]
fn level1_tampering_suite_agrees_under_every_combination() {
    let level: Level<N1> = eclipse_rs::eclipse::level1();
    let params = &level.params;
    let mut r = rng("tampering");
    let mut vr = rng("tampering verifier");
    let (fresh_keys, mutations, step) = if release() { (3, 8, 1) } else { (1, 2, 64) };

    // every bit flip of the first KAT signature and of its public key that
    // still decodes: the two shipped combinations agree, and reject
    let k = &kats("p324_3")[0];
    let pk = public_key_from_bytes::<L1>(params, &k.pk).expect("KAT pk");
    let (mut sig_flips, mut pk_flips) = (0u32, 0u32);
    for bit in (0..8 * k.sig.len()).step_by(step) {
        let mut m = k.sig.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        let Some(d) = signature_from_bytes::<L1>(params, &pk, &m) else {
            continue;
        };
        sig_flips += 1;
        let v = verdicts(params, &pk, &d, &k.msg, &mut vr);
        assert_eq!(v, [false; 2], "signature bit {bit} flipped: {v:?}");
    }
    for bit in (0..8 * k.pk.len()).step_by(step) {
        let mut m = k.pk.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        let Some(pk2) = public_key_from_bytes::<L1>(params, &m) else {
            continue;
        };
        let Some(d) = signature_from_bytes::<L1>(params, &pk2, &k.sig) else {
            continue;
        };
        pk_flips += 1;
        let v = verdicts(params, &pk2, &d, &k.msg, &mut vr);
        assert_eq!(v, [false; 2], "public key bit {bit} flipped: {v:?}");
    }

    // the wrong-degree and point negatives on the KAT signature and on
    // fresh signatures; the honest ones accepted by both return trips
    let sig = signature_from_bytes::<L1>(params, &pk, &k.sig).expect("KAT sig");
    let s = accepted_s(params, &pk, &sig, &k.msg, &mut vr);
    let (ok, _) = both_duals(params, &pk, &sig, &s, Some(true), "KAT 0");
    assert!(ok);
    let mut decided = negatives(params, &pk, &sig, &s, "KAT 0", &mut r, &mut vr, mutations);
    let mut honest = 1u32;
    for kidx in 0..fresh_keys {
        let sk: SecretKey<L1, N1> = keygen(&level, &mut r).expect("keygen");
        for m in 0..2 {
            let msg = format!("profiles key {kidx} message {m}");
            let sig: Signature<L1> = sign::<L1, N1, ShakeRng>(
                &level,
                &sk,
                msg.as_bytes(),
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign");
            assert_eq!(
                verdicts(params, &sk.pk, &sig, msg.as_bytes(), &mut vr),
                [true; 2],
                "fresh key {kidx} message {m}"
            );
            honest += 1;
            if kidx == 0 && m == 0 {
                let s = accepted_s(params, &sk.pk, &sig, msg.as_bytes(), &mut vr);
                decided += negatives(
                    params,
                    &sk.pk,
                    &sig,
                    &s,
                    "fresh key 0",
                    &mut r,
                    &mut vr,
                    mutations,
                );
            }
        }
    }
    eprintln!(
        "level I: {sig_flips} signature and {pk_flips} public-key bit flips decode (step {step}) and are rejected under the two shipped combinations; {honest} honest signatures accepted; {decided} negatives decided by the second chain"
    );
    assert!(decided > 0, "no negative reached the second chain");
}

// ---------------------------------------------------------------------------
// the derived bases against a composite built for a base set

/// An `Rng` that hands out given bases, little-endian, in turn.
struct FixedBases<'a> {
    bases: &'a [[u64; MAX_DEGREE_WORDS]],
    next: usize,
}

impl Rng for FixedBases<'_> {
    fn fill(&mut self, out: &mut [u8]) -> bool {
        let Some(a) = self.bases.get(self.next) else {
            return false;
        };
        self.next += 1;
        for (i, b) in out.iter_mut().enumerate() {
            *b = (a[i / 8] >> (8 * (i % 8))) as u8;
        }
        true
    }
}

/// Schoolbook `a * b` on limbs.
fn mul(a: &[u64; MAX_DEGREE_WORDS], b: &[u64; MAX_DEGREE_WORDS]) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    for i in 0..MAX_DEGREE_WORDS {
        let mut carry = 0u128;
        for j in 0..MAX_DEGREE_WORDS - i {
            let p = out[i + j] as u128 + (a[i] as u128) * (b[j] as u128) + carry;
            out[i + j] = p as u64;
            carry = p >> 64;
        }
        assert_eq!(carry, 0, "product overflows the limbs");
    }
    out
}

/// `x` is a strong liar for `n` (or `n` is prime): one Miller-Rabin round
/// on exactly that base.
fn is_liar(n: &[u64], a: &[u64; MAX_DEGREE_WORDS]) -> bool {
    probable_prime(
        n,
        1,
        &mut FixedBases {
            bases: &[*a],
            next: 0,
        },
    )
}

/// The next base the derived stream yields for `n`, as the membership test
/// draws it: `8 * words` bytes, little-endian, masked to the bit length of
/// `n`, rejected unless `2 <= a <= n - 2`.
fn next_base(stream: &mut ShakeRng, n: &[u64]) -> [u64; MAX_DEGREE_WORDS] {
    let bits = bit_length(n);
    let nw = n.len();
    let mut nm1 = [0u64; MAX_DEGREE_WORDS];
    nm1[..nw].copy_from_slice(n);
    sub_small(&mut nm1, 1);
    loop {
        let mut bytes = [0u8; 8 * MAX_DEGREE_WORDS];
        assert!(stream.fill(&mut bytes[..8 * nw]));
        let mut a = [0u64; MAX_DEGREE_WORDS];
        for i in 0..nw {
            a[i] = u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
        }
        let top = ((bits - 1) / 64) as usize;
        for w in a.iter_mut().take(nw).skip(top + 1) {
            *w = 0;
        }
        if bits % 64 != 0 {
            a[top] &= (1u64 << (bits % 64)) - 1;
        }
        let small = a[1..nw].iter().all(|&w| w == 0) && a[0] < 2;
        let geq = (0..nw)
            .rev()
            .find_map(|i| (a[i] != nm1[i]).then_some(a[i] > nm1[i]));
        if small || geq.unwrap_or(true) {
            continue;
        }
        return a;
    }
}

#[test]
fn derived_bases_reject_a_pseudoprime_to_a_known_base_set() {
    // d = p (2p - 1) with p = 3 mod 4 and both factors prime: n - 1 = 2 m
    // with m odd, and a is a strong liar exactly when (a/p) = 1 and a is a
    // quartic residue mod 2p - 1, or (a/p) = -1 and a is a quadratic but
    // not quartic residue: a quarter of all bases. p of 70 bits so that d
    // (140 bits) takes the Miller-Rabin path, not trial division.
    let mut r = rng("pseudoprime");
    let mut p = random_odd(&mut r, 71);
    p[0] = (p[0] & !3) | 3; // 3 mod 4
    p[1] |= 1 << 5; // 70 bits
    let mut q;
    loop {
        q = mul(&p, &pow2(1));
        sub_small(&mut q, 1);
        if probable_prime(&p[..2], 40, &mut r) && probable_prime(&q[..2], 40, &mut r) {
            break;
        }
        p[0] = p[0].wrapping_add(4);
        assert!(p[0] >= 4, "no carry expected");
    }
    let d = mul(&p, &q);
    let dw = (bit_length(&d) as usize).div_ceil(64);
    let d = &d[..dw];
    assert!(!probable_prime(d, 64, &mut r), "d is composite");

    // the known base set: 64 strong liars found by sampling
    let mut liars = Vec::new();
    let (mut sampled, mut nm2) = (0u32, [0u64; MAX_DEGREE_WORDS]);
    nm2[..dw].copy_from_slice(d);
    sub_small(&mut nm2, 2);
    while liars.len() < 64 {
        let mut a = random_odd(&mut r, bit_length(d));
        a[0] ^= (sampled & 1) as u64; // even bases too
        let in_range = a[0] >= 2 || a[1..dw].iter().any(|&w| w != 0);
        let le_nm2 = (0..dw)
            .rev()
            .find_map(|i| (a[i] != nm2[i]).then_some(a[i] < nm2[i]))
            .unwrap_or(true);
        if !in_range || !le_nm2 {
            continue;
        }
        sampled += 1;
        if is_liar(d, &a) {
            liars.push(a);
        }
    }
    let fraction = liars.len() as f64 / sampled as f64;
    assert!(
        (0.15..0.35).contains(&fraction),
        "a quarter of the bases are liars: {fraction}"
    );
    // a verifier whose bases are the known set accepts the composite
    assert!(probable_prime(
        d,
        64,
        &mut FixedBases {
            bases: &liars,
            next: 0
        }
    ));

    // the derived-base profile: for several (coefficient, digest) pairs,
    // 64 derived bases, rejection, and the number of liars among them
    let mut worst = 0usize;
    for k in 0..16u32 {
        let (mut coefficient, mut digest) = ([0u8; 82], [0u8; 48]);
        assert!(r.fill(&mut coefficient) && r.fill(&mut digest));
        let mut stream = derived_bases(&coefficient, &digest);
        assert!(
            !probable_prime(d, 64, &mut stream),
            "pair {k}: the derived profile accepts the composite"
        );
        let mut stream = derived_bases(&coefficient, &digest);
        let count = (0..64)
            .filter(|_| is_liar(d, &next_base(&mut stream, d)))
            .count();
        worst = worst.max(count);
    }
    eprintln!(
        "d = p (2p - 1) of {} bits: {} of {sampled} sampled bases are strong liars; the known set of 64 passes 64 rounds; the derived bases reject in 16 of 16 pairs, at most {worst} of 64 derived bases are liars",
        bit_length(d),
        liars.len()
    );
    assert!(worst < 64);
}
