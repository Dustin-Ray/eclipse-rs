//! The signer's derived-base test (SECENG-2341, option B'): after its
//! screening rounds accept a candidate, `sample_salt_and_squares` runs the
//! verifier's own derived-base membership test on it and draws a fresh
//! salt if that test rejects. Two checks:
//!
//! - Every signature the suite signs (the eight known-answer files
//!   re-signed from their secret keys, fresh keys and messages at the
//!   three levels, deterministic and randomised salts) passes the
//!   verifier's derived-base test on its salt, under `NoRng`, with the
//!   same `(s, d, tag)` as the random-base test, and verifies under the
//!   default profile.
//! - The signer's output on the known-answer inputs is byte-identical to
//!   the committed files: re-signing each entry from its `sk` and `msg`
//!   gives its `sm`. The files are read, never written.

use eclipse_rs::eclipse::{
    keygen, secret_key_from_bytes, sign, Level, SecretKey, SignStats, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::{
    public_key_from_bytes, signature_from_bytes, signature_to_bytes, verify, Bases, EclipseParams,
    PublicKey, Signature, VerifyStats,
};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hsquares::{
    hash_to_candidate, hash_to_squares, hash_to_squares_with, is_in_squares_with,
    sample_salt_and_squares, LEVEL1, LEVEL3, LEVEL5,
};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rng::NoRng;

fn release() -> bool {
    !cfg!(debug_assertions)
}

struct Kat {
    msg: Vec<u8>,
    pk: Vec<u8>,
    sk: Vec<u8>,
    sm: Vec<u8>,
}

fn kats(name: &str) -> Vec<Kat> {
    let path = format!(
        "{}/tests/kat/ECLIPSE_{name}.rsp",
        env!("CARGO_MANIFEST_DIR")
    );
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
            let msg = hex::decode(field("msg")).unwrap();
            assert_eq!(msg.len(), mlen);
            Kat {
                msg,
                pk: hex::decode(field("pk")).unwrap(),
                sk: hex::decode(field("sk")).unwrap(),
                sm: hex::decode(field("sm")).unwrap(),
            }
        })
        .collect()
}

/// The verifier's derived-base test on a signature's salt: accepted under
/// `NoRng`, the same `(s, d, tag)` as the random-base test, the tag the
/// signature's, and the default profile accepts the signature.
fn derived_accepts<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    what: &str,
) {
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let coefficient = &evk[..evk.len() - 1];
    let salt = &sig.salt[..params.hsq.salt_bytes];
    let derived = hash_to_squares_with(
        &params.hsq,
        coefficient,
        &evk,
        msg,
        salt,
        Bases::Derived,
        &mut NoRng,
    )
    .unwrap_or_else(|| panic!("{what}: the derived-base test rejects the signer's salt"));
    let mut vr = ShakeRng::new(what.as_bytes(), b"signer-derived");
    let random = hash_to_squares(&params.hsq, &evk, msg, salt, &mut vr)
        .unwrap_or_else(|| panic!("{what}: the random-base test rejects the signer's salt"));
    assert_eq!(
        derived, random,
        "{what}: the two tests give the same (s, d, tag)"
    );
    assert_eq!(derived.2, sig.tag, "{what}: the tag is the signature's");
    assert!(
        verify(
            params,
            pk,
            sig,
            msg,
            &mut NoRng,
            &mut VerifyStats::default()
        ),
        "{what}: the default profile verifies"
    );
}

/// The known-answer entries of one file: re-signed from `sk`, the bytes
/// equal `sm`, and the derived-base test accepts each.
fn kat_file<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, name: &str) {
    eclipse_substrate_check::arithmetic_from_env();
    let params = &level.params;
    let entries = kats(name);
    assert_eq!(entries.len(), 20, "{name}: KAT entries");
    let take = if release() { 20 } else { 2 };
    for (i, k) in entries.iter().take(take).enumerate() {
        let what = format!("{name} count {i}");
        let sk = secret_key_from_bytes::<L, N>(level, &k.sk).expect("sk decode");
        let sig = sign::<L, N, ShakeRng>(
            level,
            &sk,
            &k.msg,
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .expect("sign");
        let mut sbuf = [0u8; MAX_SIGNATURE_BYTES];
        let sn = signature_to_bytes(params, &sig, &mut sbuf).expect("encode");
        let mut sm = sbuf[..sn].to_vec();
        sm.extend_from_slice(&k.msg);
        assert_eq!(sm, k.sm, "{what}: the signer's bytes are the committed sm");
        let pk = public_key_from_bytes::<L>(params, &k.pk).expect("pk");
        let dec = signature_from_bytes::<L>(params, &pk, &k.sm[..sn]).expect("sig");
        derived_accepts(params, &pk, &dec, &k.msg, &what);
    }
}

/// Fresh keys and messages at one level, deterministic and randomised.
fn fresh<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, name: &str) {
    eclipse_substrate_check::arithmetic_from_env();
    let params = &level.params;
    let keys = if release() { 3 } else { 1 };
    let msgs = if release() { 4 } else { 1 };
    for ki in 0..keys {
        let mut kr = ShakeRng::new(format!("{name}-key-{ki}").as_bytes(), b"signer-derived");
        let sk: SecretKey<L, N> = keygen(level, &mut kr).expect("keygen");
        for mi in 0..msgs {
            let msg = format!("{name} key {ki} message {mi}").into_bytes();
            let what = format!("{name} key {ki} msg {mi}");
            let sig = sign::<L, N, ShakeRng>(
                level,
                &sk,
                &msg,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign");
            derived_accepts(params, &sk.pk, &sig, &msg, &format!("{what} deterministic"));
            let mut er = ShakeRng::new(what.as_bytes(), b"entropy");
            let sig = sign::<L, N, ShakeRng>(
                level,
                &sk,
                &msg,
                SaltMode::Randomized(&mut er),
                &mut SignStats::default(),
            )
            .expect("sign");
            derived_accepts(params, &sk.pk, &sig, &msg, &format!("{what} randomised"));
        }
    }
}

/// The sampler alone, on an arbitrary key byte string: every salt it
/// returns passes the derived-base test under `NoRng` with the same `d`,
/// and a replay of the screening loop alone (salt, candidate, `mr_rounds`
/// random-base rounds from the same stream) returns the same salt after
/// the same number of candidates: the derived test accepted the first
/// candidate the screening accepted on every draw.
#[test]
fn sampler_output_passes_derived_test() {
    let draws = if release() { 64 } else { 4 };
    for (name, p) in [("I", &LEVEL1), ("III", &LEVEL3), ("V", &LEVEL5)] {
        let evk = format!("evk-level-{name}").into_bytes();
        let coefficient = &evk[..evk.len() - 1];
        let mut r = ShakeRng::new(name.as_bytes(), b"sampler");
        let mut replay = ShakeRng::new(name.as_bytes(), b"sampler");
        let mut salt = vec![0u8; p.salt_bytes];
        let mut salt2 = vec![0u8; p.salt_bytes];
        for i in 0..draws {
            let msg = format!("level {name} draw {i}").into_bytes();
            let (s, d, tag, attempts) =
                sample_salt_and_squares(p, &evk, &msg, &mut salt, &mut r).expect("sample");
            let mut n = 0u32;
            loop {
                assert!(replay.fill(&mut salt2));
                n += 1;
                let (c, _) = hash_to_candidate(p, &evk, &msg, &salt2);
                if is_in_squares_with(&c[..p.s_words()], p, p.mr_rounds, &mut replay) {
                    break;
                }
            }
            assert_eq!(
                (n, &salt2),
                (attempts, &salt),
                "level {name} draw {i}: screening replay"
            );
            let got = hash_to_squares_with(
                p,
                coefficient,
                &evk,
                &msg,
                &salt,
                Bases::Derived,
                &mut NoRng,
            )
            .unwrap_or_else(|| panic!("level {name} draw {i}: derived test rejects"));
            assert_eq!(got, (s, d, tag), "level {name} draw {i}");
        }
    }
}

/// A salt buffer of the wrong length is still refused before any work.
#[test]
fn wrong_salt_length_refused() {
    let mut r = ShakeRng::new(b"len", b"sampler");
    let mut salt = vec![0u8; LEVEL1.salt_bytes + 1];
    assert!(sample_salt_and_squares(&LEVEL1, b"evk", b"msg", &mut salt, &mut r).is_none());
}

macro_rules! level_tests {
    ($modname:ident, $level:ident, $prime:ident, $precomp:ident, $file:literal) => {
        mod $modname {
            type P = eclipse_verify::params::$prime;
            const N: usize = eclipse_rs::precomp::$precomp::IBZ_NLIMBS;
            #[test]
            fn kat_resigned_and_derived() {
                super::kat_file::<P, N>(&eclipse_rs::eclipse::$level(), $file);
            }
            #[test]
            fn fresh_keys_derived() {
                super::fresh::<P, N>(&eclipse_rs::eclipse::$level(), $file);
            }
        }
    };
}

level_tests!(p324_3, level1, P324_3, p324_3, "p324_3");
level_tests!(p500_27, level3, P500_27, p500_27, "p500_27");
level_tests!(p664_17, level5, P664_17, p664_17, "p664_17");
level_tests!(p374_117, mike_rigorous_l1, P374_117, p374_117, "p374_117");
level_tests!(p324_3_chain, level1_chain, P324_3, p324_3, "p324_3_chain");
level_tests!(
    p500_27_chain,
    level3_chain,
    P500_27,
    p500_27,
    "p500_27_chain"
);
level_tests!(
    p664_17_chain,
    level5_chain,
    P664_17,
    p664_17,
    "p664_17_chain"
);
level_tests!(
    p374_117_chain,
    mike_rigorous_l1_chain,
    P374_117,
    p374_117,
    "p374_117_chain"
);
