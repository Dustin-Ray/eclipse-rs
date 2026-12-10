//! The NIST known-answer tests of the reference (`KAT/*.rsp` of the-sqisign
//! at tag nist-v3, 100 entries per level), reproduced byte for byte: for
//! each entry the AES-256 CTR-DRBG is seeded with the entry's seed, key
//! generation draws its root seed, the encoded keys must match, signing
//! (from the re-decoded secret key, as the KAT generator does) draws its
//! root seed, `sm = sig || msg` must match, and the signature must verify
//! and fail on a modified message.
//!
//! All 100 entries run in release; a debug build runs the first two unless
//! `ECLIPSE_KAT_ENTRIES` says otherwise.

use eclipse_substrate_check::drbg::NistDrbg;
use eclipse_substrate_check::encode::{
    public_key_from_bytes, public_key_to_bytes, secret_key_from_bytes, secret_key_to_bytes,
    signature_from_bytes, signature_to_bytes,
};
use eclipse_substrate_check::{keygen, sign, verify, Params};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;

struct Entry {
    count: usize,
    seed: [u8; 48],
    msg: Vec<u8>,
    pk: Vec<u8>,
    sk: Vec<u8>,
    smlen: usize,
    sm: Vec<u8>,
}

fn parse_rsp(text: &str) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut cur: Option<Entry> = None;
    for line in text.lines() {
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let (k, v) = (k.trim(), v.trim());
        if k == "count" {
            out.extend(cur.take());
            cur = Some(Entry {
                count: v.parse().unwrap(),
                seed: [0u8; 48],
                msg: vec![],
                pk: vec![],
                sk: vec![],
                smlen: 0,
                sm: vec![],
            });
            continue;
        }
        let e = cur.as_mut().expect("count first");
        match k {
            "seed" => e.seed = hex::decode(v).unwrap().try_into().expect("48-byte seed"),
            "msg" => e.msg = hex::decode(v).unwrap(),
            "pk" => e.pk = hex::decode(v).unwrap(),
            "sk" => e.sk = hex::decode(v).unwrap(),
            "smlen" => e.smlen = v.parse().unwrap(),
            "sm" => e.sm = hex::decode(v).unwrap(),
            _ => {}
        }
    }
    out.extend(cur.take());
    out
}

fn entries_to_run() -> usize {
    std::env::var("ECLIPSE_KAT_ENTRIES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(if cfg!(debug_assertions) {
            2
        } else {
            usize::MAX
        })
}

fn run<L: FpBackend + PrimePrecomp, const N: usize>(params: &Params<N>, rsp: &str, name: &str) {
    // the KATs run under both field-kernel paths (`ECLIPSE_FORCE_PORTABLE=1`)
    eclipse_substrate_check::arithmetic_from_env();
    let entries = parse_rsp(rsp);
    assert_eq!(entries.len(), 100, "{name}: KAT entries");
    for e in entries.iter().take(entries_to_run()) {
        let mut drbg = NistDrbg::new(&e.seed);
        let (pk, sk) = keygen::<L, N>(params, &mut drbg).expect("keygen");
        let pk_bytes = public_key_to_bytes(&pk);
        assert_eq!(
            hex::encode(&pk_bytes),
            hex::encode(&e.pk),
            "{name} count {}: pk",
            e.count
        );
        let sk_bytes = secret_key_to_bytes(params, &sk, &pk);
        assert_eq!(
            hex::encode(&sk_bytes),
            hex::encode(&e.sk),
            "{name} count {}: sk",
            e.count
        );
        // the KAT generator signs with the decoded secret key
        let (sk2, pk2) = secret_key_from_bytes::<L, N>(params, &sk_bytes).expect("sk decode");
        let sig = sign::<L, N>(params, &pk2, &sk2, &e.msg, &mut drbg).expect("sign");
        let mut sm = signature_to_bytes(params, &sig);
        sm.extend_from_slice(&e.msg);
        assert_eq!(sm.len(), e.smlen, "{name} count {}: smlen", e.count);
        assert_eq!(
            hex::encode(&sm),
            hex::encode(&e.sm),
            "{name} count {}: sm",
            e.count
        );
        // verification from the encoded values
        let pk3 = public_key_from_bytes::<L, N>(params, &e.pk).expect("pk decode");
        let sig3 =
            signature_from_bytes::<L, N>(params, &e.sm[..params.signature_bytes]).expect("sig");
        assert!(
            verify::<L, N>(params, &pk3, &sig3, &e.msg),
            "{name} count {}: verify",
            e.count
        );
        let mut bad = e.msg.clone();
        match bad.first_mut() {
            Some(b) => *b ^= 1,
            None => bad.push(0),
        }
        assert!(
            !verify::<L, N>(params, &pk3, &sig3, &bad),
            "{name} count {}: modified message accepted",
            e.count
        );
        eprintln!("{name} count {}: ok", e.count);
    }
}

/// The KAT generator derives the entries' seeds from entropy `0..48`.
#[test]
fn drbg_first_seed() {
    let mut entropy = [0u8; 48];
    for (i, b) in entropy.iter_mut().enumerate() {
        *b = i as u8;
    }
    let mut d = NistDrbg::new(&entropy);
    let mut seed = [0u8; 48];
    d.generate(&mut seed);
    assert_eq!(
        hex::encode(seed).to_uppercase(),
        "061550234D158C5EC95595FE04EF7A25767F2E24CC2BC479D09D86DC9ABCFDE7056A8C266F9EF97ED08541DBD2E1FFA1"
    );
    // second draw: the first entry's message (mlen 33)
    let mut msg = vec![0u8; 33];
    d.generate(&mut msg);
    assert_eq!(
        hex::encode(msg).to_uppercase(),
        "D81C4D8D734FCBFBEADE3D3F8A039FAA2A2C9957E835AD55B22E75BF57BB556AC8"
    );
}

macro_rules! kat {
    ($modname:ident, $level:ident, $prime:ident, $file:literal) => {
        mod $modname {
            #[test]
            fn kat() {
                let params = eclipse_substrate_check::params::$level();
                super::run::<eclipse_verify::params::$prime, _>(
                    &params,
                    include_str!($file),
                    stringify!($modname),
                );
            }
        }
    };
}

kat!(
    p324_3,
    level1,
    P324_3,
    "kat/PQCsignKAT_270_SQIsign_p324_3.rsp"
);
kat!(
    p500_27,
    level3,
    P500_27,
    "kat/PQCsignKAT_417_SQIsign_p500_27.rsp"
);
kat!(
    p664_17,
    level5,
    P664_17,
    "kat/PQCsignKAT_549_SQIsign_p664_17.rsp"
);
