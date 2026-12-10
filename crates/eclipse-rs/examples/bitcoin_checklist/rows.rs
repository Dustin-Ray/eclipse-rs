//! The rows of the Bitcoin key-management checklist of
//! conduition.io/cryptography/isogenies-intro ("Rerandomizable Public
//! Keys": Taproot key tweaking, hardened and unhardened child derivation,
//! silent payments) plus signing and key agreement, on one ECLIPSE/MIKE
//! key at the shared level-I prime `3 * 2^324 - 1`. Every row is a
//! composition of existing functions and the thin helpers of
//! `eclipse_verify::hd` / `eclipse_rs::hd`; no new cryptography. Seeds are
//! fixed, so the printed bytes are reproducible. Shared by the example
//! (which prints) and the test (which asserts).
#![allow(dead_code)]

use eclipse_rs::eclipse::{Level1Key, PublicKey, Signature, MAX_PUBLICKEY_BYTES};
use eclipse_rs::hd::hardened_rho;
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::hd::{
    child_rho, derive_child_unhardened, silent_payment_output, silent_payment_rho,
    tweak_public_key, verify_commitment,
};
use eclipse_verify::params::Level1;
use mike_rs::mike::MIKE_P324_3;

/// MIKE's seed for its DRBG (48 bytes); Alice's and Bob's are fixed.
pub const ALICE_SEED: [u8; 48] = [0xa1; 48];
pub const BOB_SEED: [u8; 48] = [0xb0; 48];
/// Size of a secret seed a wallet would store (the MIKE secret is 29 bytes).
pub const SEED_BYTES: usize = 32;

pub type Vk = PublicKey<Level1>;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn pk_bytes(vk: &Vk) -> Vec<u8> {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    vk.to_bytes(&mut buf).to_vec()
}

pub fn rng(label: &[u8]) -> ShakeRng {
    ShakeRng::new(label, b"checklist")
}

/// The verifier's RNG, seeded from OS entropy: the Miller-Rabin bases of
/// the degree test are drawn from it.
pub fn verifier_rng() -> ShakeRng {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).expect("OS entropy");
    ShakeRng::new(&seed, b"mr")
}

pub fn verifies(vk: &Vk, msg: &[u8], sig: &Signature<Level1>) -> bool {
    vk.verify(msg, sig, &mut verifier_rng())
}

/// One party: a MIKE key pair at the shared prime and the ECLIPSE keys it is.
pub struct Party {
    pub mike_pk: Vec<u8>,
    pub mike_sk: Vec<u8>,
    pub vk: Vk,
    pub sk: Level1Key,
}

/// The outcome of a row.
pub enum Row {
    Done(String),
    Skipped(String),
}

impl Row {
    pub fn is_done(&self) -> bool {
        matches!(self, Row::Done(_))
    }
}

fn party(seed: &[u8; 48]) -> Party {
    let (pk, sk) = MIKE_P324_3.keygen_seeded(seed).expect("mike keygen");
    let vk = Vk::from_mike_bytes(&pk.encode()).expect("re-encoding");
    let esk = Level1Key::from_mike_secret(&sk.encode()).expect("derivation");
    Party {
        mike_pk: pk.encode().to_vec(),
        mike_sk: sk.encode().to_vec(),
        vk,
        sk: esk,
    }
}

/// ROW 0: one key. A MIKE key pair at P324_3, re-encoded and derived.
pub fn row0_one_key() -> (Party, Row) {
    let alice = party(&ALICE_SEED);
    assert_eq!(pk_bytes(alice.sk.public_key()), pk_bytes(&alice.vk));
    let pkb = pk_bytes(&alice.vk);
    assert_eq!(pkb.len(), 83);
    let note = format!(
        "pk {} bytes {}..; MIKE pk {} bytes, MIKE secret {} bytes (a {}-byte seed derives it)",
        pkb.len(),
        &hex(&pkb)[..16],
        alice.mike_pk.len(),
        alice.mike_sk.len(),
        SEED_BYTES
    );
    (alice, Row::Done(note))
}

/// ROW 1: sign and verify, then the strong-unforgeability demonstration:
/// the negated matrix (the one representation freedom) and ten bit flips
/// are rejected.
pub fn row1_sign_verify(p: &Party) -> Row {
    let msg = b"checklist row 1";
    let sig = p.sk.sign(msg).expect("sign");
    assert!(verifies(&p.vk, msg, &sig));
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let bytes = sig.to_bytes(&mut buf).expect("encode").to_vec();
    assert_eq!(bytes.len(), 206);
    // the three transmitted coefficients, 25 bytes each after A (82) and the hint (1), negated mod 2^195
    let mut negated = bytes.clone();
    for c in 0..3 {
        let off = 83 + 25 * c;
        let mut v = [0u8; 25];
        v.copy_from_slice(&negated[off..off + 25]);
        let mut borrow = 0i16;
        for (i, b) in v.iter_mut().enumerate() {
            let d = 0i16 - *b as i16 - borrow;
            *b = (d & 0xff) as u8;
            borrow = i16::from(d < 0);
            let _ = i;
        }
        v[24] &= 0x07; // modulo 2^195
        negated[off..off + 25].copy_from_slice(&v);
    }
    assert!(
        Signature::<Level1>::from_bytes(&p.vk, &negated).is_none(),
        "the negated matrix is not the canonical encoding"
    );
    let mut rejected = 0;
    for k in 0..10 {
        let pos = (k * 206 / 10 + 7) % 206;
        let mut t = bytes.clone();
        t[pos] ^= 1 << (k % 8);
        let accepted = Signature::<Level1>::from_bytes(&p.vk, &t)
            .map(|s| verifies(&p.vk, msg, &s))
            .unwrap_or(false);
        assert!(!accepted, "bit flip at {pos} accepted");
        rejected += 1;
    }
    Row::Done(format!(
        "one accepted encoding ({} bytes); negated matrix rejected, {rejected}/10 bit flips rejected",
        bytes.len()
    ))
}

/// ROW 2: unhardened child derivation (BIP32 CKDpub shape) from the public key alone.
pub fn row2_unhardened_child(p: &Party) -> Row {
    let index = 7u32;
    let child_vk = derive_child_unhardened(&p.vk, index).expect("RandPK");
    let child_sk = p.sk.derive_child_unhardened(index).expect("RandSK");
    assert_eq!(pk_bytes(child_sk.public_key()), pk_bytes(&child_vk));
    let msg = b"checklist row 2";
    let sig = child_sk.sign(msg).expect("sign");
    assert!(verifies(&child_vk, msg, &sig));
    assert!(
        !verifies(&p.vk, msg, &sig),
        "the parent key rejects the child's signature"
    );
    let parent_sig = p.sk.sign(msg).expect("sign");
    assert!(
        !verifies(&child_vk, msg, &parent_sig),
        "the child key rejects the parent's signature"
    );
    Row::Done(format!(
        "child {} pk {}.. from the public key and index {index}",
        pk_bytes(&child_vk).len(),
        &hex(&pk_bytes(&child_vk))[..16]
    ))
}

/// ROW 3: hardened child derivation (CKDpriv shape): rho from the secret.
pub fn row3_hardened_child(p: &Party) -> Row {
    let index = 7u32;
    let (child_sk, child_vk) = p.sk.derive_child_hardened(index).expect("hardened");
    assert_eq!(pk_bytes(child_sk.public_key()), pk_bytes(&child_vk));
    let msg = b"checklist row 3";
    let sig = child_sk.sign(msg).expect("sign");
    assert!(verifies(&child_vk, msg, &sig));
    // a party with the public key and the index gets the unhardened child, a different key
    let unhardened = derive_child_unhardened(&p.vk, index).expect("RandPK");
    assert_ne!(pk_bytes(&unhardened), pk_bytes(&child_vk));
    assert_ne!(hardened_rho(&p.sk, index), child_rho(&p.vk, index));
    Row::Done(format!(
        "hardened child pk {}.. differs from the unhardened child of the same index",
        &hex(&pk_bytes(&child_vk))[..16]
    ))
}

/// ROW 4: Taproot-style commitment (BIP341 shape): key path and script path.
pub fn row4_taproot(p: &Party) -> Row {
    let root: [u8; 32] = eclipse_verify::hd::rho(b"script", &[b"OP_TRUE"]);
    let output_vk = tweak_public_key(&p.vk, &root).expect("RandPK");
    let output_sk = p.sk.tweak(&root).expect("RandSK");
    let msg = b"checklist row 4, key path";
    let sig = output_sk.sign(msg).expect("sign");
    assert!(verifies(&output_vk, msg, &sig));
    assert!(
        verify_commitment(&output_vk, &p.vk, &root),
        "script path: the tweak recomputes"
    );
    let other = eclipse_verify::hd::rho(b"script", &[b"OP_FALSE"]);
    assert!(!verify_commitment(&output_vk, &p.vk, &other));
    // No NUMS point exists here: an output cannot disable its key path the
    // way a script-path-only Taproot output does. Stated, not solved.
    Row::Done(format!(
        "output pk {}..; key path signs, script path recomputes the tweak; no NUMS point",
        &hex(&pk_bytes(&output_vk))[..16]
    ))
}

/// ROW 5: silent payments (BIP352 shape) between Alice and Bob.
pub fn row5_silent_payments(alice: &Party) -> Row {
    let bob = party(&BOB_SEED);
    let k = 0u32;
    // sender: the shared secret from Alice's MIKE secret and Bob's MIKE public key
    let (_, a_sk) = MIKE_P324_3.keygen_seeded(&ALICE_SEED).unwrap();
    let (b_pk, b_sk) = MIKE_P324_3.keygen_seeded(&BOB_SEED).unwrap();
    let (a_pk, _) = MIKE_P324_3.keygen_seeded(&ALICE_SEED).unwrap();
    let shared = a_sk.shared_secret(&b_pk).expect("shared secret");
    let output_vk = silent_payment_output(&bob.vk, &shared, k).expect("RandPK");
    // nothing but output_vk goes on the wire
    let wire = pk_bytes(&output_vk);
    // receiver: Bob recomputes from Alice's public input key
    let shared2 = b_sk.shared_secret(&a_pk).expect("shared secret");
    assert_eq!(shared2, shared);
    let output_vk2 = silent_payment_output(&bob.vk, &shared2, k).expect("RandPK");
    assert_eq!(pk_bytes(&output_vk2), wire);
    let output_sk = bob.sk.silent_payment_spend(&shared2, k).expect("RandSK");
    let msg = b"checklist row 5, spend";
    let sig = output_sk.sign(msg).expect("sign");
    assert!(verifies(&output_vk, msg, &sig));
    // an observer with both public keys and neither secret: rho needs the
    // shared secret, which needs a MIKE secret; a guess from public data lands elsewhere
    let guess = eclipse_verify::hd::rho(b"observer", &[&alice.mike_pk, &bob.mike_pk]);
    assert_ne!(
        silent_payment_rho(&guess, k),
        silent_payment_rho(&shared, k)
    );
    let observer_vk = silent_payment_output(&bob.vk, &guess, k).expect("RandPK");
    assert_ne!(pk_bytes(&observer_vk), wire);
    let extra = wire.len() - 83;
    Row::Done(format!(
        "output pk {}..; bytes on the wire beyond the output key: {extra}",
        &hex(&wire)[..16]
    ))
}

/// ROW 6: key agreement alone.
pub fn row6_key_agreement() -> Row {
    let (a_pk, a_sk) = MIKE_P324_3.keygen_seeded(&ALICE_SEED).unwrap();
    let (b_pk, b_sk) = MIKE_P324_3.keygen_seeded(&BOB_SEED).unwrap();
    let ab = a_sk.shared_secret(&b_pk).expect("shared secret");
    let ba = b_sk.shared_secret(&a_pk).expect("shared secret");
    assert_eq!(ab, ba);
    Row::Done(format!(
        "shared secret agrees both ways, {} bytes",
        ab.len()
    ))
}

/// ROW 7: multisig. Not implemented.
pub fn row7_multisig() -> Row {
    Row::Skipped("sequential pushforward signing: toy model pending, see N01".into())
}

pub const NAMES: [&str; 8] = [
    "one key (MIKE key pair re-encoded and derived)",
    "sign and verify, one accepted encoding",
    "unhardened child derivation (BIP32 CKDpub shape)",
    "hardened child derivation (BIP32 CKDpriv shape)",
    "Taproot-style commitment (BIP341 shape)",
    "silent payments (BIP352 shape)",
    "key agreement (MIKE)",
    "multisig",
];

/// All rows, in order, each printed as it runs.
pub fn run_all() -> Vec<Row> {
    let (alice, r0) = row0_one_key();
    let rows = vec![
        r0,
        row1_sign_verify(&alice),
        row2_unhardened_child(&alice),
        row3_hardened_child(&alice),
        row4_taproot(&alice),
        row5_silent_payments(&alice),
        row6_key_agreement(),
        row7_multisig(),
    ];
    for (name, row) in NAMES.iter().zip(rows.iter()) {
        match row {
            Row::Done(note) => println!("{name}: {note}"),
            Row::Skipped(why) => println!("{name}: skipped ({why})"),
        }
    }
    rows
}

/// The checklist as a table: one row per item, its state, the key size and
/// which key was used.
pub fn table(rows: &[Row]) -> String {
    let mut out = String::from("| item | state | key | key size |\n|---|---|---|---|\n");
    for (name, row) in NAMES.iter().zip(rows.iter()) {
        let (state, key) = match row {
            Row::Done(_) => (
                "done",
                "the same 83-byte curve (one MIKE key pair at 3 * 2^324 - 1)",
            ),
            Row::Skipped(why) => ("pending", why.as_str()),
        };
        out.push_str(&format!(
            "| {name} | {state} | {key} | 83 B public key, 206 B signature |\n"
        ));
    }
    out
}
