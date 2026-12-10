//! The README's quick start, kept compiling: key generation, signing and
//! verification of ECLIPSE at level I, through the wire format, with the
//! level as a type.
//!
//!     cargo run --example quickstart

use eclipse_rs::eclipse::{Level1Key, Level3Key, PublicKey, Signature, MAX_PUBLICKEY_BYTES};
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::params::Level1;

/// 32 bytes of OS entropy for the SHAKE256 stream.
fn os_entropy() -> [u8; 32] {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).expect("OS entropy");
    seed
}

fn main() {
    // The SHAKE256 stream is seeded from OS entropy; the crates are no_std
    // and take any `Rng`. The verifier draws its Miller-Rabin bases from it,
    // which the round count assumes (ePrint 2026/2312, Section 5).
    let mut rng = ShakeRng::new(&os_entropy(), b"key");

    // generate, sign, verify
    let sk = Level1Key::generate(&mut rng).expect("keygen");
    let sig = sk.sign(b"hello world").expect("sign"); // deterministic in (sk, msg)
    assert!(sk.public_key().verify(b"hello world", &sig, &mut rng));
    assert!(!sk.public_key().verify(b"hello world?", &sig, &mut rng));

    // the wire: 83-byte public key, 206-byte signature, strict decoders
    let mut pk_buf = [0u8; MAX_PUBLICKEY_BYTES];
    let pk_bytes = sk.public_key().to_bytes(&mut pk_buf);
    let mut sig_buf = [0u8; MAX_SIGNATURE_BYTES];
    let sig_bytes = sig.to_bytes(&mut sig_buf).expect("encode");
    assert_eq!((pk_bytes.len(), sig_bytes.len()), (83, 206));
    let pk = PublicKey::<Level1>::from_bytes(pk_bytes).expect("pk");
    let sig = Signature::<Level1>::from_bytes(&pk, sig_bytes).expect("sig");
    assert!(pk.verify(b"hello world", &sig, &mut rng));

    // a verifier that sees many signatures under one key prepares it once
    let prepared = pk.prepare().expect("prepare");
    assert!(prepared.verify_bytes(b"hello world", sig_bytes, &mut rng));

    // levels III and V are a type parameter
    let sk3 = Level3Key::generate(&mut rng).expect("keygen");
    let sig3 = sk3.sign(b"hello world").expect("sign");
    assert!(sk3.public_key().verify(b"hello world", &sig3, &mut rng));

    println!("ok: pk {} B, sig {} B", pk_bytes.len(), sig_bytes.len());
}
