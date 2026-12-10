//! The README's example of the randomisable keys, kept compiling: one MIKE
//! key pair at the shared level-I prime used as an ECLIPSE key, then
//! `RandPK` / `RandSK` / `VerKey`, child keys, a Taproot-style commitment
//! and a silent payment on it (ePrint 2026/2312, Sections 9 and 10).
//!
//!     cargo run --example one_key

use eclipse_rs::eclipse::{Level1Key, PublicKey, MAX_PUBLICKEY_BYTES};
use eclipse_rs::mp::ShakeRng;
use eclipse_verify::hd;
use eclipse_verify::params::Level1;
use mike_rs::mike::MIKE_P324_3;

fn bytes(pk: &PublicKey<Level1>) -> Vec<u8> {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    pk.to_bytes(&mut buf).to_vec()
}

fn main() {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).expect("OS entropy");
    let mut rng = ShakeRng::new(&seed, b"ver"); // the verifier's Miller-Rabin bases

    // One key: a MIKE key pair at 3 * 2^324 - 1 is an ECLIPSE key pair.
    // Seeded here so the run is reproducible.
    let (mike_pk, mike_sk) = MIKE_P324_3.keygen_seeded(&[7u8; 48]).unwrap();
    let pk = PublicKey::<Level1>::from_mike_bytes(&mike_pk.encode()).unwrap();
    let sk = Level1Key::from_mike_secret(&mike_sk.encode()).unwrap();
    assert_eq!(bytes(sk.public_key()), bytes(&pk));

    // RandPK from public data, RandSK by the signer, VerKey on the pair.
    let rho = b"any public bytes";
    let child_pk = pk.randomise(rho).unwrap();
    let child_sk = sk.randomise(rho).unwrap();
    assert!(child_sk.ver_key(&child_pk, &mut rng));

    // The child is an ordinary key: it signs, and only it verifies.
    let sig = child_sk.sign(b"hello world").unwrap();
    assert!(child_pk.verify(b"hello world", &sig, &mut rng));
    assert!(!pk.verify(b"hello world", &sig, &mut rng));

    // Child keys: unhardened from the public key, hardened from the secret key.
    let unhardened_pk = hd::derive_child_unhardened(&pk, 7).unwrap();
    let unhardened_sk = sk.derive_child_unhardened(7).unwrap();
    assert_eq!(bytes(unhardened_sk.public_key()), bytes(&unhardened_pk));
    let (hardened_sk, hardened_pk) = sk.derive_child_hardened(7).unwrap();
    assert_eq!(bytes(hardened_sk.public_key()), bytes(&hardened_pk));

    // Taproot-style commitment to a script root: key path and script path.
    let root = [0x5c; 32];
    let output_pk = hd::tweak_public_key(&pk, &root).unwrap();
    let output_sk = sk.tweak(&root).unwrap();
    assert_eq!(bytes(output_sk.public_key()), bytes(&output_pk));
    assert!(hd::verify_commitment(&output_pk, &pk, &root));

    // Silent payment: a MIKE shared secret picks the output key, and only
    // the recipient can spend it.
    let (sender_pk, sender_sk) = MIKE_P324_3.keygen_seeded(&[8u8; 48]).unwrap();
    let shared = sender_sk.shared_secret(&mike_pk).unwrap();
    let paid_pk = hd::silent_payment_output(&pk, &shared, 0).unwrap();
    let shared = mike_sk.shared_secret(&sender_pk).unwrap();
    let spend_sk = sk.silent_payment_spend(&shared, 0).unwrap();
    assert_eq!(bytes(spend_sk.public_key()), bytes(&paid_pk));

    println!("ok: one MIKE key signs, derives children, commits and receives a silent payment");
}
