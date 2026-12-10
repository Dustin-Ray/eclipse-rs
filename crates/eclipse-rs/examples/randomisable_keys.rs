//! The randomisable keys without MIKE: `RandPK` from public
//! data, `RandSK` on the signer's side, `VerKey` on the pair, and a
//! signature under the derived key that verifies there and nowhere else
//! (ePrint 2026/2312, Section 9).
//!
//!     cargo run --example randomisable_keys

use eclipse_rs::eclipse::Level1Key;
use eclipse_rs::mp::ShakeRng;

/// 32 bytes of OS entropy for the SHAKE256 stream.
fn os_entropy() -> [u8; 32] {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).expect("OS entropy");
    seed
}

fn main() {
    let mut rng = ShakeRng::new(&os_entropy(), b"key");
    let sk = Level1Key::generate(&mut rng).expect("keygen");
    let pk = sk.public_key();

    // rho is public: a hierarchical index, or a stealth value the sender publishes
    let rho = b"derivation input, 32 bytes......";

    // anyone derives the child public key from the parent's and rho
    let child_pk = pk.randomise(rho).expect("RandPK");
    // the holder of the secret key derives the matching secret key
    let child_sk = sk.randomise(rho).expect("RandSK");
    // and the pair checks
    assert!(child_sk.ver_key(&child_pk, &mut rng));
    assert!(!sk.ver_key(&child_pk, &mut rng));

    // a signature under the child verifies under the child key and nowhere else
    let sig = child_sk.sign(b"paid to a derived key").expect("sign");
    assert!(child_pk.verify(b"paid to a derived key", &sig, &mut rng));
    assert!(!pk.verify(b"paid to a derived key", &sig, &mut rng));

    // another rho, another key
    let other_pk = pk
        .randomise(b"another derivation input, 32 by.")
        .expect("RandPK");
    assert!(!other_pk.verify(b"paid to a derived key", &sig, &mut rng));
    println!("ok: child key derived on both sides, signature verifies under it only");
}
