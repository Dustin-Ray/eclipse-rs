//! The type-driven API (`Level1Key`, `PublicKey<Level1>`, `Signature<Level1>`)
//! against the explicit-parameter functions it wraps: the same bytes come
//! out of both for key generation, signing, the codecs, `RandPK`, `RandSK`
//! and `VerKey`, and the prepared key verifies what the cold one verifies.

use eclipse_rs::eclipse::{
    keygen, level1, rand_sk, sign, ver_key, Level1Key, PublicKey, SecretKey, SignStats, Signature,
    MAX_PUBLICKEY_BYTES, MAX_SECRETKEY_BYTES,
};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::{rand_pk, signature_to_bytes, verify, VerifyStats};
use eclipse_verify::params::Level1;

const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng(label: &[u8]) -> ShakeRng {
    ShakeRng::new(label, b"api")
}

#[test]
fn level_as_type_matches_the_explicit_functions() {
    let level = level1();
    let msg = b"the level is a type";

    // the same key from the same stream
    let sk = Level1Key::generate(&mut rng(b"key")).expect("keygen");
    let sk_ref: SecretKey<Level1, N> = keygen(&level, &mut rng(b"key")).expect("keygen");
    let (mut b1, mut b2) = ([0u8; MAX_SECRETKEY_BYTES], [0u8; MAX_SECRETKEY_BYTES]);
    let skb = sk.to_bytes(&mut b1).to_vec();
    assert_eq!(
        skb,
        sk_ref.to_bytes_torsion(level.params.torsion(), level.fp_bytes, &mut b2)
    );
    assert_eq!(skb.len(), 306);
    let back = Level1Key::from_bytes(&skb).expect("decode");
    assert_eq!(back.to_bytes(&mut b2), &skb[..]);
    assert!(Level1Key::from_bytes(&skb[..305]).is_none());

    // the same signature, deterministic
    let sig = sk.sign(msg).expect("sign");
    let sig_ref = sign::<Level1, N, ShakeRng>(
        &level,
        &sk_ref,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .expect("sign");
    let mut s1 = [0u8; MAX_SIGNATURE_BYTES];
    let mut s2 = [0u8; MAX_SIGNATURE_BYTES];
    let sb = sig.to_bytes(&mut s1).expect("encode").to_vec();
    let n = signature_to_bytes(&level.params, &sig_ref, &mut s2).expect("encode");
    assert_eq!(sb, &s2[..n]);
    assert_eq!(sb.len(), 206);

    // verification through the methods and the function
    let pk = sk.public_key();
    assert!(pk.verify(msg, &sig, &mut rng(b"mr")));
    assert!(!pk.verify(b"another message", &sig, &mut rng(b"mr")));
    assert!(verify(
        &level.params,
        pk,
        &sig,
        msg,
        &mut rng(b"mr"),
        &mut VerifyStats::default()
    ));
    let randomized = sk.sign_randomized(msg, &mut rng(b"salt")).expect("sign");
    assert!(pk.verify(msg, &randomized, &mut rng(b"mr")));
    assert_ne!(randomized.to_bytes(&mut s2).expect("encode"), &sb[..]);

    // the codecs
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkb = pk.to_bytes(&mut pkbuf).to_vec();
    assert_eq!(pkb.len(), 83);
    let pk2 = PublicKey::<Level1>::from_bytes(&pkb).expect("pk");
    let sig2 = Signature::<Level1>::from_bytes(&pk2, &sb).expect("sig");
    assert!(pk2.verify(msg, &sig2, &mut rng(b"mr")));
    assert!(PublicKey::<Level1>::from_bytes(&pkb[..82]).is_none());
    assert!(Signature::<Level1>::from_bytes(&pk2, &sb[..205]).is_none());
    let prepared = pk2.prepare().expect("prepare");
    assert!(prepared.verify_bytes(msg, &sb, &mut rng(b"mr")));
    assert!(!prepared.verify_bytes(b"another message", &sb, &mut rng(b"mr")));

    // RandPK, RandSK, VerKey
    let rho = b"derivation input, 32 bytes......";
    let child_pk = pk.randomise(rho).expect("RandPK");
    let child_pk_ref = rand_pk::<Level1>(&level.params, pk, rho).expect("RandPK");
    let mut c1 = [0u8; MAX_PUBLICKEY_BYTES];
    let mut c2 = [0u8; MAX_PUBLICKEY_BYTES];
    assert_eq!(child_pk.to_bytes(&mut c1), child_pk_ref.to_bytes(&mut c2));
    let child_sk = sk.randomise(rho).expect("RandSK");
    let child_sk_ref = rand_sk::<Level1, N>(&level, &sk_ref, rho).expect("RandSK");
    assert_eq!(
        child_sk.to_bytes(&mut b1),
        child_sk_ref.to_bytes_torsion(level.params.torsion(), level.fp_bytes, &mut b2)
    );
    assert_eq!(
        child_sk.public_key().to_bytes(&mut c2),
        child_pk.to_bytes(&mut c1)
    );
    assert!(child_sk.ver_key(&child_pk, &mut rng(b"vk")));
    assert!(ver_key(&level, &child_pk, &child_sk_ref, &mut rng(b"vk")));
    assert!(!sk.ver_key(&child_pk, &mut rng(b"vk")));
    let csig = child_sk.sign(msg).expect("sign");
    assert!(child_pk.verify(msg, &csig, &mut rng(b"mr")));
    assert!(!pk.verify(msg, &csig, &mut rng(b"mr")));
}

/// The chain profile as a type: `Level1ChainKey` is `keygen` at
/// `level1_chain()`, signatures are 197 bytes and verify under
/// `PublicKey<Level1Chain>`, and a default-profile key does not accept them.
#[test]
fn chain_profile_as_type() {
    use eclipse_rs::eclipse::{level1_chain, Level1ChainKey};
    use eclipse_verify::params::Level1Chain;
    let level = level1_chain();
    let msg = b"the profile is a type";
    let sk = Level1ChainKey::generate(&mut rng(b"chain")).expect("keygen");
    let sk_ref: SecretKey<Level1Chain, N> = keygen(&level, &mut rng(b"chain")).expect("keygen");
    let (mut b1, mut b2) = ([0u8; MAX_SECRETKEY_BYTES], [0u8; MAX_SECRETKEY_BYTES]);
    assert_eq!(
        sk.to_bytes(&mut b1),
        sk_ref.to_bytes_torsion(level.params.torsion(), level.fp_bytes, &mut b2)
    );
    let sig = sk.sign(msg).expect("sign");
    let mut s1 = [0u8; MAX_SIGNATURE_BYTES];
    let sb = sig.to_bytes(&mut s1).expect("encode").to_vec();
    assert_eq!(sb.len(), 197);
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let pkb = sk.public_key().to_bytes(&mut pkbuf).to_vec();
    let pk = PublicKey::<Level1Chain>::from_bytes(&pkb).expect("pk");
    let sig2 = Signature::<Level1Chain>::from_bytes(&pk, &sb).expect("sig");
    assert!(pk.verify(msg, &sig2, &mut rng(b"mr")));
    assert!(!pk.verify(b"another message", &sig2, &mut rng(b"mr")));
    // the same bytes under the default profile's type decode to a key whose
    // hint torsion differs, and the 197-byte signature is not its format
    let pk_default = PublicKey::<Level1>::from_bytes(&pkb);
    assert!(pk_default
        .map(|p| Signature::<Level1>::from_bytes(&p, &sb).is_none())
        .unwrap_or(true));
}
