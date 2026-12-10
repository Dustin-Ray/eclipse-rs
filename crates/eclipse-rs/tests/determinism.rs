//! Byte-identical determinism (P19 B3): in the deterministic salt mode a
//! signature is a function of `(sk, msg)` alone. Both variants, all three
//! levels: two signing runs from the same key and message, one of them
//! from a re-decoded copy of the secret key, give identical encoded
//! signatures; a different message or a different key gives a different
//! salt (so a different signature). Debug builds run level I only.

use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"determinism")
}

fn suf<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &eclipse_rs::eclipse::Level<N>,
    name: &str,
) {
    use eclipse_rs::eclipse::{
        keygen, secret_key_from_bytes, sign, SecretKey, SignStats, MAX_SECRETKEY_BYTES,
    };
    use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::eclipse::signature_to_bytes;
    let params = &level.params;
    let enc = |sig: &eclipse_rs::eclipse::Signature<L>| {
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let n = signature_to_bytes(params, sig, &mut buf).unwrap();
        buf[..n].to_vec()
    };
    let sk: SecretKey<L, N> = keygen(level, &mut rng(name)).unwrap();
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let skb = sk
        .to_bytes_torsion(params.torsion(), level.fp_bytes, &mut skbuf)
        .to_vec();
    let sk2 = secret_key_from_bytes::<L, N>(level, &skb).unwrap();
    let msg = b"determinism message";
    let s1 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let s2 = sign::<L, N, ShakeRng>(
        level,
        &sk2,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let s3 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_eq!(enc(&s1), enc(&s2), "{name}: re-decoded key");
    assert_eq!(enc(&s1), enc(&s3), "{name}: second run");
    let other = sign::<L, N, ShakeRng>(
        level,
        &sk,
        b"another message",
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(other.salt, s1.salt, "{name}: another message, another salt");
    let sk3: SecretKey<L, N> = keygen(level, &mut rng(&format!("{name}-2"))).unwrap();
    let other = sign::<L, N, ShakeRng>(
        level,
        &sk3,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(other.salt, s1.salt, "{name}: another key, another salt");
    let mut e = rng("entropy");
    let r1 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Randomized(&mut e),
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(enc(&r1), enc(&s1), "{name}: randomized mode differs");
}

fn salt<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &eclipse_rs::salt_prism::Level<N>,
    name: &str,
) {
    use eclipse_rs::salt_prism::{keygen, sign, SecretKey, SignStats, MAX_SECRETKEY_BYTES};
    use eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::salt_prism::signature_to_bytes;
    let params = &level.params;
    let enc = |sig: &eclipse_rs::salt_prism::Signature<L>| {
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let n = signature_to_bytes(params, sig, &mut buf).unwrap();
        buf[..n].to_vec()
    };
    let sk: SecretKey<L, N> = keygen(level, &mut rng(name)).unwrap();
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let skb = sk
        .to_bytes_with(params, level.fp_bytes, &mut skbuf)
        .to_vec();
    let sk2 = SecretKey::<L, N>::from_bytes_with(level, &skb).unwrap();
    let msg = b"determinism message";
    let s1 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let s2 = sign::<L, N, ShakeRng>(
        level,
        &sk2,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let s3 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_eq!(enc(&s1), enc(&s2), "{name}: re-decoded key");
    assert_eq!(enc(&s1), enc(&s3), "{name}: second run");
    let other = sign::<L, N, ShakeRng>(
        level,
        &sk,
        b"another message",
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(other.salt, s1.salt, "{name}: another message, another salt");
    let sk3: SecretKey<L, N> = keygen(level, &mut rng(&format!("{name}-2"))).unwrap();
    let other = sign::<L, N, ShakeRng>(
        level,
        &sk3,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(other.salt, s1.salt, "{name}: another key, another salt");
    let mut e = rng("entropy");
    let r1 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg,
        SaltMode::Randomized(&mut e),
        &mut SignStats::default(),
    )
    .unwrap();
    assert_ne!(enc(&r1), enc(&s1), "{name}: randomized mode differs");
}

#[test]
fn suf_level1() {
    suf::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level1(),
        "suf-1",
    );
}
#[test]
fn salt_level1() {
    salt::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level1(),
        "salt-1",
    );
}
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn suf_level3() {
    suf::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level3(),
        "suf-3",
    );
}
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn salt_level3() {
    salt::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level3(),
        "salt-3",
    );
}
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn suf_level5() {
    suf::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level5(),
        "suf-5",
    );
}
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn salt_level5() {
    salt::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level5(),
        "salt-5",
    );
}
