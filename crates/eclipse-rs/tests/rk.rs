//! Re-randomisable keys (R02): `RandSK` then sign then `RandPK` then verify,
//! both variants, three levels; the negatives (a signature under `(sk,
//! rho_1)` against `RandPK(pk, rho_2)`, a master signature against a derived
//! key, a derived signature against the master key); determinism of both
//! functions; `VerKey`; two derived keys signing one message draw different
//! salts. The number of randomisers per level is `ECLIPSE_RK_ROUNDS` (default
//! 100 in release, 3 in debug builds).

use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"rk")
}

fn rounds() -> usize {
    std::env::var("ECLIPSE_RK_ROUNDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(if cfg!(debug_assertions) { 3 } else { 100 })
}

fn rho(name: &str, i: usize, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    eclipse_rs::mp::Rng::fill(&mut rng(&format!("{name}-rho-{i}")), &mut out);
    out
}

macro_rules! suite {
    ($fname:ident, $module:ident, $signer:ident $(, $extra:expr)?) => {
        fn $fname<L: FpBackend + PrimePrecomp, const N: usize>(
            level: &eclipse_rs::$module::Level<N>,
            name: &str,
        ) {
            use eclipse_rs::$module::{keygen, rand_sk, sign, ver_key, SecretKey, SignStats};
            use eclipse_verify::$module::{rand_pk, verify};
            let params = &level.params;
            let sb = params.$signer.salt_bytes;
            let mut pkbuf = [0u8; eclipse_rs::salt_prism::MAX_PUBLICKEY_BYTES];
            let mut pkbuf2 = [0u8; eclipse_rs::salt_prism::MAX_PUBLICKEY_BYTES];
            let mut skbuf = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
            let mut skbuf2 = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
            let sk: SecretKey<L, N> = keygen(level, &mut rng(name)).unwrap();
            let msg = b"re-randomised key";
            let master_sig = sign::<L, N, ShakeRng>(
                level,
                &sk,
                msg,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .unwrap();
            assert!(ver_key(level, &sk.pk, &sk, &mut rng("verkey")), "{name}: VerKey master");
            let mut prev: Option<(
                eclipse_verify::salt_prism::PublicKey<L>,
                [u8; eclipse_verify::hash::MAX_SALT_BYTES],
                eclipse_verify::hash::Tag,
            )> = None;
            for i in 0..rounds() {
                let r = rho(name, i, sb);
                let pk2 = rand_pk(params, &sk.pk, &r).unwrap();
                let sk2 = rand_sk(level, &sk, &r).unwrap();
                let pkb = pk2.to_bytes(&mut pkbuf).to_vec();
                assert_eq!(
                    pkb,
                    sk2.pk.to_bytes(&mut pkbuf2),
                    "{name} rho {i}: RandSK's public key is RandPK's"
                );
                assert_ne!(pkb, sk.pk.to_bytes(&mut pkbuf2), "{name}: derived key differs");
                // the derived public key carries nothing but the curve: its
                // bytes are those of the curve's own canonical key (hint
                // recomputed from E' alone) and have a fresh key's length
                assert_eq!(
                    pkb,
                    eclipse_verify::rk::public_key_at(pk2.curve.clone(), params.torsion()).expect("basis")
                        .to_bytes(&mut pkbuf2),
                    "{name}: derived key = curve + its own hint"
                );
                assert_eq!(pkb.len(), sk.pk.to_bytes(&mut pkbuf2).len());
                // determinism
                assert_eq!(pkb, rand_pk(params, &sk.pk, &r).unwrap().to_bytes(&mut pkbuf2));
                let skb = sk2
                    .to_bytes_torsion(params.torsion(), level.fp_bytes, &mut skbuf)
                    .to_vec();
                if i < 2 {
                    assert_eq!(
                        skb,
                        rand_sk(level, &sk, &r).unwrap().to_bytes_torsion(
                            params.torsion(),
                            level.fp_bytes,
                            &mut skbuf2
                        ),
                        "{name} rho {i}: RandSK deterministic"
                    );
                    assert!(ver_key(level, &pk2, &sk2, &mut rng("verkey")), "{name}: VerKey derived");
                    assert!(!ver_key(level, &sk.pk, &sk2, &mut rng("verkey")), "{name}: VerKey mixed");
                    assert!(!ver_key(level, &pk2, &sk, &mut rng("verkey")), "{name}: VerKey mixed 2");
                }
                // round trip
                let sig = sign::<L, N, ShakeRng>(
                    level,
                    &sk2,
                    msg,
                    SaltMode::Deterministic,
                    &mut SignStats::default(),
                )
                .unwrap();
                assert!(
                    verify(params, &pk2, &sig, msg, &mut rng("v") $(, $extra)?),
                    "{name} rho {i}: derived signature verifies under RandPK"
                );
                // negatives
                assert!(
                    !verify(params, &sk.pk, &sig, msg, &mut rng("v") $(, $extra)?),
                    "{name} rho {i}: derived signature under the master key"
                );
                assert!(
                    !verify(params, &pk2, &master_sig, msg, &mut rng("v") $(, $extra)?),
                    "{name} rho {i}: master signature under a derived key"
                );
                if let Some((other, prev_salt, prev_tag)) = &prev {
                    // two derived keys, one message: different salts, hence
                    // different hashes and tags (the salt is KDF(sk', msg))
                    assert_ne!(prev_tag, &sig.tag, "{name}: two derived keys, two tags");
                    assert!(
                        !verify(params, other, &sig, msg, &mut rng("v") $(, $extra)?),
                        "{name} rho {i}: signature under (sk, rho_1) against RandPK(pk, rho_2)"
                    );
                    assert_ne!(prev_salt, &sig.salt, "{name}: two derived keys, two salts");
                }
                assert_ne!(master_sig.salt, sig.salt, "{name}: master and derived salts");
                prev = Some((pk2, sig.salt, sig.tag));
            }
        }
    };
}

suite!(
    suf,
    eclipse,
    hsq,
    &mut eclipse_verify::eclipse::VerifyStats::default()
);
suite!(salt, salt_prism, h2p);

#[test]
fn suf_level1() {
    suf::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level1(),
        "suf-level1",
    );
}

#[test]
fn salt_level1() {
    salt::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level1(),
        "salt-level1",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn suf_mike_rigorous_l1() {
    suf::<eclipse_verify::params::P374_117, { eclipse_rs::precomp::p374_117::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::mike_rigorous_l1(),
        "suf-mike-rigorous-l1",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn suf_level3() {
    suf::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level3(),
        "suf-level3",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn salt_level3() {
    salt::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level3(),
        "salt-level3",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn suf_level5() {
    suf::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level5(),
        "suf-level5",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn salt_level5() {
    salt::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::salt_prism::level5(),
        "salt-level5",
    );
}
