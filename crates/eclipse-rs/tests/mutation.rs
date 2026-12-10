//! Bit-flip mutation (P17): every single bit of a valid ECLIPSE signature, of
//! its public key and of a valid salt-PRISM signature is flipped in turn
//! and the result decoded and verified. For ECLIPSE every flip
//! must be rejected (SUF-CMA is about bytes). For salt-PRISM the accepted
//! flips are recorded: its coefficient encoding carries the known
//! 4-torsion freedom (P10), so some flips of a coefficient's top bit yield
//! another valid signature of the same isogeny; the degree-3 factor swap
//! of the P11 model is not a bit flip and is not expected here.
//!
//! Release builds flip every bit at level I (about 1700 verifications per
//! object); debug builds sample every 64th bit.

use eclipse_rs::eclipse::{self as suf};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::{self as salt, SaltMode};
use eclipse_verify::params::P324_3 as L;
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"mut")
}

fn step() -> usize {
    if cfg!(debug_assertions) {
        64
    } else {
        1
    }
}

#[test]
fn suf_signature_and_public_key_every_bit_flip_rejected() {
    let level = suf::level1();
    let params = &level.params;
    let mut r = rng("suf");
    let mut vr = rng("verifier");
    let sk: suf::SecretKey<L, N> = suf::keygen(&level, &mut r).expect("keygen");
    let msg = b"mutation message";
    let sig = suf::sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut suf::SignStats::default(),
    )
    .unwrap();
    let mut pkbuf = [0u8; suf::MAX_PUBLICKEY_BYTES];
    let pkn = suf::public_key_to_bytes(&sk.pk, &mut pkbuf);
    let pk_bytes = pkbuf[..pkn].to_vec();
    let mut sbuf = [0u8; eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES];
    let sn = suf::signature_to_bytes(params, &sig, &mut sbuf).unwrap();
    let sig_bytes = sbuf[..sn].to_vec();
    let pk = suf::public_key_from_bytes::<L>(params, &pk_bytes).unwrap();
    assert!(eclipse_verify::eclipse::verify(
        params,
        &pk,
        &sig,
        msg,
        &mut vr,
        &mut suf::VerifyStats::default()
    ));

    // the trailing salt and tag: flips there decode but change the hash
    let salt_start = sn - params.hsq.salt_bytes - params.hsq.tag_bytes();
    let (mut decoded, mut accepted, mut salt_decoded) = (0u32, 0u32, 0u32);
    let mut stages = std::collections::BTreeMap::new();
    for bit in (0..8 * sn).step_by(step()) {
        let mut m = sig_bytes.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        if let Some(d) = suf::signature_from_bytes::<L>(params, &pk, &m) {
            decoded += 1;
            if bit / 8 >= salt_start {
                salt_decoded += 1;
            }
            let mut vs = suf::VerifyStats::default();
            let ok = eclipse_verify::eclipse::verify(params, &pk, &d, msg, &mut vr, &mut vs);
            *stages.entry(vs.stage).or_insert(0u32) += 1;
            if ok {
                accepted += 1;
                eprintln!(
                    "ECLIPSE: flipped bit {bit} (byte {}) still verifies",
                    bit / 8
                );
            }
        }
    }
    eprintln!(
        "ECLIPSE signature: {} bits flipped (step {}), {decoded} still decode ({salt_decoded} in the salt or tag), {accepted} verify; rejection stages {stages:?}",
        (8 * sn).div_ceil(step()),
        step()
    );
    assert_eq!(accepted, 0, "a bit flip of an ECLIPSE signature verified");

    // the public key: every flip must fail to decode or fail to verify the
    // honest signature
    let mut pk_decoded = 0u32;
    let mut pk_accepted = 0u32;
    for bit in (0..8 * pkn).step_by(step()) {
        let mut m = pk_bytes.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        if let Some(pk2) = suf::public_key_from_bytes::<L>(params, &m) {
            pk_decoded += 1;
            if eclipse_verify::eclipse::verify(
                params,
                &pk2,
                &sig,
                msg,
                &mut vr,
                &mut suf::VerifyStats::default(),
            ) {
                pk_accepted += 1;
                eprintln!("ECLIPSE: public key with bit {bit} flipped accepts the signature");
            }
        }
    }
    eprintln!(
        "ECLIPSE public key: {} bits flipped, {pk_decoded} decode, {pk_accepted} accept the signature",
        (8 * pkn).div_ceil(step())
    );
    assert_eq!(pk_accepted, 0);
}

#[test]
fn salt_prism_signature_bit_flips_recorded() {
    let level = salt::level1();
    let params = &level.params;
    let mut r = rng("salt");
    let mut vr = rng("verifier");
    let sk: salt::SecretKey<L, N> = salt::keygen(&level, &mut r).expect("keygen");
    let msg = b"mutation message";
    let sig = salt::sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut salt::SignStats::default(),
    )
    .unwrap();
    let mut sbuf = [0u8; eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES];
    let sn = eclipse_verify::salt_prism::signature_to_bytes(params, &sig, &mut sbuf).unwrap();
    let sig_bytes = sbuf[..sn].to_vec();
    let pk = sk.pk.clone();
    assert!(eclipse_verify::salt_prism::verify(
        params, &pk, &sig, msg, &mut vr
    ));
    let fp2 = eclipse_verify::salt_prism::encode::fp2_bytes::<L>();
    let cb = eclipse_verify::salt_prism::encode::coefficient_bytes(params);
    let mut accepted = vec![];
    let mut decoded = 0u32;
    for bit in (0..8 * sn).step_by(step()) {
        let mut m = sig_bytes.clone();
        m[bit / 8] ^= 1 << (bit % 8);
        if let Some(d) = eclipse_verify::salt_prism::signature_from_bytes::<L>(params, &m) {
            decoded += 1;
            if eclipse_verify::salt_prism::verify(params, &pk, &d, msg, &mut vr) {
                let byte = bit / 8;
                let field = if byte < fp2 {
                    "A".to_string()
                } else if byte == fp2 {
                    "hint".to_string()
                } else if byte < fp2 + 1 + 4 * cb {
                    let k = (byte - fp2 - 1) / cb;
                    let off = (byte - fp2 - 1) % cb;
                    format!("m{k} bit {}", 8 * off + bit % 8)
                } else if byte < fp2 + 1 + 4 * cb + params.h2p.salt_bytes {
                    "salt".to_string()
                } else {
                    "tag".to_string()
                };
                accepted.push((bit, field));
            }
        }
    }
    eprintln!(
        "salt-PRISM signature: {} bits flipped (step {}), {decoded} decode, {} verify: {:?}",
        (8 * sn).div_ceil(step()),
        step(),
        accepted.len(),
        accepted
    );
    // every accepted flip must be a coefficient bit 2^a (the 4-torsion freedom)
    let a = params.a();
    for (_, field) in &accepted {
        assert!(
            field.starts_with('m') && field.ends_with(&format!("bit {a}")),
            "salt-PRISM accepted an unexpected flip: {field}"
        );
    }
}
