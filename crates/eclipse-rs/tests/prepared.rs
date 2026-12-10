//! P25: the prepared public key and the single-pass and batch entry points
//! agree with the plain `verify` on honest signatures, negatives and
//! malformed input at level I (and, briefly, the chain profile).

use eclipse_rs::eclipse::{
    keygen, level1, level1_chain, sign, Level, SecretKey, SignStats, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes,
    signature_from_bytes_with_table, signature_to_bytes, verify, verify_batch,
    verify_bytes_prepared, verify_prepared, BatchItem, PreparedPublicKey, VerifyStats,
};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::params::P324_3 as L;
use eclipse_verify::precomp::PrimePrecomp;
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"p25")
}

/// An encoded public key with `(message, encoded signature)` pairs.
type KeyWithSignatures = (Vec<u8>, Vec<(Vec<u8>, Vec<u8>)>);

fn keys_and_signatures<Lp: FpBackend + PrimePrecomp>(
    level: &Level<N>,
    keys: usize,
    per_key: usize,
    label: &str,
) -> Vec<KeyWithSignatures> {
    let params = &level.params;
    let mut r = rng(label);
    (0..keys)
        .map(|k| {
            let sk: SecretKey<Lp, N> = keygen(level, &mut r).expect("keygen");
            let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
            let n = public_key_to_bytes(&sk.pk, &mut pkbuf);
            let sigs = (0..per_key)
                .map(|m| {
                    let msg = format!("{label} key {k} message {m}").into_bytes();
                    let sig = sign::<Lp, N, ShakeRng>(
                        level,
                        &sk,
                        &msg,
                        SaltMode::Deterministic,
                        &mut SignStats::default(),
                    )
                    .expect("sign");
                    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
                    let sn = signature_to_bytes(params, &sig, &mut buf).expect("encode");
                    (msg, buf[..sn].to_vec())
                })
                .collect();
            (pkbuf[..n].to_vec(), sigs)
        })
        .collect()
}

#[test]
fn level1_prepared_agrees_with_plain_verify() {
    let level = level1();
    let params = &level.params;
    let (keys, per_key) = if cfg!(debug_assertions) {
        (1, 1)
    } else {
        (3, 3)
    };
    let data = keys_and_signatures::<L>(&level, keys, per_key, "prepared");
    let mut vr = rng("verifier");
    let mut items = Vec::new();
    let prepared: Vec<PreparedPublicKey<L>> = data
        .iter()
        .map(|(pkb, _)| {
            let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
            PreparedPublicKey::new(params, &pk).expect("prepare")
        })
        .collect();
    for ((pkb, sigs), ppk) in data.iter().zip(prepared.iter()) {
        let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
        assert_eq!(ppk.encoded(), &pkb[..], "encoded key");
        for (msg, bytes) in sigs {
            // the two decoders agree
            let plain = signature_from_bytes::<L>(params, &pk, bytes).expect("decode");
            let table = signature_from_bytes_with_table::<L>(params, ppk.dlog_table(), bytes)
                .expect("decode with table");
            assert!(bool::from(plain.basis.p.ct_equal(&table.basis.p)));
            assert!(bool::from(plain.basis.q.ct_equal(&table.basis.q)));
            assert!(bool::from(plain.basis.pmq.ct_equal(&table.basis.pmq)));
            // the three verifiers accept
            assert!(verify(
                params,
                &pk,
                &plain,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
            assert!(verify_prepared(
                params,
                ppk,
                &table,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
            let mut vs = VerifyStats::default();
            assert!(verify_bytes_prepared(
                params, ppk, msg, bytes, &mut vr, &mut vs
            ));
            assert_eq!(vs.stage, 11);
            // and reject the same negatives
            assert!(!verify_prepared(
                params,
                ppk,
                &table,
                b"other",
                &mut vr,
                &mut VerifyStats::default()
            ));
            assert!(!verify_bytes_prepared(
                params,
                ppk,
                b"other",
                bytes,
                &mut vr,
                &mut VerifyStats::default()
            ));
            let mut m = bytes.clone();
            m[bytes.len() / 2] ^= 0x10;
            let a = signature_from_bytes::<L>(params, &pk, &m)
                .map(|d| verify(params, &pk, &d, msg, &mut vr, &mut VerifyStats::default()))
                .unwrap_or(false);
            let b =
                verify_bytes_prepared(params, ppk, msg, &m, &mut vr, &mut VerifyStats::default());
            assert_eq!(a, b, "tampered byte: plain {a}, prepared {b}");
            assert!(!a);
            items.push((ppk, msg.clone(), bytes.clone()));
        }
    }
    // a signature under another key is rejected by the batch
    let batch: Vec<BatchItem<'_, L>> = items
        .iter()
        .enumerate()
        .map(|(i, (ppk, msg, bytes))| {
            // rotate the keys on every third item
            let key = if i % 3 == 2 && items.len() > per_key {
                items[(i + per_key) % items.len()].0
            } else {
                *ppk
            };
            BatchItem {
                key,
                msg,
                signature: bytes,
            }
        })
        .collect();
    let mut out = vec![false; batch.len()];
    let accepted = verify_batch(params, &batch, &mut out, &mut vr);
    let expected: Vec<bool> = (0..batch.len())
        .map(|i| !(i % 3 == 2 && items.len() > per_key) || keys == 1)
        .collect();
    assert_eq!(out, expected, "batch verdicts");
    assert_eq!(accepted, expected.iter().filter(|b| **b).count());

    // a malformed key does not prepare: a wrong hint, or a coefficient that
    // is not a canonical model
    let (pkb, _) = &data[0];
    let mut bad = pkb.clone();
    bad[pkb.len() - 1] ^= 1;
    if let Some(pk) = public_key_from_bytes::<L>(params, &bad) {
        assert!(
            PreparedPublicKey::new(params, &pk).is_none() || {
                // a different valid hint of the same curve prepares but then
                // no honest signature verifies under it
                let ppk = PreparedPublicKey::new(params, &pk).unwrap();
                let (msg, bytes) = &data[0].1[0];
                !verify_bytes_prepared(
                    params,
                    &ppk,
                    msg,
                    bytes,
                    &mut vr,
                    &mut VerifyStats::default(),
                )
            }
        );
    }
}

#[test]
fn chain_profile_prepared_round_trip() {
    let level = level1_chain();
    let params = &level.params;
    assert_eq!(params.ep(), 169);
    let data = keys_and_signatures::<L>(&level, 1, 2, "chain prepared");
    let mut vr = rng("chain verifier");
    let (pkb, sigs) = &data[0];
    let pk = public_key_from_bytes::<L>(params, pkb).expect("pk");
    let ppk = PreparedPublicKey::new(params, &pk).expect("prepare");
    for (msg, bytes) in sigs {
        assert_eq!(
            bytes.len(),
            83 + 3 * 22 + 32 + 16,
            "chain profile signature length"
        );
        assert!(verify_bytes_prepared(
            params,
            &ppk,
            msg,
            bytes,
            &mut vr,
            &mut VerifyStats::default()
        ));
        // the default profile's decoder rejects a chain-profile signature
        // (wrong length), and the chain profile's a default one
        assert!(signature_from_bytes::<L>(&level1().params, &pk, bytes).is_none());
    }
    let default = keys_and_signatures::<L>(&level1(), 1, 1, "default vs chain");
    let (dpkb, dsigs) = &default[0];
    let dpk = public_key_from_bytes::<L>(params, dpkb).expect("pk");
    assert!(signature_from_bytes::<L>(params, &dpk, &dsigs[0].1).is_none());
}
