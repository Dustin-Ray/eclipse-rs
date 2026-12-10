//! Criterion benchmarks of verification at level I (P21): ECLIPSE
//! from bytes (decode, which since wire format v3 recovers the fourth
//! coefficient by pairing, plus verify), its decode alone, the recovery
//! step alone, and salt-PRISM from bytes. `cargo bench -p eclipse-bench`.

#[path = "cycles.rs"]
mod cycles;

use criterion::{criterion_group, criterion_main, Criterion};
use cycles::Cycles;
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::params::P324_3;

type L = P324_3;
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"criterion")
}

fn suf(c: &mut Criterion<Cycles>) {
    eprintln!(
        "field arithmetic: {}",
        eclipse_substrate_check::arithmetic_from_env()
    );
    use eclipse_rs::eclipse::{keygen, level1, sign, SecretKey, SignStats};
    use eclipse_verify::ec::basis::{ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint};
    use eclipse_verify::eclipse::encode::{determinant_mod_2t, MAX_SIGNATURE_BYTES};
    use eclipse_verify::eclipse::{signature_from_bytes, signature_to_bytes, verify, VerifyStats};
    use eclipse_verify::params::Prime;
    let level = level1();
    let params = &level.params;
    let mut r = rng("suf");
    let sk: SecretKey<L, N> = keygen(&level, &mut r).unwrap();
    let msg = b"criterion message";
    let sig = sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let n = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..n].to_vec();
    let pk = sk.pk.clone();
    let mut g = c.benchmark_group("SUF level I");
    g.sample_size(100);
    g.bench_function(format!("verify from bytes ({n} B)"), |b| {
        b.iter(|| {
            let mut vr = rng("v");
            let d = signature_from_bytes::<L>(params, &pk, &bytes).unwrap();
            assert!(verify(
                params,
                &pk,
                &d,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
        })
    });
    g.bench_function("decode only", |b| {
        b.iter(|| signature_from_bytes::<L>(params, &pk, &bytes).unwrap())
    });
    g.bench_function("verify on the decoded signature", |b| {
        b.iter(|| {
            let mut vr = rng("v");
            assert!(verify(
                params,
                &pk,
                &sig,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
        })
    });
    let t = params.torsion();
    let mut e_sig = sig.curve.clone();
    let (_, hint) =
        ec_curve_to_basis_2f_to_hint(&mut sig.curve.clone(), <L as Prime>::TWO_ADIC_EXPONENT, t)
            .expect("basis");
    let b_sig = ec_curve_to_basis_2f_from_hint(&mut e_sig, t, hint).expect("basis");
    g.bench_function("coefficient recovery: 2 Weil pairings + F_p^2 dlog", |b| {
        b.iter(|| determinant_mod_2t(params, &pk, &mut e_sig.clone(), &b_sig).unwrap())
    });
    // P25: the prepared key, and decoding and verifying under it
    use eclipse_verify::eclipse::{
        signature_from_bytes_with_table, verify_bytes_prepared, verify_prepared, PreparedPublicKey,
    };
    g.bench_function(
        "prepare public key (basis, order, canonical model, pairing, dlog table)",
        |b| b.iter(|| PreparedPublicKey::new(params, &pk).unwrap()),
    );
    let ppk = PreparedPublicKey::new(params, &pk).unwrap();
    g.bench_function("decode only, prepared key", |b| {
        b.iter(|| signature_from_bytes_with_table::<L>(params, ppk.dlog_table(), &bytes).unwrap())
    });
    g.bench_function("verify on the decoded signature, prepared key", |b| {
        b.iter(|| {
            let mut vr = rng("v");
            assert!(verify_prepared(
                params,
                &ppk,
                &sig,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
        })
    });
    g.bench_function(
        format!("verify from bytes, prepared key, one pass ({n} B)"),
        |b| {
            b.iter(|| {
                let mut vr = rng("v");
                assert!(verify_bytes_prepared(
                    params,
                    &ppk,
                    msg,
                    &bytes,
                    &mut vr,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    // SECENG-2323 / SECENG-2327: the two options on the decoded signature,
    // where the membership test and the return trip are all that changes
    use eclipse_verify::eclipse::{verify_prepared_with, verify_with, VerifyOptions};
    use eclipse_verify::hsquares::{hash_to_squares_with, Bases};
    use eclipse_verify::rng::NoRng;
    let t_derived = params.hsq.mr_rounds_derived;
    let mut pkbuf = [0u8; eclipse_verify::eclipse::MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let salt = sig.salt[..params.hsq.salt_bytes].to_vec();
    g.bench_function(
        format!("membership test alone, derived bases ({t_derived} rounds)"),
        |b| {
            b.iter(|| {
                hash_to_squares_with(
                    &params.hsq,
                    &evk[..evk.len() - 1],
                    &evk,
                    msg,
                    &salt,
                    Bases::Derived,
                    &mut NoRng,
                )
                .unwrap()
            })
        },
    );
    g.bench_function(
        format!("verify on the decoded signature, derived bases ({t_derived} rounds)"),
        |b| {
            b.iter(|| {
                assert!(verify_with(
                    params,
                    &pk,
                    &sig,
                    msg,
                    &mut NoRng,
                    &VerifyOptions::DETERMINISTIC,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.bench_function("verify on the decoded signature, second chain", |b| {
        b.iter(|| {
            assert!(verify_with(
                params,
                &pk,
                &sig,
                msg,
                &mut NoRng,
                &VerifyOptions::DEFAULT.second_chain(),
                &mut VerifyStats::default()
            ));
        })
    });
    g.bench_function(
        format!(
            "verify on the decoded signature, prepared key, derived bases ({t_derived} rounds)"
        ),
        |b| {
            b.iter(|| {
                assert!(verify_prepared_with(
                    params,
                    &ppk,
                    &sig,
                    msg,
                    &mut NoRng,
                    &VerifyOptions::DETERMINISTIC,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.bench_function(
        "verify on the decoded signature, prepared key, second chain",
        |b| {
            b.iter(|| {
                assert!(verify_prepared_with(
                    params,
                    &ppk,
                    &sig,
                    msg,
                    &mut NoRng,
                    &VerifyOptions::DEFAULT.second_chain(),
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.finish();
}

/// The chain profile (P25, `e' = 169`): the same rows as the default's
/// headline, under its own parameters.
fn suf_chain(c: &mut Criterion<Cycles>) {
    use eclipse_rs::eclipse::{keygen, level1_chain, sign, SecretKey, SignStats};
    use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::eclipse::{
        signature_from_bytes, signature_to_bytes, verify, verify_bytes_prepared, PreparedPublicKey,
        VerifyStats,
    };
    let level = level1_chain();
    let params = &level.params;
    let mut r = rng("suf chain");
    let sk: SecretKey<L, N> = keygen(&level, &mut r).unwrap();
    let msg = b"criterion message";
    let sig = sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let n = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..n].to_vec();
    let pk = sk.pk.clone();
    let mut g = c.benchmark_group("SUF level I chain profile (e' = 169)");
    g.sample_size(100);
    g.bench_function(format!("verify from bytes ({n} B)"), |b| {
        b.iter(|| {
            let mut vr = rng("v");
            let d = signature_from_bytes::<L>(params, &pk, &bytes).unwrap();
            assert!(verify(
                params,
                &pk,
                &d,
                msg,
                &mut vr,
                &mut VerifyStats::default()
            ));
        })
    });
    g.bench_function("decode only", |b| {
        b.iter(|| signature_from_bytes::<L>(params, &pk, &bytes).unwrap())
    });
    let ppk = PreparedPublicKey::new(params, &pk).unwrap();
    g.bench_function(
        format!("verify from bytes, prepared key, one pass ({n} B)"),
        |b| {
            b.iter(|| {
                let mut vr = rng("v");
                assert!(verify_bytes_prepared(
                    params,
                    &ppk,
                    msg,
                    &bytes,
                    &mut vr,
                    &mut VerifyStats::default()
                ));
            })
        },
    );
    g.finish();
}

fn salt(c: &mut Criterion<Cycles>) {
    use eclipse_rs::salt_prism::{keygen, level1, sign, SecretKey, SignStats};
    use eclipse_verify::salt_prism::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::salt_prism::{signature_from_bytes, signature_to_bytes, verify};
    let level = level1();
    let params = &level.params;
    let mut r = rng("salt");
    let sk: SecretKey<L, N> = keygen(&level, &mut r).unwrap();
    let msg = b"criterion message";
    let sig = sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; MAX_SIGNATURE_BYTES];
    let n = signature_to_bytes(params, &sig, &mut buf).unwrap();
    let bytes = buf[..n].to_vec();
    let pk = sk.pk.clone();
    let mut g = c.benchmark_group("salt-PRISM level I");
    g.sample_size(100);
    g.bench_function(format!("verify from bytes ({n} B)"), |b| {
        b.iter(|| {
            let mut vr = rng("v");
            let d = signature_from_bytes::<L>(params, &bytes).unwrap();
            assert!(verify(params, &pk, &d, msg, &mut vr));
        })
    });
    g.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default().with_measurement(Cycles);
    targets = suf, suf_chain, salt
}
criterion_main!(benches);
