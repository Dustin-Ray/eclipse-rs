//! salt-PRISM round trips and rejections (P09) at the round-3 levels:
//! sign/verify in deterministic and randomized mode; tampering with the
//! salt, `E_sig`, `P_sig`, `Q_sig` or the message fails; a kernel that is
//! not a Kani kernel (non-product codomain) and an isogeny of the wrong
//! degree (a signature generated for another prime) are rejected.

use eclipse_rs::id2iso::Id2IsoStats;
use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::quat::integers::generate_random_prime;
use eclipse_rs::salt_prism::{
    gen_isogeny, keygen, sign, Level, SaltMode, SecretKey, SignStats, Signature,
};
use eclipse_verify::ec::point::{ec_dbl_iter, test_point_order_twof};
use eclipse_verify::ec::{EcCurve, EcPoint};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::hash::{bit_length, Degree, MAX_DEGREE_WORDS};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::salt_prism::{ver_isogeny, verify};

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"spr")
}

fn round_trip<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, label: &str) {
    let params = &level.params;
    let mut r = rng(label);
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let pk = sk.pk.clone();
    let mut vr = rng("verifier");
    let msg = format!("salt-PRISM message for {label}");

    // deterministic: verifies, and is a function of (sk, msg)
    let mut st = SignStats::default();
    let sig: Signature<L> =
        sign::<L, N, ShakeRng>(level, &sk, msg.as_bytes(), SaltMode::Deterministic, &mut st)
            .expect("sign");
    assert!(
        verify(params, &pk, &sig, msg.as_bytes(), &mut vr),
        "{label}: verify"
    );
    eprintln!(
        "{label}: {} hash candidates; id2iso chain length {}, verify chain length {}",
        st.hash_attempts,
        level.alg.qlapoty_used_power_of_two,
        params.a()
    );
    let sig2 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg.as_bytes(),
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .expect("sign");
    assert_eq!(sig.salt, sig2.salt, "deterministic salt");
    assert!(bool::from(sig.curve.a.ct_equal(&sig2.curve.a)));
    assert!(bool::from(
        sig.basis
            .p
            .x
            .mul(&sig2.basis.p.z)
            .ct_equal(&sig2.basis.p.x.mul(&sig.basis.p.z))
    ));

    // randomized: verifies, different salt
    let mut e = rng(&format!("entropy {label}"));
    let sig3 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg.as_bytes(),
        SaltMode::Randomized(&mut e),
        &mut SignStats::default(),
    )
    .expect("sign");
    assert_ne!(sig3.salt, sig.salt);
    assert!(verify(params, &pk, &sig3, msg.as_bytes(), &mut vr));

    // signature points have order 2^(a+2) and the curve is normalised
    let t = params.torsion() as usize;
    assert!(test_point_order_twof(&sig.basis.p, &sig.curve, t));
    assert!(test_point_order_twof(&sig.basis.q, &sig.curve, t));
    assert!(bool::from(sig.curve.c.ct_is_one()));

    // tampering
    let mut bad = sig.clone();
    bad.salt[0] ^= 1;
    assert!(!verify(params, &pk, &bad, msg.as_bytes(), &mut vr), "salt");
    assert!(
        !verify(params, &pk, &sig, b"other message", &mut vr),
        "message"
    );
    let mut bad = sig.clone();
    bad.curve = EcCurve {
        a: sig.curve.a.add(&Fp2::one()),
        ..EcCurve::default()
    };
    assert!(!verify(params, &pk, &bad, msg.as_bytes(), &mut vr), "E_sig");
    let mut bad = sig.clone();
    bad.basis.p = sig.basis.q.clone();
    assert!(!verify(params, &pk, &bad, msg.as_bytes(), &mut vr), "P_sig");
    let mut bad = sig.clone();
    bad.basis.q = ec_dbl_iter(&sig.basis.q, 1, &mut bad.curve.clone());
    assert!(
        !verify(params, &pk, &bad, msg.as_bytes(), &mut vr),
        "Q_sig order"
    );
    let mut bad = sig.clone();
    bad.basis.q = EcPoint::from_x(sig.basis.q.x.add(&Fp2::one()));
    assert!(
        !verify(params, &pk, &bad, msg.as_bytes(), &mut vr),
        "Q_sig off-curve"
    );
    // another key
    let sk2: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    assert!(
        !verify(params, &sk2.pk, &sig, msg.as_bytes(), &mut vr),
        "key"
    );

    // more messages: the challenge ideal's Gaussian (split) part is
    // non-trivial for about half of the primes, so several signatures
    // cover both cases
    for i in 0..8u32 {
        let m = format!("{label} message {i}");
        let s = sign::<L, N, ShakeRng>(
            level,
            &sk,
            m.as_bytes(),
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .expect("sign");
        assert!(
            verify(params, &pk, &s, m.as_bytes(), &mut vr),
            "{label}: message {i}"
        );
        assert!(!verify(params, &pk, &s, msg.as_bytes(), &mut vr));
    }
}

/// A wrong degree: the isogeny for a prime q' presented with the salt of q
/// (VerIsogeny with the honest q must reject), and a non-Kani kernel.
fn wrong_degree<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, label: &str) {
    let params = &level.params;
    let mut r = rng(&format!("wrong {label}"));
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let a = params.a();
    let prime = |r: &mut ShakeRng| -> Degree {
        let p = generate_random_prime::<N>(false, a - 1, 64, r).unwrap();
        assert_eq!(p.bitsize() as u32, a);
        let mut d = [0u64; 11];
        p.to_digits(&mut d);
        let mut q = [0u64; MAX_DEGREE_WORDS];
        q.copy_from_slice(&d[..MAX_DEGREE_WORDS]);
        assert_eq!(bit_length(&q), a);
        q
    };
    let q = prime(&mut r);
    let q2 = prime(&mut r);
    let mut st = Id2IsoStats::default();
    let (curve, basis) = gen_isogeny::<L, N>(level, &sk, &q, &mut r, &mut st).unwrap();
    let sig = Signature {
        curve,
        basis,
        salt: [0u8; 64],
        tag: [0u8; 40],
    };
    assert!(
        ver_isogeny(params, &sk.pk, &sig, &q),
        "{label}: honest degree"
    );
    assert!(
        !ver_isogeny(params, &sk.pk, &sig, &q2),
        "{label}: wrong degree"
    );
    // the isogeny of degree q2 (2^a - q2) does not pass for q either
    let (curve2, basis2) = gen_isogeny::<L, N>(level, &sk, &q2, &mut r, &mut st).unwrap();
    let sig2 = Signature {
        curve: curve2,
        basis: basis2,
        salt: [0u8; 64],
        tag: [0u8; 40],
    };
    assert!(ver_isogeny(params, &sk.pk, &sig2, &q2));
    assert!(
        !ver_isogeny(params, &sk.pk, &sig2, &q),
        "{label}: swapped isogeny"
    );
    // a kernel that is not isotropic: swap P_sig and Q_sig
    let mut bad = sig.clone();
    bad.basis.p = sig.basis.q.clone();
    bad.basis.q = sig.basis.p.clone();
    assert!(
        !ver_isogeny(params, &sk.pk, &bad, &q),
        "{label}: non-product codomain"
    );
    // points on the wrong curve: E_sig replaced by E_vk
    let mut bad = sig.clone();
    bad.curve = sk.pk.curve.clone();
    assert!(
        !ver_isogeny(params, &sk.pk, &bad, &q),
        "{label}: wrong curve"
    );
    let _ = Rng::fill(&mut r, &mut [0u8; 1]);
}

macro_rules! salt_prism_tests {
    ($modname:ident, $level:ident, $prime:ident) => {
        mod $modname {
            type P = eclipse_verify::params::$prime;
            const N: usize = eclipse_rs::precomp::$modname::IBZ_NLIMBS;
            #[test]
            fn round_trip() {
                super::round_trip::<P, N>(&eclipse_rs::salt_prism::$level(), stringify!($modname));
            }
            #[test]
            fn wrong_degree() {
                super::wrong_degree::<P, N>(
                    &eclipse_rs::salt_prism::$level(),
                    stringify!($modname),
                );
            }
        }
    };
}

salt_prism_tests!(p324_3, level1, P324_3);
salt_prism_tests!(p500_27, level3, P500_27);
salt_prism_tests!(p664_17, level5, P664_17);

#[cfg(feature = "round2")]
salt_prism_tests!(p248_5, level1_round2, P248_5);
#[cfg(feature = "round2")]
salt_prism_tests!(p376_65, level3_round2, P376_65);
#[cfg(feature = "round2")]
mod p500_27_round2 {
    type P = eclipse_verify::params::P500_27;
    const N: usize = eclipse_rs::precomp::p500_27::IBZ_NLIMBS;
    #[test]
    fn round_trip() {
        super::round_trip::<P, N>(&eclipse_rs::salt_prism::level5_round2(), "p500_27_round2");
    }
    #[test]
    fn wrong_degree() {
        super::wrong_degree::<P, N>(&eclipse_rs::salt_prism::level5_round2(), "p500_27_round2");
    }
}
