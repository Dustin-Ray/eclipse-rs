//! Crafted curves on which the reference's entangled-basis search has no
//! solution (the bounded basis search of `ec::basis`): for `A` a square
//! in `F_p^2` with `Re(A^2) = 2`, `z^2 - A^2 i b` lies in `F_p` for every `b`
//! (with `z = 1 + i b`), so it is always a square in `F_p^2` and no `b`
//! puts `-A/(1 + i b)` on the curve. The reference's `TorsionBasisToHint`
//! loops forever there; ours gives up after `BASIS_SEARCH_NQR_CANDIDATES`
//! values and every decoder and `RandPK` fail closed. Both variants, all
//! three levels: public-key decoding, signature decoding with `E_sig`
//! crafted, `RandPK` on a crafted key, all of it well under a second.

use eclipse_verify::ec::basis::{
    ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint, BASIS_SEARCH_NQR_CANDIDATES,
};
use eclipse_verify::ec::EcCurve;
use eclipse_verify::fp::{Fp, Fp2, FpBackend};
use eclipse_verify::params::Prime;
use eclipse_verify::precomp::PrimePrecomp;
use std::time::Instant;

/// `A = sqrt(2 + beta i)`, a square in `F_p^2`, for the smallest `beta` that works.
fn crafted<L: FpBackend>() -> (Fp2<L>, u64) {
    for beta in 1u64..10_000 {
        let mut t = Fp2::<L>::from_small(2);
        t.im = Fp::<L>::from_small(beta);
        if !bool::from(t.is_square()) {
            continue;
        }
        let a = t.sqrt();
        if bool::from(a.sqr().ct_equal(&t))
            && bool::from(a.is_square())
            && EcCurve::<L>::verify_a(&a)
        {
            return (a, beta);
        }
    }
    panic!("no crafted A below beta = 10000");
}

fn level<L: FpBackend + PrimePrecomp>(
    name: &str,
    suf: &eclipse_verify::eclipse::EclipseParams,
    salt: &eclipse_verify::salt_prism::SaltPrismParams,
) {
    let f = <L as Prime>::TWO_ADIC_EXPONENT;
    let (a, beta) = crafted::<L>();
    let t0 = Instant::now();
    // the primitive itself
    let mut e = EcCurve::<L>::from_a(&a).unwrap();
    assert!(
        ec_curve_to_basis_2f_to_hint(&mut e, f, 0).is_none(),
        "{name}: to_hint fails closed"
    );
    // hint 1 = "A is a square, search past 128": the from_hint path searches too
    assert!(
        ec_curve_to_basis_2f_from_hint(&mut e, f, 1).is_none(),
        "{name}: from_hint fails closed"
    );
    // public-key decoders
    let mut pk = a.encode().to_vec();
    pk.push(1);
    assert!(
        eclipse_verify::eclipse::public_key_from_bytes::<L>(suf, &pk).is_none(),
        "{name}: SUF pk"
    );
    // salt-PRISM's public-key decoder does not search; its signature decoder does
    let salt_pk = eclipse_verify::salt_prism::public_key_from_bytes::<L>(&pk).unwrap();
    // RandPK on a crafted key
    assert!(
        eclipse_verify::salt_prism::rand_pk(salt, &salt_pk, b"rho").is_none(),
        "{name}: salt RandPK"
    );
    assert!(
        eclipse_verify::eclipse::rand_pk(suf, &salt_pk, b"rho").is_none(),
        "{name}: SUF RandPK"
    );
    // signature decoders with E_sig crafted (otherwise well-formed bytes)
    let n_suf = eclipse_verify::eclipse::encode::signature_bytes::<L>(suf);
    let mut sig = vec![0u8; n_suf];
    sig[..a.encode().len()].copy_from_slice(&a.encode()[..]);
    sig[a.encode().len()] = 1;
    assert!(
        eclipse_verify::eclipse::signature_from_bytes::<L>(suf, &salt_pk, &sig).is_none(),
        "{name}: SUF sig"
    );
    let n_salt = eclipse_verify::salt_prism::encode::signature_bytes::<L>(salt);
    let mut sig = vec![0u8; n_salt];
    sig[..a.encode().len()].copy_from_slice(&a.encode()[..]);
    sig[a.encode().len()] = 1;
    assert!(
        eclipse_verify::salt_prism::signature_from_bytes::<L>(salt, &sig).is_none(),
        "{name}: salt sig"
    );
    // The search is bounded by construction (BASIS_SEARCH_NQR_CANDIDATES
    // candidates, then it fails closed); that every decoder above returned
    // `None` is the assertion. The elapsed time is printed for the record and
    // is not asserted on: wall-clock bounds are not a test.
    let dt = t0.elapsed();
    eprintln!("{name}: crafted A = sqrt(2 + {beta} i); everything failed closed in {dt:?} ({BASIS_SEARCH_NQR_CANDIDATES} candidates per search)");
}

#[test]
fn level1() {
    level::<eclipse_verify::params::P324_3>(
        "level I",
        &eclipse_verify::eclipse::LEVEL1,
        &eclipse_verify::salt_prism::LEVEL1,
    );
}

#[test]
fn level3() {
    level::<eclipse_verify::params::P500_27>(
        "level III",
        &eclipse_verify::eclipse::LEVEL3,
        &eclipse_verify::salt_prism::LEVEL3,
    );
}

#[test]
fn level5() {
    level::<eclipse_verify::params::P664_17>(
        "level V",
        &eclipse_verify::eclipse::LEVEL5,
        &eclipse_verify::salt_prism::LEVEL5,
    );
}
