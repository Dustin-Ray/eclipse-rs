//! salt-PRISM (ePrint 2026/443, Sections 3.3 and 6, Figure 8), the
//! verifier's side: the public key and signature types, the public-key
//! bytes the hash absorbs, `VerIsogeny` with the pairing degree check, and
//! `Verify`. EUF-CMA only; this is the diffable intermediate before the
//! Section 5 variant. Key generation and signing live in `eclipse-rs`.
//!
//! Torsion: the paper works in `E[2^a]`. The `(2^a, 2^a)`-isogeny chain
//! needs generators of order `2^(a+2)` (two bits above the kernel, as in
//! SQIsign's `HD_EXTRA_TORSION`), so the deterministic basis `(P_vk,
//! Q_vk)`, the matrix `M_sk` and the signature points live in
//! `E[2^(a+2)]`; the pairing check runs on their `[4]`-multiples, which are
//! exactly the paper's `E[2^a]` objects.
//!
//! x-only arithmetic sees points up to sign, so the pairing check accepts
//! `e' = e_vk^(±q)` and `e_vk = e'^(±q)`.

use crate::ec::basis::ec_curve_to_basis_2f_from_hint;
use crate::ec::pairing::weil;
use crate::ec::point::{ec_dbl_iter, test_basis_order_twof};
use crate::ec::{EcBasis, EcCurve, EcPoint};
use crate::fp::{Fp2, FpBackend};
use crate::hash::{hash_to_prime, tag_matches, Degree, HashToPrimeParams, Tag, MAX_SALT_BYTES};
use crate::params::Prime;
use crate::precomp::PrimePrecomp;
use crate::rng::Rng;
use crate::theta::chain::theta_chain_compute_and_eval;
use crate::theta::{ChainMode, ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints};

pub mod encode;
pub use encode::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes,
    PUBLICKEY_BYTES_LEVEL1, PUBLICKEY_BYTES_LEVEL3, PUBLICKEY_BYTES_LEVEL5, SIGNATURE_BYTES_LEVEL1,
    SIGNATURE_BYTES_LEVEL3, SIGNATURE_BYTES_LEVEL5,
};

/// Extra torsion bits above the kernel of the `(2^a, 2^a)`-chain.
pub const EXTRA_TORSION: u32 = 2;

/// Largest encoded public key: two `Fp` elements of 84 bytes and a hint.
pub const MAX_PUBLICKEY_BYTES: usize = 2 * 84 + 1;

/// The level's parameters: the hash-to-prime parameters carry `a`, the
/// salt length and the Miller-Rabin rounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaltPrismParams {
    /// Security parameter.
    pub lambda: u32,
    /// Hash-to-prime parameters (`a = lambda + 64`, `k = 2 lambda`, `t`).
    pub h2p: HashToPrimeParams,
}

impl SaltPrismParams {
    /// These parameters with another salt length (P21 lever 2).
    pub const fn with_salt_bytes(self, salt_bytes: usize) -> Self {
        Self {
            h2p: self.h2p.with_salt_bytes(salt_bytes),
            ..self
        }
    }
    /// These parameters with another tag width (P21 lever 3).
    pub const fn with_tag_bytes(self, tag_bytes: usize) -> Self {
        Self {
            h2p: self.h2p.with_tag_bytes(tag_bytes),
            ..self
        }
    }
    /// `a`, the prime's bit length and the isogeny exponent.
    pub const fn a(&self) -> u32 {
        self.h2p.a
    }
    /// `a + 2`, the torsion the bases and signature points live in.
    pub const fn torsion(&self) -> u32 {
        self.h2p.a + EXTRA_TORSION
    }
}

/// Level I.
pub const LEVEL1: SaltPrismParams = SaltPrismParams {
    lambda: 128,
    h2p: crate::hash::LEVEL1,
};
/// Level III.
pub const LEVEL3: SaltPrismParams = SaltPrismParams {
    lambda: 192,
    h2p: crate::hash::LEVEL3,
};
/// Level V.
pub const LEVEL5: SaltPrismParams = SaltPrismParams {
    lambda: 256,
    h2p: crate::hash::LEVEL5,
};

/// `vk = (E_vk, hint)`.
#[derive(Clone, Debug)]
pub struct PublicKey<L: Prime> {
    /// `E_vk`, with `C = 1`.
    pub curve: EcCurve<L>,
    /// Hint of the deterministic basis of `E_vk[2^(a+2)]`.
    pub hint: u8,
}

impl<L: FpBackend> PublicKey<L> {
    /// The bytes the hash absorbs as `E_vk`: the normalised Montgomery
    /// coefficient followed by the hint (the wire format is P10's).
    pub fn to_bytes<'a>(&self, buf: &'a mut [u8; MAX_PUBLICKEY_BYTES]) -> &'a [u8] {
        let a = self.curve.a.mul(&self.curve.c.inv());
        let enc = a.encode();
        let n = enc.len();
        buf[..n].copy_from_slice(&enc[..]);
        buf[n] = self.hint;
        &buf[..n + 1]
    }
}

/// `sigma = (salt, E_sig, P_sig, Q_sig)`; the difference point is carried
/// for the coefficient encoding of P10.
#[derive(Clone, Debug)]
pub struct Signature<L: Prime> {
    /// `E_sig`, with `C = 1`.
    pub curve: EcCurve<L>,
    /// `(P_sig, Q_sig, P_sig - Q_sig)` of order `2^(a+2)`.
    pub basis: EcBasis<L>,
    /// The salt, `salt_bytes` of it used.
    pub salt: [u8; MAX_SALT_BYTES],
    /// The tag: the high `n` bits of the hash digest, `tag_bytes` used
    /// (the BUFF message binding, wire format v2).
    pub tag: Tag,
}

/// Pairing degree check: `e' = e_vk^(±q)` or `e_vk = e'^(±q)`.
fn degree_check<L: FpBackend>(e_vk: &Fp2<L>, e_prime: &Fp2<L>, q: &[u64]) -> bool {
    let vk_q = e_vk.pow_vartime(q);
    let prime_q = e_prime.pow_vartime(q);
    bool::from(
        vk_q.ct_equal(e_prime)
            | vk_q.inv().ct_equal(e_prime)
            | prime_q.ct_equal(e_vk)
            | prime_q.inv().ct_equal(e_vk),
    )
}

/// `VerIsogeny(sigma, E_vk, q)`: rebuild `(P_vk, Q_vk)`, compute the
/// `(2^a, 2^a)`-isogeny with kernel `<(P_vk, P_sig), (Q_vk, Q_sig)>`,
/// reject unless the codomain is a product, then check the degree by the
/// Weil pairings of `(P_vk, Q_vk)` and of the images of `(P_vk, 0)`,
/// `(Q_vk, 0)` on the first factor.
pub fn ver_isogeny<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    q: &Degree,
) -> bool {
    ver_isogeny_inner(params, pk, sig, q).is_some()
}

fn ver_isogeny_inner<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    q: &Degree,
) -> Option<()> {
    let t = params.torsion();
    if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
        return None;
    }
    let mut e_vk = pk.curve.clone();
    // the deterministic basis of E_vk[2^(a+2)]
    let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint)?;
    ver_isogeny_with_basis_inner(params, pk, &b_vk, sig, q)
}

/// [`ver_isogeny`] with the basis `(P_vk, Q_vk, P_vk - Q_vk)` of
/// `E_vk[2^(a+2)]` given instead of rebuilt from the hint. For
/// cross-validation against an implementation whose deterministic basis
/// convention differs (PRISM_v2's round-2 `TorsionBasisFromHint` picks the
/// other difference point for some curves, the PRISM_v2 cross-check (`tests/salt_prism_xverify.rs`)); a
/// verifier uses [`ver_isogeny`].
pub fn ver_isogeny_with_basis<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    b_vk: &EcBasis<L>,
    sig: &Signature<L>,
    q: &Degree,
) -> bool {
    if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
        return false;
    }
    ver_isogeny_with_basis_inner(params, pk, b_vk, sig, q).is_some()
}

fn ver_isogeny_with_basis_inner<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    b_vk: &EcBasis<L>,
    sig: &Signature<L>,
    q: &Degree,
) -> Option<()> {
    let a = params.a();
    let t = params.torsion();
    if !bool::from(sig.curve.c.ct_is_one()) {
        return None;
    }
    let mut e_vk = pk.curve.clone();
    e_vk.normalize_curve_and_a24();
    let mut e_sig = EcCurve::<L>::from_a(&sig.curve.a)?;
    let b_vk = b_vk.clone();

    // the basis of E_vk[2^(a+2)] and the signature points must have that order
    if !test_basis_order_twof(&b_vk, &e_vk, t as usize) {
        return None;
    }
    if !test_basis_order_twof(&sig.basis, &e_sig, t as usize) {
        return None;
    }

    // the chain, pushing (P_vk, 0), (Q_vk, 0), (P_vk - Q_vk, 0) of order 2^a
    let mut four = |p: &EcPoint<L>| ec_dbl_iter(p, EXTRA_TORSION as usize, &mut e_vk);
    let p4 = four(&b_vk.p);
    let q4 = four(&b_vk.q);
    let pmq4 = four(&b_vk.pmq);
    let push = [
        ThetaCouplePoint::on_e1(p4.clone()),
        ThetaCouplePoint::on_e1(q4.clone()),
        ThetaCouplePoint::on_e1(pmq4.clone()),
    ];
    e_sig.normalize_curve_and_a24();
    let mut e12 = ThetaCoupleCurve {
        e1: e_vk.clone(),
        e2: e_sig,
    };
    let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &sig.basis);
    let out = theta_chain_compute_and_eval(a as u16, &mut e12, &ker, &push, ChainMode::Verify)?;
    let mut e1 = out.codomain.e1;
    let img = |i: usize| out.images[i].as_ref().map(|c| c.p1.clone());
    let (p1, q1, pmq1) = (img(0)?, img(1)?, img(2)?);
    if bool::from(p1.is_zero() | q1.is_zero() | pmq1.is_zero()) {
        return None;
    }

    // the degree check
    let e_vk_pairing = weil(a, &p4, &q4, &pmq4, &mut e_vk);
    let e_prime = weil(a, &p1, &q1, &pmq1, &mut e1);
    let words = params.h2p.words();
    degree_check(&e_vk_pairing, &e_prime, &q[..words]).then_some(())
}

/// `Verify(vk, msg, sigma)` of Figure 8 with the message binding: the
/// recomputed tag must equal the signature's, `q = H(E_vk, msg, salt)`
/// must be in `Primes_a` (Miller-Rabin bases from `rng`) and `VerIsogeny`
/// must accept.
pub fn verify<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    rng: &mut impl Rng,
) -> bool {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut buf);
    let salt = &sig.salt[..params.h2p.salt_bytes];
    let Some((q, tag)) = hash_to_prime(&params.h2p, evk, msg, salt, rng) else {
        return false;
    };
    if !tag_matches(params.h2p.tag_bytes(), &tag, &sig.tag) {
        return false;
    }
    ver_isogeny(params, pk, sig, &q)
}

/// `RandPK(pk, rho)` for salt-PRISM: the derived public key with the hint
/// at `2^(a+2)` (ePrint 2026/2312, Section 9, [`crate::rk`]).
pub fn rand_pk<L: FpBackend + PrimePrecomp>(
    params: &SaltPrismParams,
    pk: &PublicKey<L>,
    rho: &[u8],
) -> Option<PublicKey<L>> {
    crate::rk::rand_pk(params.torsion(), pk, rho)
}
