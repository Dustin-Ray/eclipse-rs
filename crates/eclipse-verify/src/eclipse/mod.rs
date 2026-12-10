//! ECLIPSE (the strongly unforgeable
//! variant of PRISM, ePrint 2026/443 Section 5, with the salting of
//! Section 6; the README), the verifier's side: parameters,
//! `VerIsogenyStrong` (Algorithm 3 as corrected by the P11 Sage model) and
//! `Verify`. Key generation and signing live in `eclipse_rs::eclipse`. The
//! torsion exponent `e'` is `a + 1` (ePrint 2026/2312, Section 5).
//!
//! The signature isogeny `sigma: E_vk -> E_sig` has prime degree `d =
//! 2^(2e'-1) - s^2`. It is embedded in `F = [[s, -sigma_hat], [sigma, s]]`,
//! an endomorphism of `E_vk x E_sig` with `F_hat F = 2^(2e'-1)`, which
//! factors as `F = Phi_2_hat o omega o Phi_1` with `Phi_1` the `(2^e',
//! 2^e')`-isogeny of kernel `<(P_vk, -P_sig), (Q_vk, -Q_sig)>`, `Phi_2` the
//! same chain one step short (up to the sign `iota`, invisible on the
//! Kummer surface), and `omega` the isomorphism between the codomain of
//! `Phi_1` and that of `Phi_2` (both the same surface `A`, carrying two
//! different level-2 theta structures). `sigma` has degree `d` iff the
//! top-left block of `F` is `[s]`; the paper checks this on `E_vk[p + 1]`
//! and the model showed that its Algorithm 3 (one extra `(2,2)`-step and no
//! `omega`) does not verify honest signatures.
//!
//! What runs here, per ePrint 2026/2312, Section 5:
//!
//! 1. the deterministic basis `(P_vk, Q_vk)` of `E_vk[2^(e'+2)]` from the
//!    hint (two bits above the kernel, as every chain here needs);
//! 2. the chain of `Phi_1` (`e'` steps, every kernel checked), keeping the
//!    structure and the pushed points after `e' - 1` steps (`Phi_2`);
//! 3. `omega`, the isomorphism from the codomain of `Phi_1` to that of
//!    `Phi_2`: on dual theta coordinates the Hadamard transform followed by
//!    the swap of the two middle coordinates, a fixed matrix derived from
//!    the structure of the two chains (ePrint 2026/2312, Appendix A: `omega o Psi_e` is
//!    the endomorphism `sqrt(2)` of `A`, so `Phi_1`'s chain induces the dual
//!    decomposition of `Phi_2`'s, whence the Hadamard, with the two index
//!    bits exchanged, whence the swap); the verifier checks that it carries
//!    the one theta null point to the other and rejects otherwise;
//! 4. the return trip `Phi_2_hat` from `A_2` to `E_vk x E_sig`: by default
//!    the dual of the first `e' - 1` steps evaluated through the surfaces
//!    the forward chain recorded (P24, [`Dual::PullBack`]); on request a
//!    second chain with kernel `Phi_2(E_vk[2^(e'-1)] x 0)` back to a
//!    product identified with `E_vk x E_sig` by the canonical Montgomery
//!    coefficients ([`Dual::SecondChain`], the verifier of P14 to P22);
//! 5. accept iff `F(T, 0) = ±[s] (T, P_sig-image)` for `T` in `{P_vk, Q_vk,
//!    P_vk - Q_vk}` (Kummer points, hence the signs): the top-left block
//!    is then `±[s]` on `E_vk[2^(e'+2)]`, which pins it to `±[s]` since
//!    `(2^(e'+2) - s)^2 > 2^(2e'-1)`, and the bottom-left block agrees
//!    with `sigma` on `E_vk[2^(e'+2)]`, which pins `sigma` itself. This
//!    replaces the paper's basis of `E_vk[p + 1]` and needs no extra points.
//!
//! The canonical sign of Algorithm 2 (step 8) has no counterpart on the
//! Kummer line: `(P_sig, Q_sig)` and `(-P_sig, -Q_sig)` are the same
//! x-only data, so the representation is unique here up to the sign that
//! the coefficient encoding of P15 fixes.

use crate::ec::basis::ec_curve_to_basis_2f_from_hint;
use crate::ec::normalize::ec_theta_to_montgomery;
use crate::ec::pairing::{weil, DlogTable};
use crate::ec::point::{ec_dbl_iter, ec_mul, test_basis_order_twof};
use crate::ec::{EcBasis, EcCurve, MAX_ORDER_WORDS};
use crate::fp::{Fp2, FpBackend};
use crate::hash::{bit_length, tag_matches, Degree, Tag};
pub use crate::hsquares::Bases;
use crate::hsquares::{hash_to_squares_with, HashSquaresParams};
use crate::params::{Chain, P324_3, P374_117, P500_27, P664_17};
use crate::precomp::PrimePrecomp;
use crate::rng::Rng;
use crate::salt_prism::encode::inv_mod_2exp;
use crate::salt_prism::encode::MAX_SIGNATURE_BYTES;
pub use crate::salt_prism::{PublicKey, Signature, MAX_PUBLICKEY_BYTES};
use crate::theta::chain::{
    proj_equal_choice, theta_chain_from_structure, theta_chain_two_stage,
    theta_chain_two_stage_recorded, ChainStage, DualCache,
};
#[cfg(feature = "omega-search")]
use crate::theta::group;
use crate::theta::group::ThetaChange;
use crate::theta::{ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints, ThetaPoint};

pub mod encode;
pub use encode::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes,
    signature_from_bytes_with_table, signature_to_bytes, PUBLICKEY_BYTES_LEVEL1,
    PUBLICKEY_BYTES_LEVEL3, PUBLICKEY_BYTES_LEVEL5, SIGNATURE_BYTES_LEVEL1, SIGNATURE_BYTES_LEVEL3,
    SIGNATURE_BYTES_LEVEL5,
};

/// Extra torsion bits above the kernel of the chains.
pub const EXTRA_TORSION: u32 = 2;

/// The level's parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EclipseParams {
    /// Security parameter.
    pub lambda: u32,
    /// `Hsquares` parameters: `e'`, the salt length, the Miller-Rabin rounds.
    pub hsq: HashSquaresParams,
}

impl EclipseParams {
    /// `e'`, the torsion exponent of the kernel.
    pub const fn ep(&self) -> u32 {
        self.hsq.ep
    }
    /// These parameters with another salt length (P21 lever 2).
    pub const fn with_salt_bytes(self, salt_bytes: usize) -> Self {
        Self {
            hsq: self.hsq.with_salt_bytes(salt_bytes),
            ..self
        }
    }
    /// These parameters with another tag width (P21 lever 3).
    pub const fn with_tag_bytes(self, tag_bytes: usize) -> Self {
        Self {
            hsq: self.hsq.with_tag_bytes(tag_bytes),
            ..self
        }
    }
    /// `e' + 2`, the torsion the bases and signature points live in.
    pub const fn torsion(&self) -> u32 {
        self.hsq.ep + EXTRA_TORSION
    }
}

/// Level I.
pub const LEVEL1: EclipseParams = EclipseParams {
    lambda: 128,
    hsq: crate::hsquares::LEVEL1,
};
/// Level III.
pub const LEVEL3: EclipseParams = EclipseParams {
    lambda: 192,
    hsq: crate::hsquares::LEVEL3,
};
/// Level V.
pub const LEVEL5: EclipseParams = EclipseParams {
    lambda: 256,
    hsq: crate::hsquares::LEVEL5,
};

/// A NIST level as a type: the prime carrying ECLIPSE's parameters, so that
/// the level is a type parameter (`PublicKey<Level1>`, `Signature<Level3>`)
/// and no parameter value travels with the calls. The three round-3 primes
/// implement it with [`LEVEL1`], [`LEVEL3`] and [`LEVEL5`], and
/// [`Chain`] of each with the chain profile's parameters.
///
/// ```
/// use eclipse_verify::params::Level1;
/// use eclipse_verify::rng::Rng;
/// use eclipse_verify::eclipse::{PublicKey, Signature};
///
/// fn check(pk: &[u8], sig: &[u8], msg: &[u8], rng: &mut impl Rng) -> bool {
///     let Some(pk) = PublicKey::<Level1>::from_bytes(pk) else { return false };
///     let Some(sig) = Signature::<Level1>::from_bytes(&pk, sig) else { return false };
///     pk.verify(msg, &sig, rng)
/// }
/// # let mut rng = eclipse_verify::rng::ShakeRng::new(b"doctest", b"rng");
/// # assert!(!check(&[0u8; 83], &[0u8; 206], b"msg", &mut rng));
/// ```
pub trait SufLevel: FpBackend + PrimePrecomp {
    /// The level's parameters.
    const PARAMS: EclipseParams;
}

impl SufLevel for P324_3 {
    const PARAMS: EclipseParams = LEVEL1;
}
impl SufLevel for P500_27 {
    const PARAMS: EclipseParams = LEVEL3;
}
impl SufLevel for P664_17 {
    const PARAMS: EclipseParams = LEVEL5;
}
impl SufLevel for P374_117 {
    const PARAMS: EclipseParams = LEVEL1;
}
impl SufLevel for Chain<P374_117> {
    const PARAMS: EclipseParams = LEVEL1_CHAIN;
}
impl SufLevel for Chain<P324_3> {
    const PARAMS: EclipseParams = LEVEL1_CHAIN;
}
impl SufLevel for Chain<P500_27> {
    const PARAMS: EclipseParams = LEVEL3_CHAIN;
}
impl SufLevel for Chain<P664_17> {
    const PARAMS: EclipseParams = LEVEL5_CHAIN;
}

impl<L: SufLevel> PublicKey<L> {
    /// Strict decoder of the wire format (83 / 129 / 169 bytes): the
    /// canonical coefficient and the hint, [`public_key_from_bytes`] at the
    /// level's parameters.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        public_key_from_bytes::<L>(&L::PARAMS, bytes)
    }

    /// `Verify(vk, msg, sigma)` at the level's parameters ([`verify`]) under
    /// [`VerifyOptions::DEFAULT`]: the Miller-Rabin bases of the degree
    /// test are derived from the digest and `rng` is not read
    /// ([`crate::rng::NoRng`] will do).
    pub fn verify(&self, msg: &[u8], sig: &Signature<L>, rng: &mut impl Rng) -> bool {
        verify::<L>(&L::PARAMS, self, sig, msg, rng, &mut VerifyStats::default())
    }

    /// [`PublicKey::verify`] under `opts` ([`verify_with`]): the shipped
    /// options read no RNG; under the `random-bases` feature
    /// [`VerifyOptions::RANDOM`] draws the bases of the degree test from
    /// `rng` (18 / 28 / 38 rounds).
    pub fn verify_with(
        &self,
        msg: &[u8],
        sig: &Signature<L>,
        rng: &mut impl Rng,
        opts: &VerifyOptions,
    ) -> bool {
        verify_with::<L>(
            &L::PARAMS,
            self,
            sig,
            msg,
            rng,
            opts,
            &mut VerifyStats::default(),
        )
    }

    /// `RandPK(vk, rho)`: the derived public key, from public data alone
    /// ([`rand_pk`]).
    pub fn randomise(&self, rho: &[u8]) -> Option<Self> {
        rand_pk::<L>(&L::PARAMS, self, rho)
    }

    /// The per-key work done once, for a verifier that sees many signatures
    /// under this key ([`PreparedPublicKey::new`]).
    pub fn prepare(&self) -> Option<PreparedPublicKey<L>> {
        PreparedPublicKey::new(&L::PARAMS, self)
    }
}

impl<L: SufLevel> Signature<L> {
    /// The wire format (206 / 300 / 388 bytes), written to the front of
    /// `buf` ([`signature_to_bytes`]).
    pub fn to_bytes<'a>(&self, buf: &'a mut [u8; MAX_SIGNATURE_BYTES]) -> Option<&'a [u8]> {
        let n = signature_to_bytes::<L>(&L::PARAMS, self, buf)?;
        Some(&buf[..n])
    }

    /// Strict decoder of the wire format; it takes the public key because
    /// the fourth coefficient is recovered from pairings on the key's basis
    /// ([`signature_from_bytes`]).
    pub fn from_bytes(pk: &PublicKey<L>, bytes: &[u8]) -> Option<Self> {
        signature_from_bytes::<L>(&L::PARAMS, pk, bytes)
    }
}

impl<L: SufLevel> PreparedPublicKey<L> {
    /// Verification from the signature's bytes under the prepared key
    /// ([`verify_bytes_prepared`]).
    pub fn verify_bytes(&self, msg: &[u8], signature: &[u8], rng: &mut impl Rng) -> bool {
        verify_bytes_prepared::<L>(
            &L::PARAMS,
            self,
            msg,
            signature,
            rng,
            &mut VerifyStats::default(),
        )
    }

    /// [`PreparedPublicKey::verify_bytes`] under `opts`
    /// ([`verify_bytes_prepared_with`]).
    pub fn verify_bytes_with(
        &self,
        msg: &[u8],
        signature: &[u8],
        rng: &mut impl Rng,
        opts: &VerifyOptions,
    ) -> bool {
        verify_bytes_prepared_with::<L>(
            &L::PARAMS,
            self,
            msg,
            signature,
            rng,
            opts,
            &mut VerifyStats::default(),
        )
    }
}

/// The chain profile, level I (P25): the default's prime,
/// encoding and verifier with `e' = 169` instead of `193`, for a signer
/// that issues at most `N_sign = 2^40` signatures per key (the digest term
/// of the salted proof, `e' - 1 >= lambda + log2 N_sign`; PRISM Remark 14
/// sanctions the smaller exponent). Chains of 169 + 168 steps, signatures
/// of 197 bytes, 22 Miller-Rabin rounds; own known-answer tests. Opt-in:
/// a verifier accepts a chain-profile signature only when given these
/// parameters.
pub const LEVEL1_CHAIN: EclipseParams = EclipseParams {
    lambda: 128,
    hsq: crate::hsquares::LEVEL1_CHAIN,
};
/// The chain profile, level III (`e' = 233`; parameters only, no KAT yet).
pub const LEVEL3_CHAIN: EclipseParams = EclipseParams {
    lambda: 192,
    hsq: crate::hsquares::LEVEL3_CHAIN,
};
/// The chain profile, level V (`e' = 297`; parameters only, no KAT yet).
pub const LEVEL5_CHAIN: EclipseParams = EclipseParams {
    lambda: 256,
    hsq: crate::hsquares::LEVEL5_CHAIN,
};

/// Counters of one verification, for the record (the paper's Table 4 has
/// no SUF numbers).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VerifyStats {
    /// `(2,2)`-steps of `Phi_1` (which contains `Phi_2`).
    pub forward_steps: u32,
    /// Steps of the return trip: the dual of `Phi_2` evaluated step by step
    /// through the recorded surfaces (P24: `e' - 2` generic duals and the
    /// dual of the gluing), or the `e' - 1` steps of the second chain
    /// ([`Dual::SecondChain`]).
    pub dual_steps: u32,
    /// Candidates tested for `omega`: 1 in the shipped verifier, which
    /// tries the derived constant only; with the `omega-search` feature
    /// (tests only) the number tested up to the deciding one.
    pub omega_candidates: u32,
    /// Candidates that carried the null point of `A_1` to that of `A_2`
    /// and were tried on the carried points: 1 or 0 in the shipped
    /// verifier.
    pub omega_matches: u32,
    /// The last step reached (1 `s` shape, 2 curves, 3 bases, 4 canonical
    /// models, 5 forward chain, 6 `omega`, then with the pull-back 7
    /// recorded null points all non-zero, 8 return trip, 9 the gluing's
    /// null point non-zero; with the second chain 7 its kernel ordered by
    /// the 2-torsion patterns, 8 the chain and its splitting, 9 the product
    /// identified with `E_vk x E_sig`; 10 point comparison, 11 accepted).
    pub stage: u8,
}

/// How the verifier evaluates `Phi_2_hat`, the return trip from `A_2` to
/// `E_vk x E_sig`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Dual {
    /// The dual of the forward chain's first `e' - 1` steps, evaluated
    /// through the surfaces that chain recorded on the way out (P24; what
    /// ships). No second kernel and no codomain arithmetic.
    #[default]
    PullBack,
    /// A second `(2^(e'-1), 2^(e'-1))`-chain from `A_2` with kernel
    /// `Phi_2(E_vk[2^(e'-1)] x 0)` (the doubled carried points, ordered by
    /// their 2-torsion patterns), ending with the splitting into canonical
    /// Montgomery models, which are identified with `E_vk` and `E_sig` by
    /// their coefficients, in either order: the second chain of
    /// salt-PRISM's Section 5 and the verifier shipped before P24. The
    /// constant `omega` is applied as in the pull-back (the carried points
    /// must be moved from `A_1` to `A_2` either way); what differs is how
    /// the dual is evaluated. About the forward chain's cost again.
    SecondChain,
}

/// The verifier's options: how the return trip is evaluated, and where
/// the Miller-Rabin bases come from. What ships derives the bases from
/// the digest (`Bases::Derived`, `lambda / 2` rounds, no RNG read, the
/// same verdict for every verifier; ePrint 2026/2312, Section 5), with
/// the pull-back ([`Self::DEFAULT`], what [`verify`] runs) or a second
/// chain. Bases from the caller's RNG (`Bases::Random`, 18 / 28 / 38
/// rounds) exist only under the non-default `random-bases` feature: a
/// verdict that depends on local randomness is not a verifier of the
/// scheme.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VerifyOptions {
    /// The bases of the membership test on `d`.
    bases: Bases,
    /// The evaluation of `Phi_2_hat`.
    pub dual: Dual,
}

impl VerifyOptions {
    /// Bases derived from the digest (`lambda / 2` rounds), the pull-back:
    /// what [`verify`] runs.
    pub const DEFAULT: Self = Self {
        bases: Bases::Derived,
        dual: Dual::PullBack,
    };
    /// The same as [`Self::DEFAULT`]: a verifier that reads no RNG and
    /// gives every verifier the same verdict.
    pub const DETERMINISTIC: Self = Self::DEFAULT;
    /// Random bases from the caller's RNG (18 / 28 / 38 rounds), the
    /// pull-back: the random-bases cost model, not shipped.
    #[cfg(feature = "random-bases")]
    pub const RANDOM: Self = Self {
        bases: Bases::Random,
        dual: Dual::PullBack,
    };
    /// Random bases, the return trip by a second chain; not shipped.
    #[cfg(feature = "random-bases")]
    pub const SECOND_CHAIN: Self = Self {
        bases: Bases::Random,
        dual: Dual::SecondChain,
    };
    /// The bases of the membership test on `d`.
    pub const fn bases(&self) -> Bases {
        self.bases
    }
    /// These options with the bases derived from the digest.
    pub const fn derived_bases(self) -> Self {
        Self {
            bases: Bases::Derived,
            ..self
        }
    }
    /// These options with the bases drawn from the caller's RNG; not
    /// shipped.
    #[cfg(feature = "random-bases")]
    pub const fn random_bases(self) -> Self {
        Self {
            bases: Bases::Random,
            ..self
        }
    }
    /// These options with the return trip by a second chain.
    pub const fn second_chain(self) -> Self {
        Self {
            dual: Dual::SecondChain,
            ..self
        }
    }
}

/// The membership test of `Verify`: `s = H(E_vk, msg, salt)`, `d` and the
/// tag if `s` is in `Squares_e'` under the profile `bases`. `evk` is the
/// encoded key, whose coefficient (all but the hint byte) seeds the derived
/// bases.
fn membership(
    params: &EclipseParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
    bases: Bases,
    rng: &mut impl Rng,
) -> Option<(Degree, Degree, Tag)> {
    let coefficient = &evk[..evk.len().saturating_sub(1)];
    hash_to_squares_with(&params.hsq, coefficient, evk, msg, salt, bases, rng)
}

/// The sign pattern of a 2-torsion theta point `t` (dual coordinates) of
/// the structure with dual null point `n`: `1` for `(x, -y, z, -t)`, `2`
/// for `(x, y, -z, -t)`, `3` for `(x, -y, -z, t)`, `0` for none. Orders the
/// second chain's kernel ([`Dual::SecondChain`]).
fn two_torsion_pattern<L: FpBackend>(t: &ThetaPoint<L>, n: &ThetaPoint<L>) -> u8 {
    let same = |a: &Fp2<L>, b: &Fp2<L>| bool::from(a.mul(&n.x).ct_equal(&t.x.mul(b)));
    let (sy, sz, st) = (same(&t.y, &n.y), same(&t.z, &n.z), same(&t.t, &n.t));
    let (ny, nz, nt) = (
        same(&t.y, &n.y.neg()),
        same(&t.z, &n.z.neg()),
        same(&t.t, &n.t.neg()),
    );
    if ny && sz && nt {
        1
    } else if sy && nz && nt {
        2
    } else if ny && nz && st {
        3
    } else {
        0
    }
}

/// An element of the group `G` of changes of level-2 theta structure, as
/// it acts on dual theta coordinates ([`crate::theta::group`]).
pub type Omega = ThetaChange;

/// `omega` on dual theta coordinates: the Hadamard transform followed by
/// the swap of the two middle coordinates (ePrint 2026/2312, Appendix A;
/// derived, and checked against the derivation by `tests/omega_derived.rs`
/// and `sage/omega_derive.sage`). The verifier applies it and rejects
/// when it does not carry the null point of `A_1` to that of `A_2`; it
/// is the element of `G` the honest chains produce (Section 4, the
/// completeness lemma, proved from the lemma of Appendix A).
pub const OMEGA: Omega =
    Omega::from_codes([[1, 1, 1, 1], [1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 1]]);

/// The candidates for `omega` in the order the verifier tries them. The
/// shipped verifier tries `first` (the derived constant, [`OMEGA`]) only.
#[cfg(not(feature = "omega-search"))]
fn omega_candidates(first: &Omega) -> impl Iterator<Item = Omega> + '_ {
    core::iter::once(*first)
}

/// The candidates for `omega` under the `omega-search` feature (tests
/// only, not shipped): `first`, then every element of `G`.
#[cfg(feature = "omega-search")]
fn omega_candidates(first: &Omega) -> impl Iterator<Item = Omega> + '_ {
    core::iter::once(*first).chain(group::iter())
}

/// Projective equality of theta points (every pair of coordinates
/// cross-multiplied, so a zero first coordinate is handled).
pub fn proj_equal<L: FpBackend>(a: &ThetaPoint<L>, b: &ThetaPoint<L>) -> bool {
    bool::from(proj_equal_choice(a, b))
}

/// The first candidate with `omega(from) = to` projectively, with the
/// number of candidates tested: the derived [`OMEGA`] alone in the
/// shipped verifier, then the elements of `G` in order under the
/// `omega-search` feature. The verifier's stage 6 runs the same search.
pub fn find_omega<L: FpBackend>(from: &ThetaPoint<L>, to: &ThetaPoint<L>) -> Option<(Omega, u32)> {
    let mut tested = 0u32;
    for g in omega_candidates(&OMEGA) {
        tested += 1;
        if proj_equal(&g.apply(from), to) {
            return Some((g, tested));
        }
    }
    None
}

/// Whether `curve` is in canonical Montgomery form (the coefficient the
/// theta splitting produces, the largest of the six): recomputed from an
/// order-4 multiple of a basis point not above `(0, 0)` (at most one of
/// `P`, `Q`, `P - Q` has its 2-torsion multiple there). The codomains of
/// the chains are compared with `E_vk` and `E_sig` by this coefficient.
/// Public as a building block for the profiler and the tests' reference
/// verifier.
pub fn is_canonical<L: FpBackend>(
    curve: &mut EcCurve<L>,
    basis: &EcBasis<L>,
    torsion: u32,
) -> bool {
    for pt in [&basis.p, &basis.q, &basis.pmq] {
        let four = ec_dbl_iter(pt, (torsion - 2) as usize, curve);
        let two = ec_dbl_iter(&four, 1, curve);
        if bool::from(two.x.ct_is_zero()) {
            continue;
        }
        return match ec_theta_to_montgomery(&four) {
            Some((canonical, _)) => bool::from(canonical.a.ct_equal(&curve.a)),
            None => false,
        };
    }
    false
}

/// `VerIsogenyStrong(vk, (E_sig, P_sig, Q_sig), s)`: see the module
/// documentation. `s` is the accepted `Hsquares` output.
pub fn ver_isogeny_strong<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    stats: &mut VerifyStats,
) -> bool {
    ver_isogeny_strong_inner(params, pk, sig, s, Dual::PullBack, &OMEGA, stats).is_some()
}

/// [`ver_isogeny_strong`] with the return trip evaluated as `dual` says.
pub fn ver_isogeny_strong_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    dual: Dual,
    stats: &mut VerifyStats,
) -> bool {
    ver_isogeny_strong_inner(params, pk, sig, s, dual, &OMEGA, stats).is_some()
}

/// [`ver_isogeny_strong_with`] with `first` tried for `omega` before the
/// elements of `G`, in place of the derived constant. For the tests that
/// force the enumeration (the `omega-search` feature); the verifier
/// always passes [`OMEGA`].
#[cfg(feature = "omega-search")]
#[doc(hidden)]
pub fn ver_isogeny_strong_with_first<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    dual: Dual,
    first: &Omega,
    stats: &mut VerifyStats,
) -> bool {
    ver_isogeny_strong_inner(params, pk, sig, s, dual, first, stats).is_some()
}

fn ver_isogeny_strong_inner<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    dual: Dual,
    first: &Omega,
    stats: &mut VerifyStats,
) -> Option<()> {
    let ep = params.ep();
    let t = params.torsion();
    let sw = params.hsq.s_words();
    stats.stage = 1;
    if bit_length(&s[..sw]) >= ep || s[0] & 1 == 0 {
        return None;
    }
    stats.stage = 2;
    if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
        return None;
    }
    let mut e_vk = pk.curve.clone();
    // the deterministic basis of E_vk[2^(e'+2)] of that order, canonical model
    stats.stage = 3;
    let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint)?;
    if !test_basis_order_twof(&b_vk, &e_vk, t as usize) {
        return None;
    }
    stats.stage = 4;
    if !is_canonical(&mut e_vk, &b_vk, t) {
        return None;
    }
    ver_isogeny_strong_core(params, &mut e_vk, &b_vk, sig, s, true, dual, first, stats)
}

/// The verification with the public key's side done (`e_vk` normalised,
/// `b_vk` its hint basis of order `2^(e'+2)`, canonical model checked).
/// With `check_sig` the signature's curve and basis are checked as the
/// strict decoder checks them (order, canonical model); a caller that has
/// just decoded the signature passes `false`. `dual` picks the return
/// trip; `first` is the candidate for `omega` tried before `G`.
#[allow(clippy::too_many_arguments)]
fn ver_isogeny_strong_core<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    e_vk: &mut EcCurve<L>,
    b_vk: &EcBasis<L>,
    sig: &Signature<L>,
    s: &Degree,
    check_sig: bool,
    dual: Dual,
    first: &Omega,
    stats: &mut VerifyStats,
) -> Option<()> {
    let ep = params.ep();
    let t = params.torsion();
    let sw = params.hsq.s_words();
    stats.stage = 2;
    if !bool::from(sig.curve.c.ct_is_one()) {
        return None;
    }
    let mut e_sig = EcCurve::<L>::from_a(&sig.curve.a)?;
    let b_sig = sig.basis.clone();
    stats.stage = 3;
    if check_sig && !test_basis_order_twof(&b_sig, &e_sig, t as usize) {
        return None;
    }
    stats.stage = 4;
    if check_sig && !is_canonical(&mut e_sig, &b_sig, t) {
        return None;
    }
    e_sig.normalize_curve_and_a24();
    stats.stage = 5;

    // Phi_1 (e' steps) with the snapshot after e' - 1 steps (Phi_2),
    // pushing ([u] P_vk, 0), ([u] Q_vk, 0), ([u] (P_vk - Q_vk), 0) with
    // u = s^-1 mod 2^t (P26 item 4): F is Z-linear and the bases have order
    // 2^t, so F([u] T, 0) = ±(T, T_sig) exactly when F(T, 0) = ±([s] T,
    // [s] T_sig), and the expected images at the end are the bases
    // themselves, three ladders in place of six. The return trip's data is
    // recorded on the way (P24).
    let mut s_scalar = [0u64; MAX_ORDER_WORDS];
    s_scalar[..sw].copy_from_slice(&s[..sw]);
    let u = inv_mod_2exp(&s_scalar, t)?; // s is odd
    let tw = (t as usize).div_ceil(64);
    let push = [
        ThetaCouplePoint::on_e1(ec_mul(&b_vk.p, &u[..tw], t as usize, e_vk)),
        ThetaCouplePoint::on_e1(ec_mul(&b_vk.q, &u[..tw], t as usize, e_vk)),
        ThetaCouplePoint::on_e1(ec_mul(&b_vk.pmq, &u[..tw], t as usize, e_vk)),
    ];
    let mut e12 = ThetaCoupleCurve {
        e1: e_vk.clone(),
        e2: e_sig.clone(),
    };
    let ker = ThetaKernelCouplePoints::from_bases(b_vk, &b_sig);
    match dual {
        Dual::PullBack => pull_back_trip(ep, &mut e12, &ker, &push, b_vk, &b_sig, first, stats),
        Dual::SecondChain => second_chain_trip(
            ep, &mut e12, &ker, &push, e_vk, &e_sig, b_vk, &b_sig, first, stats,
        ),
    }
}

/// Stage 6, `omega`: whether `omega` carries the null point of `A_1` (the
/// codomain of `Phi_1`, `fin`) to that of `A_2` (`mid`), counted in
/// `stats`. The trips try `first` (the derived constant, which every
/// honest signature satisfies, ePrint 2026/2312 Appendix A) and reject
/// when it does not carry the null point over or the point checks fail
/// under it; under the `omega-search` feature (tests only) every element
/// of `G` is tried after it. After the verdict `omega_candidates` is the
/// number tested up to the deciding one and `omega_matches` the number
/// tried on the points.
fn omega_matches<L: FpBackend>(
    omega: &Omega,
    n_fin: &ThetaPoint<L>,
    n_mid: &ThetaPoint<L>,
    stats: &mut VerifyStats,
) -> bool {
    stats.omega_candidates += 1;
    let hit = proj_equal(&omega.apply(n_fin), n_mid);
    stats.omega_matches += hit as u32;
    hit
}

/// The forward chain and the return trip by pull-back ([`Dual::PullBack`]).
#[allow(clippy::too_many_arguments)]
fn pull_back_trip<L: FpBackend>(
    ep: u32,
    e12: &mut ThetaCoupleCurve<L>,
    ker: &ThetaKernelCouplePoints<L>,
    push: &[ThetaCouplePoint<L>; 3],
    b_vk: &EcBasis<L>,
    b_sig: &EcBasis<L>,
    first: &Omega,
    stats: &mut VerifyStats,
) -> Option<()> {
    let mut cache = DualCache::<L>::new();
    let (mid, fin): (ChainStage<L>, ChainStage<L>) =
        theta_chain_two_stage_recorded(ep as u16, e12, ker, push, &mut cache)?;
    stats.forward_steps = ep;
    let n_fin = fin.structure.dual_null_point();
    let n_mid = mid.structure.dual_null_point();
    let vk_pts = [&b_vk.p, &b_vk.q, &b_vk.pmq];
    let sig_pts = [&b_sig.p, &b_sig.q, &b_sig.pmq];
    stats.stage = 6;
    for omega in omega_candidates(first) {
        if !omega_matches(&omega, &n_fin, &n_mid, stats) {
            continue;
        }
        stats.stage = 7;
        // the return trip (P24): Phi_2_hat = Phi_2'_hat o iota is the dual
        // of the first e' - 1 steps of the forward chain, evaluated step by
        // step through the surfaces that chain recorded on the way out
        // (each step back is `H(q^2) / theta(0)` of the previous surface,
        // no kernel and no codomain arithmetic). The formulas divide by
        // the recorded null points, so a zero coordinate anywhere (an
        // intermediate product of elliptic curves, not excluded by the
        // forward checks) is a rejection.
        if !cache.all_nonzero() {
            return None;
        }
        let mut moved: [ThetaPoint<L>; 3] = core::array::from_fn(|i| omega.apply(&fin.points[i]));
        cache.pull_back(&mut moved);
        stats.dual_steps = ep - 1;
        stats.stage = 8;

        // the last step back is the dual of the gluing, onto E_vk x E_sig
        // in the coordinates the gluing adapted to its kernel, so the
        // codomain is the domain itself, factors in order, no splitting
        // and no canonical form to recover
        stats.stage = 9;
        // F([u] T, 0) = ±(T, image of T under [s^-1] sigma) on the Kummer
        // lines: the expected images are the two bases; a failure rejects
        // (under the omega-search feature the next match is tried)
        let accepted = (0..3).all(|i| {
            let expected = ThetaCouplePoint::new(vk_pts[i].clone(), sig_pts[i].clone());
            cache.gluing_dual_equals(&moved[i], &expected)
        });
        if accepted {
            stats.stage = 11;
            return Some(());
        }
    }
    None
}

/// The forward chain and the return trip by a second chain
/// ([`Dual::SecondChain`]): the verifier of P14 to P22, with the carried
/// points `([u] T, 0)` of P26 so that the expected images are the bases.
#[allow(clippy::too_many_arguments)]
fn second_chain_trip<L: FpBackend>(
    ep: u32,
    e12: &mut ThetaCoupleCurve<L>,
    ker: &ThetaKernelCouplePoints<L>,
    push: &[ThetaCouplePoint<L>; 3],
    e_vk: &EcCurve<L>,
    e_sig: &EcCurve<L>,
    b_vk: &EcBasis<L>,
    b_sig: &EcBasis<L>,
    first: &Omega,
    stats: &mut VerifyStats,
) -> Option<()> {
    let (mut mid, fin): (ChainStage<L>, ChainStage<L>) =
        theta_chain_two_stage(ep as u16, e12, ker, push)?;
    stats.forward_steps = ep;
    let n_fin = fin.structure.dual_null_point();
    let n_mid = mid.structure.dual_null_point();

    // the kernel of Phi_2_hat is Phi_2(E_vk[2^(e'-1)] x 0): the doubled
    // carried points, of order 2^(e'+1), two of which generate it; the
    // chain takes them in the order of their 2-torsion patterns on A_2
    let n_dual = (ep - 1) as u16;
    let d: [ThetaPoint<L>; 3] = core::array::from_fn(|i| mid.structure.double(&mid.points[i]));
    let mut pattern1 = None;
    let mut pattern2 = None;
    for (i, di) in d.iter().enumerate() {
        let t2 = mid.structure.double_iter(di, n_dual + 1);
        match two_torsion_pattern(&t2, &n_mid) {
            1 => pattern1 = Some(i),
            2 => pattern2 = Some(i),
            _ => {}
        }
    }
    let vk_pts = [&b_vk.p, &b_vk.q, &b_vk.pmq];
    let sig_pts = [&b_sig.p, &b_sig.q, &b_sig.pmq];
    stats.stage = 6;
    for omega in omega_candidates(first) {
        if !omega_matches(&omega, &n_fin, &n_mid, stats) {
            continue;
        }
        let (Some(k1), Some(k2)) = (pattern1, pattern2) else {
            return None;
        };
        stats.stage = 7;

        // the second chain: e' - 1 steps from A_2, the carried points moved
        // there by omega, every kernel checked, the codomain split into
        // canonical Montgomery models
        let moved: [ThetaPoint<L>; 3] = core::array::from_fn(|i| omega.apply(&fin.points[i]));
        let mut progress = 0u16;
        let Some(out) = theta_chain_from_structure(
            n_dual,
            &mid.structure,
            &d[k1],
            &d[k2],
            &moved,
            false,
            &mut progress,
        ) else {
            continue;
        };
        stats.dual_steps = ep - 1;
        stats.stage = 8;

        // the product is E_vk x E_sig, in either order, by the canonical
        // coefficients (the decoder excludes j in {0, 1728}, so equal
        // coefficients are equal models up to [-1], invisible on x)
        let (e3, e4) = (&out.codomain.e1, &out.codomain.e2);
        let straight = bool::from(e3.a.ct_equal(&e_vk.a) & e4.a.ct_equal(&e_sig.a));
        let swapped = bool::from(e3.a.ct_equal(&e_sig.a) & e4.a.ct_equal(&e_vk.a));
        if !straight && !swapped {
            continue;
        }
        stats.stage = 9;

        // F([u] T, 0) = ±(T, T_sig) on the Kummer lines; a failure rejects
        // (under the omega-search feature the next match is tried)
        let accepted = (0..3).all(|i| {
            let Some(img) = out.images[i].as_ref() else {
                return false;
            };
            let (on_vk, on_sig) = if straight {
                (&img.p1, &img.p2)
            } else {
                (&img.p2, &img.p1)
            };
            !bool::from(on_vk.is_zero() | on_sig.is_zero())
                && bool::from(on_vk.ct_equal(vk_pts[i]) & on_sig.ct_equal(sig_pts[i]))
        });
        if accepted {
            stats.stage = 11;
            return Some(());
        }
    }
    None
}

/// A public key with the work every verification under it repeats done
/// once (P25): the curve normalised, the deterministic basis of
/// `E_vk[2^(e'+2)]` with its order tested and the canonical model checked,
/// the discrete-logarithm table of its Weil pairing `e(P_vk, Q_vk)` (the
/// decoder's anchor for the omitted coefficient), and the encoded key the
/// hash absorbs. About 3 megacycles at level I, saved from every decoding
/// and every verification under the key. Roughly 35 / 60 KB at levels I /
/// V, on the stack (the crate allocates nothing).
pub struct PreparedPublicKey<L: FpBackend> {
    pk: PublicKey<L>,
    curve: EcCurve<L>,
    basis: EcBasis<L>,
    dlog: DlogTable<L>,
    evk: [u8; MAX_PUBLICKEY_BYTES],
    evk_len: usize,
}

impl<L: FpBackend + PrimePrecomp> PreparedPublicKey<L> {
    /// Prepare `pk`. `None` if the key is malformed: coefficient not a valid
    /// curve, `C != 1`, basis not of order `2^(e'+2)`, model not canonical,
    /// or the pairing not primitive.
    pub fn new(params: &EclipseParams, pk: &PublicKey<L>) -> Option<Self> {
        let t = params.torsion();
        if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
            return None;
        }
        let mut curve = pk.curve.clone();
        let basis = ec_curve_to_basis_2f_from_hint(&mut curve, t, pk.hint)?;
        if !test_basis_order_twof(&basis, &curve, t as usize) {
            return None;
        }
        if !is_canonical(&mut curve, &basis, t) {
            return None;
        }
        let z_vk = weil(t, &basis.p, &basis.q, &basis.pmq, &mut curve);
        let dlog = DlogTable::new(&z_vk, t)?;
        let mut evk = [0u8; MAX_PUBLICKEY_BYTES];
        let evk_len = pk.to_bytes(&mut evk).len();
        Some(Self {
            pk: pk.clone(),
            curve,
            basis,
            dlog,
            evk,
            evk_len,
        })
    }

    /// The key.
    pub fn public_key(&self) -> &PublicKey<L> {
        &self.pk
    }

    /// The encoded key, as the hash absorbs it.
    pub fn encoded(&self) -> &[u8] {
        &self.evk[..self.evk_len]
    }

    /// The determinant table for the decoder.
    pub fn dlog_table(&self) -> &DlogTable<L> {
        &self.dlog
    }
}

/// [`ver_isogeny_strong`] under a prepared key.
pub fn ver_isogeny_strong_prepared<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    stats: &mut VerifyStats,
) -> bool {
    ver_isogeny_strong_prepared_with(params, key, sig, s, Dual::PullBack, stats)
}

/// [`ver_isogeny_strong_prepared`] with the return trip evaluated as
/// `dual` says.
pub fn ver_isogeny_strong_prepared_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    s: &Degree,
    dual: Dual,
    stats: &mut VerifyStats,
) -> bool {
    let ep = params.ep();
    let sw = params.hsq.s_words();
    stats.stage = 1;
    if bit_length(&s[..sw]) >= ep || s[0] & 1 == 0 {
        return false;
    }
    let mut e_vk = key.curve.clone();
    ver_isogeny_strong_core(
        params, &mut e_vk, &key.basis, sig, s, true, dual, &OMEGA, stats,
    )
    .is_some()
}

/// `Verify` under a prepared key: the message binding, then the isogeny
/// check with the key's side done.
pub fn verify_prepared<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    rng: &mut impl Rng,
    stats: &mut VerifyStats,
) -> bool {
    verify_prepared_with(params, key, sig, msg, rng, &VerifyOptions::DEFAULT, stats)
}

/// [`verify_prepared`] under `opts`.
pub fn verify_prepared_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    rng: &mut impl Rng,
    opts: &VerifyOptions,
    stats: &mut VerifyStats,
) -> bool {
    let salt = &sig.salt[..params.hsq.salt_bytes];
    let Some((s, _d, tag)) = membership(params, key.encoded(), msg, salt, opts.bases, rng) else {
        return false;
    };
    if !tag_matches(params.hsq.tag_bytes(), &tag, &sig.tag) {
        return false;
    }
    ver_isogeny_strong_prepared_with(params, key, sig, &s, opts.dual, stats)
}

/// Decode and verify an encoded signature under a prepared key in one
/// pass: the strict decoder runs with the key's determinant table, and the
/// checks it has just made on the signature's curve and basis (order,
/// canonical model) are not repeated by the isogeny check. A signature that
/// does not decode is rejected.
pub fn verify_bytes_prepared<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    msg: &[u8],
    signature: &[u8],
    rng: &mut impl Rng,
    stats: &mut VerifyStats,
) -> bool {
    verify_bytes_prepared_with(
        params,
        key,
        msg,
        signature,
        rng,
        &VerifyOptions::DEFAULT,
        stats,
    )
}

/// [`verify_bytes_prepared`] under `opts`.
pub fn verify_bytes_prepared_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    key: &PreparedPublicKey<L>,
    msg: &[u8],
    signature: &[u8],
    rng: &mut impl Rng,
    opts: &VerifyOptions,
    stats: &mut VerifyStats,
) -> bool {
    let Some(sig) = signature_from_bytes_with_table(params, &key.dlog, signature) else {
        stats.stage = 0;
        return false;
    };
    let salt = &sig.salt[..params.hsq.salt_bytes];
    let Some((s, _d, tag)) = membership(params, key.encoded(), msg, salt, opts.bases, rng) else {
        return false;
    };
    if !tag_matches(params.hsq.tag_bytes(), &tag, &sig.tag) {
        return false;
    }
    let ep = params.ep();
    let sw = params.hsq.s_words();
    stats.stage = 1;
    if bit_length(&s[..sw]) >= ep || s[0] & 1 == 0 {
        return false;
    }
    let mut e_vk = key.curve.clone();
    ver_isogeny_strong_core(
        params, &mut e_vk, &key.basis, &sig, &s, false, opts.dual, &OMEGA, stats,
    )
    .is_some()
}

/// One signature of a batch: the prepared key it claims, the message and
/// the encoded signature.
pub struct BatchItem<'a, L: FpBackend> {
    /// The key.
    pub key: &'a PreparedPublicKey<L>,
    /// The message.
    pub msg: &'a [u8],
    /// The encoded signature.
    pub signature: &'a [u8],
}

/// Verify a batch under prepared keys (P25): `out[i]` receives the verdict
/// of `items[i]` ([`verify_bytes_prepared`]), and the number accepted is
/// returned. Signatures are independent, so the batch is a loop; what it
/// buys is the prepared keys' shared work and the decode-and-verify pass
/// per item. `out` must be at least as long as `items`.
pub fn verify_batch<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    items: &[BatchItem<'_, L>],
    out: &mut [bool],
    rng: &mut impl Rng,
) -> usize {
    verify_batch_with(params, items, out, rng, &VerifyOptions::DEFAULT)
}

/// [`verify_batch`] under `opts`.
pub fn verify_batch_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    items: &[BatchItem<'_, L>],
    out: &mut [bool],
    rng: &mut impl Rng,
    opts: &VerifyOptions,
) -> usize {
    let mut accepted = 0usize;
    for (item, slot) in items.iter().zip(out.iter_mut()) {
        let ok = verify_bytes_prepared_with(
            params,
            item.key,
            item.msg,
            item.signature,
            rng,
            opts,
            &mut VerifyStats::default(),
        );
        *slot = ok;
        accepted += ok as usize;
    }
    accepted
}

/// `Verify(vk, msg, sigma)` with the message binding: the recomputed tag
/// must equal the signature's, `s = H(E_vk, msg, salt)` must be in
/// `Squares_e'` (under [`VerifyOptions::DEFAULT`], Miller-Rabin bases
/// derived from the digest; `rng` is read only under the random-bases
/// option of [`verify_with`]) and `VerIsogenyStrong` must accept.
pub fn verify<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    rng: &mut impl Rng,
    stats: &mut VerifyStats,
) -> bool {
    verify_with(params, pk, sig, msg, rng, &VerifyOptions::DEFAULT, stats)
}

/// [`verify`] under `opts`: the shipped options derive the bases from
/// the digest and read no RNG (`rng` may be [`crate::rng::NoRng`]); with
/// [`Dual::SecondChain`] the return trip is a second chain.
pub fn verify_with<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
    rng: &mut impl Rng,
    opts: &VerifyOptions,
    stats: &mut VerifyStats,
) -> bool {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut buf);
    let salt = &sig.salt[..params.hsq.salt_bytes];
    let Some((s, _d, tag)) = membership(params, evk, msg, salt, opts.bases, rng) else {
        return false;
    };
    if !tag_matches(params.hsq.tag_bytes(), &tag, &sig.tag) {
        return false;
    }
    ver_isogeny_strong_with(params, pk, sig, &s, opts.dual, stats)
}

/// `RandPK(pk, rho)` for ECLIPSE: the derived
/// public key with the hint at `2^(e'+2)` (ePrint 2026/2312, Section 9,
/// [`crate::rk`]).
pub fn rand_pk<L: FpBackend + PrimePrecomp>(
    params: &EclipseParams,
    pk: &PublicKey<L>,
    rho: &[u8],
) -> Option<PublicKey<L>> {
    crate::rk::rand_pk(params.torsion(), pk, rho)
}
