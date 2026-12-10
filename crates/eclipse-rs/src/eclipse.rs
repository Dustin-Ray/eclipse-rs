//! ECLIPSE (the strongly unforgeable
//! variant of PRISM, ePrint 2026/443 Section 5, salted as in Section 6;
//! the README), the signer's side: `KeyGen`,
//! `GenIsogenyStrong` (Algorithm 2) and `Sign`. The level is a type: the
//! entry points are [`Level1Key::generate`], [`SecretKey::sign`],
//! [`SecretKey::randomise`] and the verifier's methods on `PublicKey` and
//! `Signature`; the functions taking a [`Level`] are their building blocks. The types and the verifier
//! are in [`eclipse_verify::eclipse`]; `e' = a + 1` per
//! ePrint 2026/2312, Section 5.
//!
//! Key generation is salt-PRISM's with the basis and `M_sk` on
//! `E_vk[2^(e'+2)]` ([`crate::salt_prism::keygen_torsion`]).
//!
//! `GenIsogenyStrong(sk, s)`: `d = 2^(2e'-1) - s^2` (prime, from
//! `Hsquares`), `I_chall` a random `O0`-ideal of norm `d`, `phi =
//! IdealToIsogeny(I_sk ∩ I_chall)` with basis images, `t = s^-1 mod
//! 2^(e'+2)`, `(P_sig, Q_sig) = t M_sk (phi(P0), phi(Q0))` reduced to
//! order `2^(e'+2)`. With `t` the inverse of `s` two bits above the
//! kernel, `[4] (P_vk, -P_sig)` and `[4] (Q_vk, -Q_sig)` generate the
//! paper's kernel `{([s] P, -sigma(P)) : P in E_vk[2^e']}` of `Phi_1`.
//! Algorithm 2's canonical sign (step 8) is void on the Kummer line, where
//! `(P_sig, Q_sig)` and `(-P_sig, -Q_sig)` coincide; the wire format (P15)
//! fixes the sign of the coefficient matrix instead.
//!
//! `Sign`: salts and `s` from the signing stream (deterministic
//! `SHAKE256(sk || msg)` or randomized), then `GenIsogenyStrong`.

use crate::id2iso::{
    ideal_to_isogeny_qlapoty, matrix_application_even_basis, E0Actions, Id2IsoStats,
};
use crate::mp::{Ibz, Rng, ShakeRng};
use crate::quat::{QuatAlg, QuatIdeal};
use crate::salt_prism::{keygen_torsion, SaltMode};
pub use crate::salt_prism::{SecretKey, SignStats, MAX_SECRETKEY_BYTES};
use eclipse_verify::ec::point::ec_dbl_iter_basis;
use eclipse_verify::ec::{EcBasis, EcCurve};
pub use eclipse_verify::eclipse::{
    public_key_from_bytes, public_key_to_bytes, signature_from_bytes, signature_to_bytes, Bases,
    Dual, EclipseParams, SufLevel, VerifyOptions, VerifyStats, LEVEL1, LEVEL1_CHAIN, LEVEL3,
    LEVEL3_CHAIN, LEVEL5, LEVEL5_CHAIN,
};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hash::{
    signing_rng_deterministic, signing_rng_randomized, Degree, MAX_SALT_BYTES,
};
use eclipse_verify::hsquares::sample_salt_and_squares;
use eclipse_verify::params::{Chain, P324_3, P374_117, P500_27, P664_17};
use eclipse_verify::precomp::PrimePrecomp;
pub use eclipse_verify::salt_prism::{PublicKey, Signature, MAX_PUBLICKEY_BYTES};

#[derive(Clone)]
/// A level's signing-side data, as [`crate::salt_prism::Level`] with the
/// SUF parameters.
pub struct Level<const N: usize> {
    /// Protocol parameters.
    pub params: EclipseParams,
    /// The quaternion algebra and its lattice-reduction configuration.
    pub alg: QuatAlg<N>,
    /// The action of `O0` on `E0`'s `2^f`-basis.
    pub act: E0Actions<N>,
    /// `D_mix`, the norm of the ideal the secret ideal is equivalent to.
    pub sec_degree: Ibz<N>,
    /// Bit bound on the norm of a small equivalent ideal.
    pub equiv_norm_bits: u32,
    /// Bytes of an `Fp` element.
    pub fp_bytes: usize,
}

macro_rules! level {
    ($(#[$m:meta])* $name:ident, $modname:ident, $qlevel:ident, $sp:ident) => {
        level!($(#[$m])* $name, sqisign_v3, $modname, $qlevel, $sp);
    };
    ($(#[$m:meta])* $name:ident, $params:ident, $modname:ident, $qlevel:ident, $sp:ident) => {
        $(#[$m])*
        pub fn $name() -> Level<{ crate::precomp::$modname::IBZ_NLIMBS }> {
            use eclipse_verify::params::$params::$modname as l;
            let mut sec_degree = Ibz::from_le_bytes(&l::DEG_MIX_LE);
            sec_degree.set_bound(l::DEGREE_NORM_BITS as i32 + 1);
            Level {
                params: $sp,
                alg: crate::quat::params::$qlevel(),
                act: crate::id2iso::params::$qlevel(),
                sec_degree,
                equiv_norm_bits: crate::precomp::$modname::EQUIV_NORM_BITS,
                fp_bytes: (l::PUBLICKEY_BYTES - 1) / 2,
            }
        }
    };
}

level!(
    /// NIST level I on `p324_3`.
    level1,
    p324_3,
    level1,
    LEVEL1
);
level!(
    /// NIST level III on `p500_27`.
    level3,
    p500_27,
    level3,
    LEVEL3
);
level!(
    /// NIST level V on `p664_17`.
    level5,
    p664_17,
    level5,
    LEVEL5
);
level!(
    /// The chain profile at level I on `p324_3` (`e' = 169`, P25): opt-in,
    /// for signers bounded to `2^40` signatures per key.
    level1_chain,
    p324_3,
    level1,
    LEVEL1_CHAIN
);
level!(
    /// The chain profile at level III on `p500_27` (`e' = 233`).
    level3_chain,
    p500_27,
    level3,
    LEVEL3_CHAIN
);
level!(
    /// The chain profile at level V on `p664_17` (`e' = 297`).
    level5_chain,
    p664_17,
    level5,
    LEVEL5_CHAIN
);

/// A NIST level as a type on the signing side: the prime with the limb
/// count `N` of the quaternion layer's integers, so that the level is a
/// type parameter ([`Level1Key`], [`Level3Key`], [`Level5Key`]) and the
/// signing-side data ([`Level`]) is built inside each call (a few thousand
/// cycles, against tens of millions for the operation); the chain profile
/// is [`Chain`] of the prime ([`Level1ChainKey`]). The functions below that
/// take a [`Level`] are what these methods call.
pub trait SigningLevel<const N: usize>: SufLevel {
    /// The level's signing-side data.
    fn level() -> Level<N>;
}

impl SigningLevel<{ crate::precomp::p324_3::IBZ_NLIMBS }> for P324_3 {
    fn level() -> Level<{ crate::precomp::p324_3::IBZ_NLIMBS }> {
        level1()
    }
}
impl SigningLevel<{ crate::precomp::p500_27::IBZ_NLIMBS }> for P500_27 {
    fn level() -> Level<{ crate::precomp::p500_27::IBZ_NLIMBS }> {
        level3()
    }
}
impl SigningLevel<{ crate::precomp::p664_17::IBZ_NLIMBS }> for P664_17 {
    fn level() -> Level<{ crate::precomp::p664_17::IBZ_NLIMBS }> {
        level5()
    }
}

impl SigningLevel<{ crate::precomp::p374_117::IBZ_NLIMBS }> for P374_117 {
    fn level() -> Level<{ crate::precomp::p374_117::IBZ_NLIMBS }> {
        mike_rigorous_l1()
    }
}
impl SigningLevel<{ crate::precomp::p374_117::IBZ_NLIMBS }> for Chain<P374_117> {
    fn level() -> Level<{ crate::precomp::p374_117::IBZ_NLIMBS }> {
        mike_rigorous_l1_chain()
    }
}
impl SigningLevel<{ crate::precomp::p324_3::IBZ_NLIMBS }> for Chain<P324_3> {
    fn level() -> Level<{ crate::precomp::p324_3::IBZ_NLIMBS }> {
        level1_chain()
    }
}
impl SigningLevel<{ crate::precomp::p500_27::IBZ_NLIMBS }> for Chain<P500_27> {
    fn level() -> Level<{ crate::precomp::p500_27::IBZ_NLIMBS }> {
        level3_chain()
    }
}
impl SigningLevel<{ crate::precomp::p664_17::IBZ_NLIMBS }> for Chain<P664_17> {
    fn level() -> Level<{ crate::precomp::p664_17::IBZ_NLIMBS }> {
        level5_chain()
    }
}

/// The level-I secret key: `SecretKey<Level1, N>` with the level's `N`.
pub type Level1Key = SecretKey<P324_3, { crate::precomp::p324_3::IBZ_NLIMBS }>;
/// The level-III secret key.
pub type Level3Key = SecretKey<P500_27, { crate::precomp::p500_27::IBZ_NLIMBS }>;
/// The level-V secret key.
pub type Level5Key = SecretKey<P664_17, { crate::precomp::p664_17::IBZ_NLIMBS }>;
/// The level-I secret key on MIKE's rigorous prime
/// ([`eclipse_verify::params::MikeRigorousL1`]).
pub type MikeRigorousL1Key = SecretKey<P374_117, { crate::precomp::p374_117::IBZ_NLIMBS }>;
/// The level-I secret key of the chain profile (`e' = 169`, 197-byte
/// signatures, for signers bounded to `2^40` signatures per key).
pub type Level1ChainKey = SecretKey<Chain<P324_3>, { crate::precomp::p324_3::IBZ_NLIMBS }>;
/// The level-III secret key of the chain profile.
pub type Level3ChainKey = SecretKey<Chain<P500_27>, { crate::precomp::p500_27::IBZ_NLIMBS }>;
/// The level-V secret key of the chain profile.
pub type Level5ChainKey = SecretKey<Chain<P664_17>, { crate::precomp::p664_17::IBZ_NLIMBS }>;

impl<L: SigningLevel<N>, const N: usize> SecretKey<L, N> {
    /// `KeyGen` at the level ([`keygen`]).
    pub fn generate(rng: &mut impl Rng) -> Option<Self> {
        keygen::<L, N>(&L::level(), rng)
    }

    /// The public key `vk` this secret key carries.
    pub fn public_key(&self) -> &PublicKey<L> {
        &self.pk
    }

    /// `Sign(sk, msg)` with the salt and all later randomness from
    /// `SHAKE256(sk || msg)`: a function of `(sk, msg)` ([`sign`] in
    /// [`SaltMode::Deterministic`]).
    pub fn sign(&self, msg: &[u8]) -> Option<Signature<L>> {
        sign::<L, N, ShakeRng>(
            &L::level(),
            self,
            msg,
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
    }

    /// `Sign(sk, msg)` with a fresh salt from `rng`; the verifier cannot
    /// tell the two modes apart ([`sign`] in [`SaltMode::Randomized`]).
    pub fn sign_randomized<R: Rng>(&self, msg: &[u8], rng: &mut R) -> Option<Signature<L>> {
        sign::<L, N, R>(
            &L::level(),
            self,
            msg,
            SaltMode::Randomized(rng),
            &mut SignStats::default(),
        )
    }

    /// `RandSK(sk, rho)`: the secret key of `RandPK(vk, rho)` ([`rand_sk`]).
    pub fn randomise(&self, rho: &[u8]) -> Option<Self> {
        rand_sk::<L, N>(&L::level(), self, rho)
    }

    /// `VerKey(vk, sk)`: whether `pk` is this key's public key, checked
    /// through the secret ideal ([`ver_key`]).
    pub fn ver_key(&self, pk: &PublicKey<L>, rng: &mut impl Rng) -> bool {
        ver_key::<L, N>(&L::level(), pk, self, rng)
    }

    /// The fixed-length byte image of the secret key (306 / 453 / 585
    /// bytes), written to the front of `buf`.
    pub fn to_bytes<'a>(&self, buf: &'a mut [u8; MAX_SECRETKEY_BYTES]) -> &'a [u8] {
        let level = L::level();
        self.to_bytes_torsion(level.params.torsion(), level.fp_bytes, buf)
    }

    /// Strict inverse of [`SecretKey::to_bytes`] ([`secret_key_from_bytes`]).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        secret_key_from_bytes::<L, N>(&L::level(), bytes)
    }
}

level!(
    /// ECLIPSE's level-I parameters on MIKE's rigorous level-I prime
    /// `p374_117` ([`eclipse_verify::params::MikeRigorousL1`]).
    mike_rigorous_l1,
    mike,
    p374_117,
    mike_rigorous_l1,
    LEVEL1
);
level!(
    /// The chain profile (`e' = 169`) on MIKE's rigorous level-I prime.
    mike_rigorous_l1_chain,
    mike,
    p374_117,
    mike_rigorous_l1,
    LEVEL1_CHAIN
);

/// `KeyGen`: as salt-PRISM's, with `M_sk` on `E_vk[2^(e'+2)]`.
pub fn keygen<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    rng: &mut impl Rng,
) -> Option<SecretKey<L, N>> {
    keygen_torsion(
        &level.alg,
        &level.act,
        &level.sec_degree,
        level.equiv_norm_bits,
        level.params.torsion(),
        rng,
    )
}

/// Strict inverse of `SecretKey::to_bytes_torsion` at the ECLIPSE torsion
/// `e' + 2` (the byte image the deterministic signing stream hashes).
pub fn secret_key_from_bytes<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    bytes: &[u8],
) -> Option<SecretKey<L, N>> {
    SecretKey::from_bytes_torsion(
        level.equiv_norm_bits,
        level.fp_bytes,
        level.params.torsion(),
        bytes,
    )
}

/// `d = 2^(2e'-1) - s^2` as an integer with the public bound `2e'`.
fn squares_degree_int<const N: usize>(params: &EclipseParams, s: &Degree) -> Option<Ibz<N>> {
    let ep = params.ep();
    let sw = params.hsq.s_words();
    let mut s_int = Ibz::<N>::from_digits(&s[..sw]);
    if s_int.bitsize() as u32 >= ep || s_int.is_even() {
        return None;
    }
    s_int.set_bound(ep as i32);
    let mut d = Ibz::<N>::one().mul_2exp(2 * ep - 1).sub(&s_int.mul(&s_int));
    debug_assert_eq!(d.bitsize() as u32, 2 * ep - 1);
    d.set_bound(2 * ep as i32);
    Some(d)
}

/// `GenIsogenyStrong(vk, sk, s)` (Algorithm 2): `(E_sig, P_sig, Q_sig)`
/// for `s` in `Squares_e'`. `None` if `d` is not coprime to `n(I_sk)`
/// (impossible for distinct primes) or on a randomness or translation
/// failure.
pub fn gen_isogeny_strong<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    s: &Degree,
    rng: &mut impl Rng,
    stats: &mut Id2IsoStats,
) -> Option<(EcCurve<L>, EcBasis<L>)> {
    let (params, alg, act) = (&level.params, &level.alg, &level.act);
    let t = params.torsion();
    let f = L::TWO_ADIC_EXPONENT;
    let sw = params.hsq.s_words();
    let d = squares_degree_int::<N>(params, s)?;
    if !d.gcd(&sk.secret_ideal.norm).is_one() {
        return None;
    }

    // I_chall of prime norm d, its x and sign bit exactly uniform by
    // rejection sampling; I = I_sk ∩ I_chall, phi = IdealToIsogeny(I)
    let ichall = QuatIdeal::random_given_prime_norm_exact(&d, alg, rng)?;
    let inter = QuatIdeal::intersect_o0(&ichall, &sk.secret_ideal, None);
    let out = ideal_to_isogeny_qlapoty::<L, N>(&inter, alg, act, rng, stats)?;
    let mut e_sig = out.codomain;
    let mut basis = out.basis;

    // (P_sig, Q_sig) = [s^-1] M_sk (phi(P0), phi(Q0)), reduced to E_sig[2^(e'+2)]
    let two_t = Ibz::<N>::one().mul_2exp(t);
    let mut s_int = Ibz::<N>::from_digits(&s[..sw]);
    s_int.set_bound(params.ep() as i32);
    let t_inv = s_int.invmod(&two_t)?;
    let mut mat = sk.msk;
    for row in mat.0.iter_mut() {
        for x in row.iter_mut() {
            *x = x.mul(&t_inv).modulo(&two_t);
        }
    }
    matrix_application_even_basis(&mut basis, &e_sig, &mut mat, f, true)?;
    let basis = ec_dbl_iter_basis(&basis, (f - t) as usize, &mut e_sig);
    e_sig.normalize();
    e_sig.is_a24_computed_and_normalized = false;
    Some((e_sig, basis))
}

/// `Sign(sk, msg)`: salt and `s` from `Hsquares` on the signing stream,
/// then `GenIsogenyStrong`. `None` on randomness failure or an
/// unrecoverable translation failure.
pub fn sign<L: FpBackend + PrimePrecomp, const N: usize, R: Rng>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    msg: &[u8],
    mode: SaltMode<'_, R>,
    stats: &mut SignStats,
) -> Option<Signature<L>> {
    let params = &level.params;
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let mut rng: ShakeRng = match mode {
        SaltMode::Deterministic => signing_rng_deterministic(
            sk.to_bytes_torsion(params.torsion(), level.fp_bytes, &mut skbuf),
            msg,
        ),
        SaltMode::Randomized(entropy) => signing_rng_randomized(entropy)?,
    };
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf);
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.hsq.salt_bytes;
    for _ in 0..8 {
        let (s, _d, tag, attempts) =
            sample_salt_and_squares(&params.hsq, evk, msg, &mut salt[..sb], &mut rng)?;
        stats.hash_attempts += attempts;
        if let Some((curve, basis)) =
            gen_isogeny_strong::<L, N>(level, sk, &s, &mut rng, &mut stats.id2iso)
        {
            // a codomain with j in {0, 1728} is rejected by the decoder:
            // re-draw the salt
            if eclipse_verify::ec::has_extra_automorphisms(&curve) {
                continue;
            }
            return Some(Signature {
                curve,
                basis,
                salt,
                tag,
            });
        }
    }
    None
}

/// `RandSK(sk, rho)` for ECLIPSE
/// (ePrint 2026/2312, Section 9, [`crate::rk`]): the derived secret key,
/// whose public key equals `RandPK(sk.pk, rho)`.
pub fn rand_sk<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    rho: &[u8],
) -> Option<SecretKey<L, N>> {
    crate::rk::rand_sk_torsion(
        &level.alg,
        &level.act,
        level.equiv_norm_bits,
        level.fp_bytes,
        level.params.torsion(),
        sk,
        rho,
    )
}

/// `VerKey(pk, sk)` for ECLIPSE ([`crate::rk`]).
pub fn ver_key<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    pk: &PublicKey<L>,
    sk: &SecretKey<L, N>,
    rng: &mut impl Rng,
) -> bool {
    crate::rk::ver_key_torsion(&level.alg, &level.act, level.params.torsion(), pk, sk, rng)
}
