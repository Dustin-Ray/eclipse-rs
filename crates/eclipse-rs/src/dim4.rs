//! ECLIPSE in dimension 4, the signer's side (feature `dim4`,
//! experimental): see [`eclipse_verify::dim4`] for the scheme and its
//! verifier.
//!
//! Keys are ECLIPSE's. `Sign` is ECLIPSE's with `q = 2^e - a1^2 - a2^2` in
//! place of its degree: salts are drawn until the hash of the key, the
//! message and the salt gives a prime `q`; `I_chall` is a random
//! `O0`-ideal of norm `q`; `phi = IdealToIsogeny(I_sk ∩ I_chall)` gives
//! `E_sig` and the images of `E0`'s basis, which `M_sk` turns into the
//! images of the key's basis of `E_vk[2^(e'+2)]`; these are doubled down
//! to order `2^r`, `r = e/2 + 2`, with no scaling (ECLIPSE divides by `s`;
//! here the verifier's chain takes `phi` itself). The signer then encodes
//! the signature and runs the verifier on the bytes once; if it rejects,
//! a new salt is drawn.
//!
//! The signing stream has its own domain separator, so that the same key
//! and message do not give ECLIPSE's salts.

use crate::eclipse::{Level, SigningLevel};
use crate::id2iso::{ideal_to_isogeny_qlapoty, matrix_application_even_basis, Id2IsoStats};
use crate::mp::{Ibz, Rng, ShakeRng};
use crate::quat::QuatIdeal;
use crate::salt_prism::{SaltMode, SecretKey, MAX_SECRETKEY_BYTES};
use eclipse_verify::dim4::encode::{signature_to_bytes, MAX_SIGNATURE_BYTES};
use eclipse_verify::dim4::hash::sample_salt_and_two_squares;
use eclipse_verify::dim4::{verify_bytes, Dim4Key, Dim4Level, Dim4Options, Dim4Reject};
use eclipse_verify::ec::point::ec_dbl_iter_basis;
use eclipse_verify::ec::{has_extra_automorphisms, EcBasis, EcCurve};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hash::{signing_rng_randomized, Degree, MAX_SALT_BYTES};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::salt_prism::{Signature, MAX_PUBLICKEY_BYTES};

/// Domain separator of the deterministic signing stream.
pub const DS_SIGNING_DETERMINISTIC: &[u8] = b"ECLIPSE-det4-v1";

/// Salts tried before `Sign` gives up.
pub const MAX_SALTS: u32 = 8;

/// Counters of a signing operation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dim4SignStats {
    /// Hash candidates tried, over all salts.
    pub hash_attempts: u32,
    /// Accepted hash outputs abandoned for a new salt: a failed
    /// translation, a codomain with `j` in `{0, 1728}`, or a signature the
    /// verifier rejects.
    pub restarts: u32,
    /// Of those, the signatures the verifier rejected.
    pub verifier_rejections: u32,
    /// The verifier's reason at the last such rejection.
    pub last_rejection: Option<Dim4Reject>,
    /// The verifier's half-chain fell back to four kernel points on the
    /// signature returned.
    pub fell_back: bool,
    /// Ideal-to-isogeny counters.
    pub id2iso: Id2IsoStats,
}

/// An encoded signature.
#[derive(Clone)]
pub struct Dim4Signature {
    bytes: [u8; MAX_SIGNATURE_BYTES],
    len: usize,
}

impl Dim4Signature {
    /// The bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl AsRef<[u8]> for Dim4Signature {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// `(E_sig, phi(P_vk), phi(Q_vk))` for an isogeny `phi` of prime degree
/// `q` from `E_vk`, the points of order `2^r`. `None` if `q` is not
/// coprime to `n(I_sk)` (impossible for distinct primes) or on a
/// randomness or translation failure.
pub fn gen_isogeny<L: Dim4Level + FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    q: &Degree,
    rng: &mut impl Rng,
    stats: &mut Id2IsoStats,
) -> Option<(EcCurve<L>, EcBasis<L>)> {
    let params = &L::DIM4;
    let (alg, act) = (&level.alg, &level.act);
    let f = L::TWO_ADIC_EXPONENT;
    let mut d = Ibz::<N>::from_digits(&q[..params.hash.degree_words()]);
    debug_assert_eq!(d.bitsize() as u32, params.e());
    d.set_bound(params.e() as i32 + 1);
    if !d.gcd(&sk.secret_ideal.norm).is_one() {
        return None;
    }

    let ichall = QuatIdeal::random_given_prime_norm_exact(&d, alg, rng)?;
    let inter = QuatIdeal::intersect_o0(&ichall, &sk.secret_ideal, None);
    let out = ideal_to_isogeny_qlapoty::<L, N>(&inter, alg, act, rng, stats)?;
    let mut e_sig = out.codomain;
    let mut basis = out.basis;

    // M_sk (phi(P0), phi(Q0)) = (phi(P_vk), phi(Q_vk)) at the key's
    // torsion, doubled down to E_sig[2^r]
    let mut mat = sk.msk;
    matrix_application_even_basis(&mut basis, &e_sig, &mut mat, f, true)?;
    let basis = ec_dbl_iter_basis(&basis, (f - params.torsion()) as usize, &mut e_sig);
    e_sig.normalize();
    e_sig.is_a24_computed_and_normalized = false;
    Some((e_sig, basis))
}

/// `Sign(sk, msg)`: see the module. `None` on randomness failure, a key
/// the verifier's preparation refuses, or [`MAX_SALTS`] salts without a
/// signature the verifier accepts.
pub fn sign<L: Dim4Level + FpBackend + PrimePrecomp, const N: usize, R: Rng>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    msg: &[u8],
    mode: SaltMode<'_, R>,
    stats: &mut Dim4SignStats,
) -> Option<Dim4Signature> {
    let params = &L::DIM4;
    let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
    let mut rng: ShakeRng = match mode {
        SaltMode::Deterministic => ShakeRng::from_parts(&[
            DS_SIGNING_DETERMINISTIC,
            sk.to_bytes_torsion(level.params.torsion(), level.fp_bytes, &mut skbuf),
            msg,
        ]),
        SaltMode::Randomized(entropy) => signing_rng_randomized(entropy)?,
    };
    let key = Dim4Key::<L>::new(&sk.pk)?;
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf);
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.hash.salt_bytes;
    for _ in 0..MAX_SALTS {
        let (h, attempts) =
            sample_salt_and_two_squares(&params.hash, evk, msg, &mut salt[..sb], &mut rng)?;
        stats.hash_attempts += attempts;
        let Some((curve, basis)) =
            gen_isogeny::<L, N>(level, sk, &h.q, &mut rng, &mut stats.id2iso)
        else {
            stats.restarts += 1;
            continue;
        };
        // a codomain with j in {0, 1728} is rejected by the decoder
        if has_extra_automorphisms(&curve) {
            stats.restarts += 1;
            continue;
        }
        let sig = Signature {
            curve,
            basis,
            salt,
            tag: h.tag,
        };
        let mut bytes = [0u8; MAX_SIGNATURE_BYTES];
        let Some(len) = signature_to_bytes(params, &sig, &mut bytes) else {
            stats.restarts += 1;
            continue;
        };
        // the verifier, once, on the bytes
        match verify_bytes::<L>(&key, msg, &bytes[..len], &Dim4Options::default()) {
            Ok(report) => {
                stats.fell_back = report.fell_back;
                return Some(Dim4Signature { bytes, len });
            }
            Err(reason) => {
                stats.restarts += 1;
                stats.verifier_rejections += 1;
                stats.last_rejection = Some(reason);
            }
        }
    }
    None
}

impl<L: SigningLevel<N> + Dim4Level, const N: usize> SecretKey<L, N> {
    /// `Sign(sk, msg)` of the dimension-4 variant, a function of `(sk,
    /// msg)` ([`sign`] in [`SaltMode::Deterministic`]). Experimental.
    pub fn sign_dim4(&self, msg: &[u8]) -> Option<Dim4Signature> {
        sign::<L, N, ShakeRng>(
            &L::level(),
            self,
            msg,
            SaltMode::Deterministic,
            &mut Dim4SignStats::default(),
        )
    }

    /// `Sign(sk, msg)` of the dimension-4 variant with a fresh salt from
    /// `rng` ([`sign`] in [`SaltMode::Randomized`]). Experimental.
    pub fn sign_dim4_randomized<R: Rng>(&self, msg: &[u8], rng: &mut R) -> Option<Dim4Signature> {
        sign::<L, N, R>(
            &L::level(),
            self,
            msg,
            SaltMode::Randomized(rng),
            &mut Dim4SignStats::default(),
        )
    }
}
