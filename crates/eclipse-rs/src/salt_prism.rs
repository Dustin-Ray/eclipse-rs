//! salt-PRISM (ePrint 2026/443, Sections 3.3 and 6, Figure 8), the
//! signer's side: `KeyGen`, `GenIsogeny` (Algorithm 1) and `Sign`. The
//! types and the verifier are in [`eclipse_verify::salt_prism`].
//!
//! Key generation is SQIsign's: a prime-norm ideal `I_sk` (the small
//! equivalent of an ideal of norm `D_mix`), its isogeny `phi_sk: E0 ->
//! E_vk` with the images of `E0`'s `2^f`-basis, the deterministic basis
//! `(P_vk, Q_vk)` of `E_vk[2^(a+2)]` with its hint, and the matrix `M_sk`
//! with `(P_vk, Q_vk) = M_sk (phi_sk(P0), phi_sk(Q0))` (up to the
//! `2^(f-a-2)` factor and the signs x-only arithmetic cannot see).
//!
//! `GenIsogeny(sk, q)`: `N = q (2^a - q)`, `I_chall` a random `O0`-ideal of
//! norm `N`, `phi = IdealToIsogeny(I_sk ∩ I_chall)` with basis images, `t =
//! q^-1 mod 2^(a+2)`, `(P_sig, Q_sig) = t M_sk (phi(P0), phi(Q0))` reduced
//! to order `2^(a+2)`. The `q^-1` makes the verifier's kernel `<(P_vk,
//! P_sig), (Q_vk, Q_sig)>`.
//!
//! `Sign`: salts and primes from the signing stream (deterministic
//! `SHAKE256(sk || msg)` or randomized), then `GenIsogeny`. All later
//! randomness (the challenge ideal, Qlapoty) comes from the same stream.

use crate::id2iso::{
    arbitrary_isogeny_evaluation, change_of_basis_matrix_tate, endomorphism_application_even_basis,
    ideal_to_isogeny_qlapoty, matrix_application_even_basis, E0Actions, Id2IsoStats,
};
use crate::mp::{Ibz, Rng, ShakeRng};
use crate::quat::{Mat2x2, QuatAlg, QuatAlgElem, QuatIdeal};
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint;
use eclipse_verify::ec::point::ec_dbl_iter_basis;
use eclipse_verify::ec::{EcBasis, EcCurve};
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hash::{
    sample_salt_and_prime, signing_rng_deterministic, signing_rng_randomized, Degree,
    MAX_SALT_BYTES,
};
use eclipse_verify::params::Prime;
use eclipse_verify::precomp::PrimePrecomp;
pub use eclipse_verify::salt_prism::{
    PublicKey, SaltPrismParams, Signature, LEVEL1, LEVEL3, LEVEL5, MAX_PUBLICKEY_BYTES,
};

/// `sk = (E_vk, I_sk, M_sk)`.
#[derive(Clone, Debug)]
pub struct SecretKey<L: Prime, const N: usize> {
    /// The public key.
    pub pk: PublicKey<L>,
    /// `I_sk`, a prime-norm left `O0`-ideal in inert form.
    pub secret_ideal: QuatIdeal<N>,
    /// `M_sk`, entries in `[0, 2^(a+2))`.
    pub msk: Mat2x2<N>,
}

/// Largest secret-key seed: public key, three `Fp`-sized integers, four
/// matrix entries of `a + 2` bits.
pub const MAX_SECRETKEY_BYTES: usize = MAX_PUBLICKEY_BYTES + 3 * 84 + 4 * 41;

impl<L: FpBackend, const N: usize> SecretKey<L, N> {
    /// A fixed-length byte image of the secret key, the `sk` of the
    /// deterministic signing stream (the wire format is P10's), at the
    /// salt-PRISM parameters given.
    pub fn to_bytes_with<'a>(
        &self,
        params: &SaltPrismParams,
        fp_bytes: usize,
        buf: &'a mut [u8; MAX_SECRETKEY_BYTES],
    ) -> &'a [u8] {
        self.to_bytes_torsion(params.torsion(), fp_bytes, buf)
    }

    /// [`SecretKey::to_bytes_with`] with the matrix entries of `t` bits (the
    /// strongly unforgeable variant uses `t = e' + 2`).
    pub fn to_bytes_torsion<'a>(
        &self,
        t: u32,
        fp_bytes: usize,
        buf: &'a mut [u8; MAX_SECRETKEY_BYTES],
    ) -> &'a [u8] {
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let pk = self.pk.to_bytes(&mut pkbuf);
        let mut n = pk.len();
        buf[..n].copy_from_slice(pk);
        for x in [
            &self.secret_ideal.norm,
            &self.secret_ideal.x,
            &self.secret_ideal.y,
        ] {
            x.to_le_bytes(&mut buf[n..n + fp_bytes]);
            n += fp_bytes;
        }
        let mb = (t as usize).div_ceil(8);
        for row in self.msk.0.iter() {
            for x in row.iter() {
                x.to_le_bytes(&mut buf[n..n + mb]);
                n += mb;
            }
        }
        &buf[..n]
    }
}

#[derive(Clone)]
/// A level's signing-side data: protocol parameters, quaternion algebra,
/// `E0` actions, `D_mix`, the public bound on a small equivalent's norm
/// and the `Fp` encoding length.
pub struct Level<const N: usize> {
    /// Protocol parameters.
    pub params: SaltPrismParams,
    /// The quaternion algebra and its lattice-reduction configuration.
    pub alg: QuatAlg<N>,
    /// The action of `O0` on `E0`'s `2^f`-basis.
    pub act: E0Actions<N>,
    /// `D_mix`, the norm of the ideal the secret ideal is equivalent to.
    pub sec_degree: Ibz<N>,
    /// Bit bound on the norm of a small equivalent ideal
    /// (`QUAT_equiv_norm_bits`).
    pub equiv_norm_bits: u32,
    /// Bytes of an `Fp` element.
    pub fp_bytes: usize,
}

macro_rules! level {
    ($(#[$m:meta])* $name:ident, $modname:ident, $qlevel:ident, $sp:ident) => {
        level!($(#[$m])* $name, $modname, $qlevel, $sp, sqisign_v3);
    };
    ($(#[$m:meta])* $name:ident, $modname:ident, $qlevel:ident, $sp:ident, $table:ident) => {
        $(#[$m])*
        pub fn $name() -> Level<{ crate::precomp::$modname::IBZ_NLIMBS }> {
            use eclipse_verify::params::$table::$modname as l;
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
#[cfg(feature = "round2")]
level!(
    /// Round-2 level I on `p248_5` (PRISM_v2 comparison only).
    level1_round2,
    p248_5,
    level1_round2,
    LEVEL1,
    round2
);
#[cfg(feature = "round2")]
level!(
    /// Round-2 level III on `p376_65` (PRISM_v2 comparison only).
    level3_round2,
    p376_65,
    level3_round2,
    LEVEL3,
    round2
);
#[cfg(feature = "round2")]
level!(
    /// Round-2 level V on `p500_27` at `lambda = 256` (PRISM_v2 comparison only).
    level5_round2,
    p500_27,
    level5_round2,
    LEVEL5,
    round2
);

impl<L: FpBackend + PrimePrecomp, const N: usize> SecretKey<L, N> {
    /// Strict inverse of [`SecretKey::to_bytes_with`]: exact length, canonical
    /// public key, matrix entries below `2^(a+2)`, at the level given.
    pub fn from_bytes_with(level: &Level<N>, bytes: &[u8]) -> Option<Self> {
        Self::from_bytes_torsion(
            level.equiv_norm_bits,
            level.fp_bytes,
            level.params.torsion(),
            bytes,
        )
    }

    /// Strict inverse of [`SecretKey::to_bytes_torsion`] with matrix entries
    /// of `t` bits (ECLIPSE uses `t = e' + 2`).
    pub fn from_bytes_torsion(
        equiv_norm_bits: u32,
        fp_bytes: usize,
        t: u32,
        bytes: &[u8],
    ) -> Option<Self> {
        let pkb = eclipse_verify::salt_prism::encode::public_key_bytes::<L>();
        let fp = fp_bytes;
        let mb = (t as usize).div_ceil(8);
        if bytes.len() != pkb + 3 * fp + 4 * mb {
            return None;
        }
        let pk = eclipse_verify::salt_prism::public_key_from_bytes::<L>(&bytes[..pkb])?;
        let mut pos = pkb;
        let mut next = |n: usize, bound: i32| {
            let mut x = Ibz::<N>::from_le_bytes(&bytes[pos..pos + n]);
            pos += n;
            (x.bitsize() < bound).then(|| {
                x.set_bound(bound);
                x
            })
        };
        let fpb = 8 * fp as i32 + 1;
        // the norm keeps the public bound key generation set (the reductions
        // size their work from it), the inert-form coordinates the field size
        let mut norm = next(fp, fpb)?;
        if norm.bitsize() > equiv_norm_bits as i32 {
            return None;
        }
        norm.set_bound(equiv_norm_bits as i32 + 1);
        let x = next(fp, fpb)?;
        let y = next(fp, fpb)?;
        let mut msk = Mat2x2::<N>::zero();
        for entry in msk.0.iter_mut().flatten() {
            *entry = next(mb, t as i32 + 1)?;
            if entry.bitsize() > t as i32 {
                return None;
            }
        }
        Some(Self {
            pk,
            secret_ideal: QuatIdeal { x, y, norm },
            msk,
        })
    }
}

/// Counters of a signing operation, for the paper's Table 4 comparison.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SignStats {
    /// Hash candidates tried before a prime.
    pub hash_attempts: u32,
    /// Ideal-to-isogeny counters.
    pub id2iso: Id2IsoStats,
}

/// `KeyGen`: `I_sk` of prime norm from an ideal of norm `sec_degree`
/// (`D_mix`), `E_vk`, the hint and `M_sk`. `None` on randomness failure.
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

/// Key generation with the basis and `M_sk` on `E_vk[2^t]`: shared by
/// salt-PRISM (`t = a + 2`) and ECLIPSE
/// (`t = e' + 2`). The public key does not depend on `t` (the hint is a
/// property of the curve).
pub fn keygen_torsion<L: FpBackend + PrimePrecomp, const N: usize>(
    alg: &QuatAlg<N>,
    act: &E0Actions<N>,
    sec_degree: &Ibz<N>,
    equiv_norm_bits: u32,
    t: u32,
    rng: &mut impl Rng,
) -> Option<SecretKey<L, N>> {
    debug_assert!(t <= L::TWO_ADIC_EXPONENT);
    let (secret_ideal, mut curve, b0_images) = loop {
        let ideal = QuatIdeal::random_given_prime_norm(sec_degree, alg, rng)?;
        let (_, mut ideal) = ideal.small_equivalent_coprime(Some(&Ibz::zero()), alg, rng)?;
        // the public bound on the small equivalent's norm (QUAT_equiv_norm_bits)
        debug_assert!(ideal.norm.bitsize() <= equiv_norm_bits as i32);
        ideal.norm.set_bound(equiv_norm_bits as i32 + 1);
        if let Some((curve, basis)) = arbitrary_isogeny_evaluation::<L, N>(&ideal, alg, act, rng) {
            // j in {0, 1728}: the decoders reject such a curve; resample
            if eclipse_verify::ec::has_extra_automorphisms(&curve) {
                continue;
            }
            break (ideal, curve, basis);
        }
        // a Qlapoty failure: resample the key
    };
    // TorsionBasisToHint on E_vk[2^t], and M_sk
    let (canonical, hint) = ec_curve_to_basis_2f_to_hint(&mut curve, t, 0)?;
    let msk: Mat2x2<N> = change_of_basis_matrix_tate(&canonical, &b0_images, &mut curve, t)?;
    let mut pk_curve = curve;
    pk_curve.is_a24_computed_and_normalized = false;
    debug_assert!(bool::from(pk_curve.c.ct_is_one()));
    Some(SecretKey {
        pk: PublicKey {
            curve: pk_curve,
            hint,
        },
        secret_ideal,
        msk,
    })
}

/// `GenIsogeny(sk, vk, q)` (Algorithm 1): `(E_sig, P_sig, Q_sig)` for the
/// `a`-bit prime `q`. `None` if `q (2^a - q)` is not coprime to `n(I_sk)`
/// (overwhelmingly unlikely; the caller may resample the salt) or on a
/// randomness or translation failure.
pub fn gen_isogeny<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    sk: &SecretKey<L, N>,
    q: &Degree,
    rng: &mut impl Rng,
    stats: &mut Id2IsoStats,
) -> Option<(EcCurve<L>, EcBasis<L>)> {
    let (params, alg, act) = (&level.params, &level.alg, &level.act);
    let a = params.a();
    let t = params.torsion();
    let f = L::TWO_ADIC_EXPONENT;
    let words = params.h2p.words();
    let mut q_int = Ibz::<N>::from_digits(&q[..words]);
    debug_assert_eq!(q_int.bitsize() as u32, a);
    q_int.set_bound(a as i32 + 1);

    // N = q (2^a - q) < 2^(2a - 2), coprime to n(I_sk); the bounds are
    // tightened to the public sizes because the constant-time reductions
    // inside Qlapoty size their work from them
    let two_a = Ibz::<N>::one().mul_2exp(a);
    let mut n = q_int.mul(&two_a.sub(&q_int));
    n.set_bound(2 * a as i32);
    if !n.gcd(&sk.secret_ideal.norm).is_one() {
        return None;
    }

    // I_chall of norm N, I = I_sk ∩ I_chall, phi = IdealToIsogeny(I)
    let one = QuatAlgElem::<N>::set(1, 1, 0, 0, 0);
    let (ichall, split) = QuatIdeal::random_given_arbitrary_odd_norm(&n, &one, alg, rng)?;
    let inter = QuatIdeal::intersect_o0(&ichall, &sk.secret_ideal, Some(&split));
    let out = ideal_to_isogeny_qlapoty::<L, N>(&inter, alg, act, rng, stats)?;
    let mut e_sig = out.codomain;
    let mut basis = out.basis;

    // I_chall is the inert ideal times the principal ideal of the Gaussian
    // element u + iv (norm u^2 + v^2 dividing N); the intersection above
    // covers the inert part, and the principal part is the endomorphism
    // u + iv of E0, applied to the basis images through its action matrix
    // (as SQIsign applies the split part of its auxiliary ideal)
    endomorphism_application_even_basis(&mut basis, &e_sig, &split, f, true, alg, act)?;

    // (P_sig, Q_sig) = [q^-1] M_sk (phi(P0), phi(Q0)), reduced to E_sig[2^(a+2)]
    let two_t = Ibz::<N>::one().mul_2exp(t);
    let t_inv = q_int.invmod(&two_t)?;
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

/// The salt source of `Sign`.
pub enum SaltMode<'a, R: Rng> {
    /// `salt` and all later randomness from `SHAKE256(sk || msg)`: the
    /// default, signatures are a function of `(sk, msg)`.
    Deterministic,
    /// Fresh entropy for the signing stream.
    Randomized(&'a mut R),
}

/// `Sign(sk, msg)` of Figure 8. `None` on randomness failure or an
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
        SaltMode::Deterministic => {
            signing_rng_deterministic(sk.to_bytes_with(params, level.fp_bytes, &mut skbuf), msg)
        }
        SaltMode::Randomized(entropy) => signing_rng_randomized(entropy)?,
    };
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf);
    let mut salt = [0u8; MAX_SALT_BYTES];
    let sb = params.h2p.salt_bytes;
    // a few retries cover the negligible non-coprimality and failure events
    for _ in 0..8 {
        let (q, tag, attempts) =
            sample_salt_and_prime(&params.h2p, evk, msg, &mut salt[..sb], &mut rng)?;
        stats.hash_attempts += attempts;
        if let Some((curve, basis)) =
            gen_isogeny::<L, N>(level, sk, &q, &mut rng, &mut stats.id2iso)
        {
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

/// `RandSK(sk, rho)` for salt-PRISM (ePrint 2026/2312, Section 9,
/// [`crate::rk`]): the derived secret key, whose public key equals
/// `RandPK(sk.pk, rho)`.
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

/// `VerKey(pk, sk)` for salt-PRISM ([`crate::rk`]).
pub fn ver_key<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    pk: &PublicKey<L>,
    sk: &SecretKey<L, N>,
    rng: &mut impl Rng,
) -> bool {
    crate::rk::ver_key_torsion(&level.alg, &level.act, level.params.torsion(), pk, sk, rng)
}
