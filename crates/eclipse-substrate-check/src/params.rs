//! The per-level constants of the protocol, gathered from `eclipse-verify`'s
//! parameter tables and the quaternion and endomorphism data of `eclipse-rs`.

use eclipse_rs::id2iso::E0Actions;
use eclipse_rs::mp::Ibz;
use eclipse_rs::quat::QuatAlg;

/// Everything a level's keygen, sign and verify need besides the field.
pub struct Params<const N: usize> {
    /// The quaternion algebra and its lattice-reduction configuration.
    pub alg: QuatAlg<N>,
    /// The action of `O0` on the precomputed basis of `E0[2^f]`.
    pub act: E0Actions<N>,
    /// `SEC_DEGREE = COM_DEGREE = D_mix`, with the reference's bound.
    pub sec_degree: Ibz<N>,
    /// `CHALLENGE_BITS = lambda`.
    pub challenge_bits: u32,
    /// `RESPONSE_BITS`.
    pub response_bits: u32,
    /// Bytes of a basis-change matrix entry in a signature.
    pub response_bytes: usize,
    /// Bytes of the challenge scalar.
    pub challenge_bytes: usize,
    /// `f`, the 2-adic exponent of `p + 1`.
    pub torsion_even_power: u32,
    /// Bytes of a canonical `Fp` element.
    pub fp_encoded_bytes: usize,
    /// Encoded sizes.
    pub publickey_bytes: usize,
    /// Encoded sizes.
    pub secretkey_bytes: usize,
    /// Encoded sizes.
    pub signature_bytes: usize,
}

macro_rules! level {
    ($(#[$m:meta])* $name:ident, $modname:ident, $qlevel:ident) => {
        $(#[$m])*
        pub fn $name() -> Params<{ eclipse_rs::precomp::$modname::IBZ_NLIMBS }> {
            use eclipse_verify::params::sqisign_v3::$modname as l;
            // the reference declares SEC_DEGREE with bound DEGREE_NORM_BITS + 1
            let mut sec_degree = Ibz::from_le_bytes(&l::DEG_MIX_LE);
            sec_degree.set_bound(l::DEGREE_NORM_BITS as i32 + 1);
            Params {
                alg: eclipse_rs::quat::params::$qlevel(),
                act: eclipse_rs::id2iso::params::$qlevel(),
                sec_degree,
                challenge_bits: l::LAMBDA,
                response_bits: l::RESPONSE_BITS,
                response_bytes: l::RESPONSE_BYTES,
                challenge_bytes: l::CHALLENGE_BYTES,
                torsion_even_power: l::TORSION_EVEN_POWER,
                fp_encoded_bytes: (l::PUBLICKEY_BYTES - 1) / 2,
                publickey_bytes: l::PUBLICKEY_BYTES,
                secretkey_bytes: l::SECRETKEY_BYTES,
                signature_bytes: l::SIGNATURE_BYTES,
            }
        }
    };
}

level!(
    /// NIST level I, `p324_3`.
    level1,
    p324_3,
    level1
);
level!(
    /// NIST level III, `p500_27`.
    level3,
    p500_27,
    level3
);
level!(
    /// NIST level V, `p664_17`.
    level5,
    p664_17,
    level5
);
