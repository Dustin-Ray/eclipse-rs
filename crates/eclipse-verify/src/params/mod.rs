//! Parameter sets.
//!
//! Every prime used by SQIsign and PRISM has the form `p = c * 2^e - 1`.
//! The [`Prime`] trait carries the facts about `p` that the field layer
//! needs; protocol-level parameters (challenge lengths, encodings, ...)
//! will be layered on top in later crates and tickets, so that a prime
//! shared between two parameter sets (round-3 level III and round-2
//! level V both use `27 * 2^500 - 1`) has exactly one field backend.
//!
//! Marker structs are named after the SQIsign reference's build variants
//! (`p324_3` is `3 * 2^324 - 1`) and the round-3 NIST levels are aliases.

use hybrid_array::ArraySize;

/// Facts about a prime `p = c * 2^e - 1` needed by the field layer.
///
/// Only independent, per-prime data belongs here. Anything derivable is
/// computed where it is used.
pub trait Prime: Default + Clone + core::fmt::Debug + 'static {
    /// Number of 64-bit limbs in an `Fp` element (the backend's layout:
    /// unsaturated in the portable backends, saturated in the assembly ones).
    type FpLimbs: ArraySize;
    /// Byte length of a canonical `Fp` encoding, `ceil(log2(p) / 8)`.
    type FpEncodedBytes: ArraySize;
    /// Byte length of a canonical `Fp2` encoding, `2 * FpEncodedBytes`.
    type Fp2EncodedBytes: ArraySize;

    /// The odd cofactor `c`.
    const COFACTOR: u64;
    /// The two-adic exponent `e`: the full `2^e`-torsion of a supersingular
    /// curve over `Fp2` is rational.
    const TWO_ADIC_EXPONENT: u32;
    /// Bit length of the cofactor `c`.
    const COFACTOR_BITLENGTH: usize;
    /// 64-bit words needed for an integer of `log2 p` bits (the reference's
    /// `NWORDS_ORDER`): the width of scalars in the curve layer.
    const ORDER_WORDS: usize;

    /// `p` as canonical little-endian bytes of length `FpEncodedBytes`.
    fn prime_le_bytes() -> &'static [u8];
}

macro_rules! prime_set {
    ($(#[$doc:meta])* $name:ident, $module:ident, limbs = $limbs:ty, bytes = $bytes:ty, bytes2 = $bytes2:ty, c = $c:expr, e = $e:expr, words = $words:expr) => {
        $(#[$doc])*
        #[allow(non_camel_case_types)] // named after the reference's build variant
        #[derive(Default, Clone, Debug)]
        pub struct $name;

        impl Prime for $name {
            type FpLimbs = $limbs;
            type FpEncodedBytes = $bytes;
            type Fp2EncodedBytes = $bytes2;
            const COFACTOR: u64 = $c;
            const TWO_ADIC_EXPONENT: u32 = $e;
            const COFACTOR_BITLENGTH: usize = (64 - ($c as u64).leading_zeros()) as usize;
            const ORDER_WORDS: usize = $words;
            fn prime_le_bytes() -> &'static [u8] {
                &crate::fp::$module::PRIME_LE_BYTES
            }
        }
    };
}

prime_set!(
    /// `p = 3 * 2^324 - 1` (326 bits). SQIsign round 3, NIST level I.
    P324_3,
    p324_3,
    limbs = hybrid_array::sizes::U6,
    bytes = hybrid_array::sizes::U41,
    bytes2 = hybrid_array::sizes::U82,
    c = 3,
    e = 324,
    words = 6
);
/// Limbs of a `P500_27` element: nine unsaturated 57-bit limbs in the
/// generated radix backend (other architectures), eight saturated ones in
/// the x86-64 backend.
#[cfg(not(target_arch = "x86_64"))]
pub type P500_27Limbs = hybrid_array::sizes::U9;
/// Limbs of a `P500_27` element on x86-64.
#[cfg(target_arch = "x86_64")]
pub type P500_27Limbs = hybrid_array::sizes::U8;

prime_set!(
    /// `p = 27 * 2^500 - 1` (505 bits). SQIsign round 3, NIST level III
    /// (and round 2, NIST level V).
    P500_27,
    p500_27,
    limbs = P500_27Limbs,
    bytes = hybrid_array::sizes::U64,
    bytes2 = hybrid_array::sizes::U128,
    c = 27,
    e = 500,
    words = 8
);
prime_set!(
    /// `p = 17 * 2^664 - 1` (669 bits). SQIsign round 3, NIST level V.
    P664_17,
    p664_17,
    limbs = hybrid_array::sizes::U11,
    bytes = hybrid_array::sizes::U84,
    bytes2 = hybrid_array::sizes::U168,
    c = 17,
    e = 664,
    words = 11
);

#[cfg(feature = "round2")]
prime_set!(
    /// `p = 5 * 2^248 - 1` (251 bits). SQIsign round 2, NIST level I.
    /// Kept only to diff against PRISM_v2.
    P248_5,
    p248_5,
    limbs = hybrid_array::sizes::U5,
    bytes = hybrid_array::sizes::U32,
    bytes2 = hybrid_array::sizes::U64,
    c = 5,
    e = 248,
    words = 4
);
#[cfg(feature = "round2")]
prime_set!(
    /// `p = 65 * 2^376 - 1` (383 bits). SQIsign round 2, NIST level III.
    /// Kept only to diff against PRISM_v2.
    P376_65,
    p376_65,
    limbs = hybrid_array::sizes::U7,
    bytes = hybrid_array::sizes::U48,
    bytes2 = hybrid_array::sizes::U96,
    c = 65,
    e = 376,
    words = 6
);

prime_set!(
    /// `p = 117 * 2^374 - 1` (381 bits): MIKE's rigorous level-I prime, the
    /// second shipped level-I set ([`MikeRigorousL1`]), for holders of MIKE
    /// keys at MIKE's own rigorous set. Seven limbs on both backends
    /// (saturated with one limb above the Montgomery fold on x86-64, radix
    /// 55 elsewhere). ECLIPSE's level-I scheme parameters are unchanged on
    /// it; signing costs about four times the shared set's, see the alias.
    P374_117,
    p374_117,
    limbs = hybrid_array::sizes::U7,
    bytes = hybrid_array::sizes::U48,
    bytes2 = hybrid_array::sizes::U96,
    c = 117,
    e = 374,
    words = 6
);
/// Level-I constants on MIKE's rigorous prime.
pub mod mike;

/// The shipped level-I parameter sets. A parameter set is a compile-time
/// type ([`Shared`], [`MikeRigorousL1`]): there is no runtime choice of
/// prime, because every set needs generated field arithmetic and constants
/// that are reviewed, and a key on one prime means nothing on another. The
/// enum names the sets so that a test can walk them: each variant has
/// known-answer files, a bench row and hash-checked MIKE constants, and a
/// set added without them fails CI. Adding one is the recipe in the
/// repository's `docs/ADDING_A_PRIME.md`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterSet {
    /// `3 * 2^324 - 1`, ECLIPSE's published level I, MIKE on it unmodified.
    Shared,
    /// `117 * 2^374 - 1`, MIKE's rigorous level-I prime.
    MikeRigorousL1,
}

impl ParameterSet {
    /// Every shipped set.
    pub const ALL: [ParameterSet; 2] = [ParameterSet::Shared, ParameterSet::MikeRigorousL1];

    /// The prime's module name (`p324_3`, `p374_117`), as the generated files,
    /// the known-answer files and the bench rows name it.
    pub const fn prime_name(self) -> &'static str {
        match self {
            ParameterSet::Shared => "p324_3",
            ParameterSet::MikeRigorousL1 => "p374_117",
        }
    }

    /// `(c, f)` of `p = c * 2^f - 1`.
    pub const fn prime(self) -> (u64, u32) {
        match self {
            ParameterSet::Shared => (Shared::COFACTOR, Shared::TWO_ADIC_EXPONENT),
            ParameterSet::MikeRigorousL1 => {
                (MikeRigorousL1::COFACTOR, MikeRigorousL1::TWO_ADIC_EXPONENT)
            }
        }
    }
}

/// A prime under another profile of the same scheme: `Chain<P324_3>` is
/// the level-I prime carrying the chain profile's parameters (`e' = 169`)
/// where `P324_3` carries the default's. The field arithmetic, the encoded
/// sizes and the precomputed curve constants are the prime's, forwarded,
/// so a profile is a type like a level is ([`Level1Chain`]).
#[derive(Default, Clone, Debug)]
pub struct Chain<L>(core::marker::PhantomData<L>);

impl<L: Prime> Prime for Chain<L> {
    type FpLimbs = L::FpLimbs;
    type FpEncodedBytes = L::FpEncodedBytes;
    type Fp2EncodedBytes = L::Fp2EncodedBytes;
    const COFACTOR: u64 = L::COFACTOR;
    const TWO_ADIC_EXPONENT: u32 = L::TWO_ADIC_EXPONENT;
    const COFACTOR_BITLENGTH: usize = L::COFACTOR_BITLENGTH;
    const ORDER_WORDS: usize = L::ORDER_WORDS;
    fn prime_le_bytes() -> &'static [u8] {
        L::prime_le_bytes()
    }
}

/// NIST level I (round-3 parameters).
pub type Level1 = P324_3;
/// NIST level III (round-3 parameters).
pub type Level3 = P500_27;
/// NIST level V (round-3 parameters).
pub type Level5 = P664_17;
/// The shared level-I set, the default: ECLIPSE's published parameters on
/// `3 * 2^324 - 1`, which MIKE runs on unmodified with `e = 228`.
pub type Shared = P324_3;
/// The second shipped level-I set: ECLIPSE on MIKE's rigorous level-I prime
/// `117 * 2^374 - 1`, for holders of MIKE keys at that set (97-byte public
/// keys, 220-byte signatures). Verification costs 1.4 times the shared
/// set's (32.7 against 24.1 megacycles cold); key generation and signing
/// cost about four times (170 and 168 megacycles mean against 40.7 and
/// 43.8, with maxima near 1 900), because the ideal-to-isogeny translation's
/// norm-equation search tries about 7 700 values per ideal at the cofactor
/// 117 against 268 at the cofactor 3 and takes two thirds of a signature.
/// Choose it only for that key material; the numbers are Sections 13, 13.1
/// and 14 of the repository's bench record.
pub type MikeRigorousL1 = P374_117;
/// The chain profile at level I (`e' = 169`; ePrint 2026/2312, Section 5).
pub type Level1Chain = Chain<P324_3>;
/// The chain profile at level III (`e' = 233`).
pub type Level3Chain = Chain<P500_27>;
/// The chain profile at level V (`e' = 297`).
pub type Level5Chain = Chain<P664_17>;

#[cfg(feature = "toy")]
prime_set!(
    /// `p = 5 * 2^14 - 1` (17 bits): the toy prime of the P11 Sage model, for
    /// verifying its signatures with the Rust verifier. No signing constants.
    P14_5,
    p14_5,
    limbs = hybrid_array::sizes::U2,
    bytes = hybrid_array::sizes::U3,
    bytes2 = hybrid_array::sizes::U6,
    c = 5,
    e = 14,
    words = 1
);

#[cfg(feature = "round2")]
pub mod round2;
pub mod sqisign_v3;
