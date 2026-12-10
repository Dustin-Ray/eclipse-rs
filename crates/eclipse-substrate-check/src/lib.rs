//! SQIsign v3 (round 3, nist-v3) key generation, signing and verification
//! built on the `eclipse-rs` and `eclipse-verify` layers, kept in the tree only to
//! gate the substrate against the NIST known-answer tests: the `.rsp` files
//! of the reference are reproduced byte for byte at all three levels
//! (`tests/kat.rs`). Not published, not a PRISM component, not hardened.
//!
//! The port follows `src/signature/ref/lvlx/{keygen,sign,encode_secret}.c`
//! and `src/verification/ref/lvlx/{verify,common,encode_public}.c` of the
//! reference statement by statement, including the way randomness is
//! consumed: a 48-byte root seed from the caller's entropy source
//! (`randombytes`), and SHAKE256 domain streams `seed || "key"`, `"com"`,
//! `"res"` for the protocol steps next to the default stream `seed ||
//! "def"` the shared routines draw from ([`eclipse_rs::mp::SplitRng`]).
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod drbg;
pub mod encode;
pub mod params;
pub mod protocol;

pub use params::Params;
pub use protocol::{
    hash_to_challenge, keygen, sign, verify, PublicKey, Scalar, SecretKey, Signature,
};

/// Choose the field kernels from the environment, for tests and benchmarks
/// (`eclipse-verify` is `no_std` and cannot read it): `ECLIPSE_FORCE_PORTABLE=1`
/// forces the portable kernels of the x86-64 backends, anything else keeps
/// the run-time detection (assembly when the CPU has BMI2 and ADX). Returns
/// the name of the kernels in use. CI runs the known-answer tests both
/// ways.
pub fn arithmetic_from_env() -> &'static str {
    if std::env::var("ECLIPSE_FORCE_PORTABLE").is_ok_and(|v| v == "1") {
        eclipse_verify::fp::force_portable_arithmetic();
    }
    eclipse_verify::fp::arithmetic_backend()
}
