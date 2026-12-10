//! ECLIPSE signing crate.
//!
//! Key generation and signing live here; verification lives in
//! [`eclipse_verify`], which this crate re-exports. The workspace is being
//! built bottom-up, field layer first, and this crate exists so the
//! `eclipse-verify` / `eclipse-rs` split is fixed from the start (a verifier links
//! only `eclipse-verify`). Today it holds the signing-side precomputed
//! constants, the fixed-precision integer layer (`mp`), the quaternion
//! layer (`quat`) and the ideal-to-isogeny translation (`id2iso`).
#![no_std]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub use eclipse_verify;

// ECLIPSE in dimension 4, the signer's side: experimental, behind the
// feature `dim4` (the module documents itself).
#[cfg(feature = "dim4")]
pub mod dim4;
pub mod eclipse;
/// BIP32-shaped profiles of `RandSK` (provisional until R05).
pub mod hd;
pub mod id2iso;
/// MIKE key compatibility, the signer's side: the ECLIPSE secret key of a
/// MIKE key pair, from the MIKE secret ("one key, both roles").
pub mod mike;
pub mod mp;
pub mod precomp;
pub mod quat;
pub mod rk;
pub mod salt_prism;
