//! BIP32-shaped profiles of `RandPK` on the verifier's side (the
//! checklist of conduition.io/cryptography/isogenies-intro): unhardened child
//! keys from the public key and an index, Taproot-shaped commitments of a
//! 32-byte root into a public key, and the silent-payment output key from a
//! shared secret. Each is `RandPK(vk, rho)` with `rho` a SHA3-256 of a
//! domain string and the public inputs; no new cryptography. The domain
//! strings and the path format are provisional until R05 formalizes them.

use crate::eclipse::SufLevel;
use crate::salt_prism::{PublicKey, MAX_PUBLICKEY_BYTES};
use sha3::{Digest, Sha3_256};

/// Domain of the unhardened child derivation (provisional until R05).
pub const HD_DS: &[u8] = b"eclipse-hd";
/// Domain of the hardened child derivation (provisional until R05).
pub const HD_HARDENED_DS: &[u8] = b"eclipse-hd-hardened";
/// Domain of the Taproot-shaped tweak (provisional until R05).
pub const TWEAK_DS: &[u8] = b"eclipse-tweak";
/// Domain of the silent-payment output derivation (provisional until R05).
pub const SP_DS: &[u8] = b"eclipse-sp";

/// `SHA3-256(ds || parts...)`.
pub fn rho(ds: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(ds);
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// The bytes of a public key, as every `rho` below absorbs them.
fn pk_bytes<L: SufLevel>(vk: &PublicKey<L>) -> ([u8; MAX_PUBLICKEY_BYTES], usize) {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    let n = vk.to_bytes(&mut buf).len();
    (buf, n)
}

/// `rho` of the unhardened child `index` of `vk`: `SHA3-256("eclipse-hd" ||
/// vk || index)`, computable by anyone holding the public key.
pub fn child_rho<L: SufLevel>(vk: &PublicKey<L>, index: u32) -> [u8; 32] {
    let (b, n) = pk_bytes(vk);
    rho(HD_DS, &[&b[..n], &index.to_le_bytes()])
}

/// The unhardened child public key (BIP32 `CKDpub` shape): `RandPK(vk,
/// child_rho(vk, index))`.
pub fn derive_child_unhardened<L: SufLevel>(vk: &PublicKey<L>, index: u32) -> Option<PublicKey<L>> {
    vk.randomise(&child_rho(vk, index))
}

/// `rho` of the Taproot-shaped commitment of `root` into `internal_vk`:
/// `SHA3-256("eclipse-tweak" || internal_vk || root)`.
pub fn tweak_rho<L: SufLevel>(internal_vk: &PublicKey<L>, root: &[u8; 32]) -> [u8; 32] {
    let (b, n) = pk_bytes(internal_vk);
    rho(TWEAK_DS, &[&b[..n], root])
}

/// The output key committing to `root` (BIP341 shape): `RandPK(internal_vk,
/// tweak_rho)`. No NUMS point exists here, so an output cannot disable its
/// key path the way a script-path-only Taproot output does.
pub fn tweak_public_key<L: SufLevel>(
    internal_vk: &PublicKey<L>,
    root: &[u8; 32],
) -> Option<PublicKey<L>> {
    internal_vk.randomise(&tweak_rho(internal_vk, root))
}

/// The script path: whether `output_vk` is `internal_vk` tweaked by `root`,
/// recomputed from public data.
pub fn verify_commitment<L: SufLevel>(
    output_vk: &PublicKey<L>,
    internal_vk: &PublicKey<L>,
    root: &[u8; 32],
) -> bool {
    match tweak_public_key(internal_vk, root) {
        Some(expected) => {
            let (a, n) = pk_bytes(output_vk);
            let (b, m) = pk_bytes(&expected);
            a[..n] == b[..m]
        }
        None => false,
    }
}

/// `rho` of silent-payment output `k` from a key-agreement `shared` secret:
/// `SHA3-256("eclipse-sp" || shared || k)`; only the two parties to the
/// agreement can compute it.
pub fn silent_payment_rho(shared: &[u8], k: u32) -> [u8; 32] {
    rho(SP_DS, &[shared, &k.to_le_bytes()])
}

/// The silent-payment output key (BIP352 shape): `RandPK(recipient_vk,
/// silent_payment_rho(shared, k))`; the sender puts nothing but this key on
/// the wire.
pub fn silent_payment_output<L: SufLevel>(
    recipient_vk: &PublicKey<L>,
    shared: &[u8],
    k: u32,
) -> Option<PublicKey<L>> {
    recipient_vk.randomise(&silent_payment_rho(shared, k))
}
