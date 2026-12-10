//! BIP32-shaped profiles of `RandSK` on the signer's side, matching
//! [`eclipse_verify::hd`]: the secret keys of unhardened and hardened
//! children, of a Taproot-shaped output and of a silent-payment output.
//! Each is `RandSK(sk, rho)` for the `rho` the verifier-side module
//! defines; the hardened `rho` is `SHAKE`-free `SHA3-256("eclipse-hd-hardened"
//! || sk || index)` over the secret key's bytes, so only the holder can
//! compute it. Domain strings and the path format are provisional until
//! R05 formalizes them.

use crate::eclipse::{SecretKey, SigningLevel};
use crate::salt_prism::MAX_SECRETKEY_BYTES;
use eclipse_verify::hd::{child_rho, rho, silent_payment_rho, tweak_rho, HD_HARDENED_DS};
use eclipse_verify::salt_prism::PublicKey;

/// `rho` of the hardened child `index` of `sk` (BIP32 `CKDpriv` shape):
/// `SHA3-256("eclipse-hd-hardened" || sk || index)` over the secret key's
/// bytes, so a holder of the public key alone cannot compute it.
pub fn hardened_rho<L: SigningLevel<N>, const N: usize>(
    sk: &SecretKey<L, N>,
    index: u32,
) -> [u8; 32] {
    let mut buf = [0u8; MAX_SECRETKEY_BYTES];
    let b = sk.to_bytes(&mut buf);
    rho(HD_HARDENED_DS, &[b, &index.to_le_bytes()])
}

impl<L: SigningLevel<N>, const N: usize> SecretKey<L, N> {
    /// The unhardened child's secret key: `RandSK(sk, child_rho(vk, index))`,
    /// the secret key of [`eclipse_verify::hd::derive_child_unhardened`].
    pub fn derive_child_unhardened(&self, index: u32) -> Option<Self> {
        self.randomise(&child_rho(self.public_key(), index))
    }

    /// The hardened child: its secret key and its public key, both from the
    /// secret alone.
    pub fn derive_child_hardened(&self, index: u32) -> Option<(Self, PublicKey<L>)> {
        let r = hardened_rho(self, index);
        let sk = self.randomise(&r)?;
        let vk = self.public_key().randomise(&r)?;
        Some((sk, vk))
    }

    /// The key path of a Taproot-shaped output: the secret key of
    /// [`eclipse_verify::hd::tweak_public_key`] of this key's public key.
    pub fn tweak(&self, root: &[u8; 32]) -> Option<Self> {
        self.randomise(&tweak_rho(self.public_key(), root))
    }

    /// The spending key of a silent-payment output
    /// ([`eclipse_verify::hd::silent_payment_output`]) from the shared
    /// secret the recipient recomputes.
    pub fn silent_payment_spend(&self, shared: &[u8], k: u32) -> Option<Self> {
        self.randomise(&silent_payment_rho(shared, k))
    }
}
