# eclipse-verify

The verification half of [eclipse-rs](https://crates.io/crates/eclipse-rs):
ECLIPSE, the prime-degree variant of PRISM (ePrint 2026/443, Section 5)
with its Section 6 salt, on the SQIsign round-3 primes at levels I, III
and V, in pure Rust. `no_std`, heap-free, no quaternion algebra and no big
integers: field and curve arithmetic, the theta-model `(2,2)`-isogeny chain
with its pull-back, the scalar check and the strict byte codecs. The
implementation is described in
[ePrint 2026/2312](https://eprint.iacr.org/2026/2312).

## Usage

```rust
use eclipse_verify::params::Level1;
use eclipse_verify::rng::Rng;
use eclipse_verify::eclipse::{PublicKey, Signature};

fn check(pk: &[u8], sig: &[u8], msg: &[u8], rng: &mut impl Rng) -> bool {
    let Some(pk) = PublicKey::<Level1>::from_bytes(pk) else { return false };        // 83 bytes
    let Some(sig) = Signature::<Level1>::from_bytes(&pk, sig) else { return false }; // 206 bytes
    pk.verify(msg, &sig, rng)
}
```

The level is a type: `Level3` and `Level5` are the other two parameter
sets (129 / 300 and 169 / 388 bytes), `Level1Chain` the chain profile
(`e' = 169`, 197-byte signatures, for signers bounded to `2^40` signatures
per key). The verifier's randomness argument is not read under the shipped
profile (`NoRng` will do): the Miller-Rabin bases of the degree test are
derived from the digest. `pk.prepare()` does the per-key work once for a
verifier that sees many signatures under one key, and the prepared key's
`verify_bytes` decodes and verifies in one pass; `verify_batch` takes a
slice of items. `pk.randomise(rho)` is `RandPK`, the derived public key
from public data; `PublicKey::<Level1>::from_mike_bytes` is the ECLIPSE
public key a MIKE public key names at the shared level-I prime (the
repository README, "Randomisable keys").

## Formats

| | I | III | V |
|---|---|---|---|
| public key | 83 | 129 | 169 |
| signature | 206 | 300 | 388 |

Three of the four basis coefficients are transmitted; the fourth is
recovered from two Weil pairings with no residual bits. The decoder
rejects every non-canonical encoding, so an accepted signature has exactly
one byte form.

## Arithmetic

On x86-64 with BMI2 and ADX the field arithmetic is inline assembly in the
SQIsign reference's `broadwell` schedule, chosen at run time from CPUID;
without them, portable kernels of the same layout; on other
architectures, the generated radix backends. No compiler flags are needed;
`ECLIPSE_FORCE_PORTABLE=1` selects the portable kernels for testing.

## Features

- `round2`: the SQIsign round-2 primes, only for the cross-check against
  PRISM_v2. Off by default.
- `toy`: the 17-bit prime of the Sage model, verification only. Off by
  default.

```toml
eclipse-verify = "0.1"
```

## License

Apache-2.0 OR MIT
