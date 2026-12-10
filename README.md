# eclipse-rs

A pure Rust implementation of ECLIPSE, the prime-degree variant of PRISM
with its salt ([ePrint 2026/443](https://eprint.iacr.org/2026/443),
Section 5), on the SQIsign round-3 primes: key generation, signing and
verification at levels I, III and V, with 83 / 129 / 169-byte public keys
and 206 / 300 / 388-byte signatures. The implementation is described in
[ePrint 2026/2312](https://eprint.iacr.org/2026/2312). The verifier is
`no_std` and heap-free; the substrate reproduces the SQIsign reference's
300 known-answer vectors byte for byte. MSRV 1.85.

[![CI](https://github.com/Dustin-Ray/eclipse-rs/actions/workflows/ci.yml/badge.svg)](https://github.com/Dustin-Ray/eclipse-rs/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/eclipse-rs.svg)](https://crates.io/crates/eclipse-rs)
[![docs.rs](https://docs.rs/eclipse-rs/badge.svg)](https://docs.rs/eclipse-rs)
[![license](https://img.shields.io/badge/license-Apache--2.0%20OR%20MIT-blue.svg)](#license)

> **Experimental, not for production.** A 2026 construction, its first
> implementation, no independent audit. Verification handles no secrets;
> signing is variable-time by design.
>
> **Strong unforgeability.** Theorem 1 of ePrint 2026/2312 (Section 7)
> proves SUF-CMA in the random oracle model under Problem 4 of the salted
> PRISM paper, an oracle returning uniformly random isogenies of the
> hashed prime degrees, with the membership test idealised.

## Quick start

```rust
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::eclipse::{Level1Key, Level3Key, PublicKey, Signature, VerifyOptions};
use eclipse_verify::params::Level1;
use eclipse_verify::rng::NoRng;

let mut rng = ShakeRng::new(&os_entropy, b"key");   // 32 bytes of OS entropy; any `Rng`

// generate, sign, verify
let sk = Level1Key::generate(&mut rng)?;
let sig = sk.sign(b"hello world")?;
assert!(sk.public_key().verify(b"hello world", &sig, &mut rng));

// the wire: 83-byte public key, 206-byte signature, strict decoders
let pk_bytes = sk.public_key().to_bytes(&mut pk_buf);
let sig_bytes = sig.to_bytes(&mut sig_buf)?;
let pk = PublicKey::<Level1>::from_bytes(pk_bytes)?;
let sig = Signature::<Level1>::from_bytes(&pk, sig_bytes)?;
assert!(pk.verify(b"hello world", &sig, &mut rng));

// the default profile: Miller-Rabin bases derived from the digest (64
// rounds at level I), the same verdict for every verifier, no RNG read
assert!(pk.verify_with(b"hello world", &sig, &mut NoRng, &VerifyOptions::DEFAULT));

// levels III and V are a type parameter
let sk3 = Level3Key::generate(&mut rng)?;
```

Signatures are deterministic in `(sk, msg)`; `sign_randomized` draws a
fresh salt, `pk.prepare()` does the per-key work once. For a verifier only,
depend on [`eclipse-verify`](https://crates.io/crates/eclipse-verify). The
full program is [`examples/quickstart.rs`](crates/eclipse-rs/examples/quickstart.rs).

## Randomisable keys

`RandPK` derives a child public key from a public key and a public value
`rho`, `RandSK` derives the matching signing key, and `VerKey` checks the
pair. A signature under a derived key verifies there and nowhere else
(ePrint 2026/2312, Section 9). Child key derivation, commitment tweaks and
one-time recipient keys are built on it, following
[conduition's checklist](https://conduition.io/cryptography/isogenies-intro).
At level I a MIKE key pair is also an ECLIPSE key pair, on the shared prime
`3 * 2^324 - 1` (Section 10).

```rust
use eclipse_rs::eclipse::{Level1Key, PublicKey};
use eclipse_verify::hd;
use eclipse_verify::params::Level1;
use mike_rs::mike::MIKE_P324_3;

// One key: a MIKE key pair is an ECLIPSE key pair.
let (mike_pk, mike_sk) = MIKE_P324_3.keygen_seeded(&seed)?;
let pk = PublicKey::<Level1>::from_mike_bytes(&mike_pk.encode())?;
let sk = Level1Key::from_mike_secret(&mike_sk.encode())?;

// RandPK from public data, RandSK by the signer, VerKey on the pair.
let child_pk = pk.randomise(rho)?;
let child_sk = sk.randomise(rho)?;
assert!(child_sk.ver_key(&child_pk, &mut rng));

// The child is an ordinary key: it signs, and only it verifies.
let sig = child_sk.sign(b"hello world")?;
assert!(child_pk.verify(b"hello world", &sig, &mut rng));
assert!(!pk.verify(b"hello world", &sig, &mut rng));

// Child keys: unhardened from the public key, hardened from the secret key.
let unhardened_pk = hd::derive_child_unhardened(&pk, 7)?;
let unhardened_sk = sk.derive_child_unhardened(7)?;
let (hardened_sk, hardened_pk) = sk.derive_child_hardened(7)?;

// Commitment tweak: the output key commits to `root` and can still sign.
let output_pk = hd::tweak_public_key(&pk, &root)?;
let output_sk = sk.tweak(&root)?;
assert!(hd::verify_commitment(&output_pk, &pk, &root));

// One-time recipient key: a MIKE shared secret picks the output key.
let paid_pk = hd::silent_payment_output(&pk, &sender_sk.shared_secret(&mike_pk)?, 0)?;
let spend_sk = sk.silent_payment_spend(&mike_sk.shared_secret(&sender_pk)?, 0)?;
```

This runs as [`examples/one_key.rs`](crates/eclipse-rs/examples/one_key.rs).
Where each item stands:

| item | state |
|---|---|
| one key: MIKE key pair re-encoded and derived | done |
| sign and verify, one accepted encoding | done |
| unhardened child derivation, from the public key | done |
| hardened child derivation, from the secret key | done |
| commitment tweak | done |
| one-time recipient keys | done |
| key agreement (MIKE) | done |
| multi-party signing | pending |

Keys start on the MIKE side: a key from ECLIPSE's key generation is not a
MIKE key. `RandPK` children sign but do not do key agreement. The joint
security of one curve in both roles is not analysed. There is no NUMS
point, so a commitment cannot provably disable the untweaked key. The `rho`
domains are provisional. A Lean 4 proof that a key and an accepted
signature have one encoding is not yet in this repository.

## Which arithmetic a build gets

| target | field arithmetic |
|---|---|
| x86-64 with BMI2 and ADX (Intel Broadwell and later, AMD Zen and later) | inline assembly (`mulx`/`adcx`/`adox`, the reference's `broadwell` schedule), chosen at run time from CPUID |
| x86-64 without them | the same saturated layout's portable kernels, about 2.8x slower at verification |
| other architectures | the generated radix backends (unsaturated limbs), the portable code path |

No compiler flags are needed or wanted. `ECLIPSE_FORCE_PORTABLE=1` runs the
portable kernels for testing.

## Performance

Benchmarks are of the default build (`cargo bench -p eclipse-bench`, no
features, no `RUSTFLAGS`), in `rdtsc` megacycles, one session with the C
reference's `broadwell` build on the same machine.

Session of 2026-10-07 (Intel Xeon @ 2.80 GHz), millions of cycles; signing
is the mean of 1000 signatures:

| level | verify (cold) | verify (prepared key) | sign | SQIsign v3 verify (C `broadwell`) | SQIsign v3 sign (C `broadwell`) |
|---|---|---|---|---|---|
| I | 22.3 | 18.2 | 36.0 | 11.1 | 95.1 |
| III | 49.7 | 40.9 | 142.3 | 29.4 | 343.0 |
| V | 121.0 | 100.7 | 254.0 | 76.0 | 706.1 |

Verification costs 2.0 / 1.7 / 1.6 times the reference's assembly build
(1.6 / 1.4 / 1.3 with a prepared key); signing is 2.6 / 2.4 / 2.8 times
faster. Deriving an ECLIPSE key from a MIKE secret costs 1.1 to 1.3 key
generations.

## Parameter sets

| set | prime | for | public key | signature | sign / verify (level I, Mcycles) |
|---|---|---|---|---|---|
| `Shared` (default) | `3·2^324 − 1` | ECLIPSE's published parameters; MIKE runs on it unmodified | 83 B | 206 B | 43.8 / 24.1 |
| `MikeRigorousL1` | `117·2^374 − 1` | holders of MIKE keys at MIKE's own rigorous set | 97 B | 220 B | 168 / 32.7 |

Levels III and V are `Level3` / `Level5` on the other two round-3 primes
(129 / 300 and 169 / 388 bytes). A parameter set is a compile-time type,
never a runtime choice: every set needs generated assembly and constants
that are reviewed, and a key on one prime means nothing on another.
Signing on `MikeRigorousL1` costs four times the shared set's because the
norm-equation search grows with the cofactor.
A shorter-signature profile (`Level1ChainKey`, `e' = 169`, 197-byte signatures) is
opt-in for signers bounded to `2^40` signatures per key.

## About

PRISM is a 2026 signature scheme from the SQIsign family: the message is
hashed to a degree and the signature is one isogeny of that degree.
SQIsign cannot be strongly unforgeable ([ePrint 2026/1305](https://eprint.iacr.org/2026/1305));
ECLIPSE has no auxiliary isogeny for the hash to miss, and its authors
published it without parameters or code. This is its first implementation,
on a byte-exact Rust port of the SQIsign round-3 substrate. Neither scheme
has been standardized.

## License

Apache-2.0 OR MIT. The substrate is a port of the-sqisign at `nist-v3`
(Apache-2.0); `vendor/mike_rs` is MIKE's Rust implementation (Apache-2.0,
one parameter set added, see its VENDOR.md).
