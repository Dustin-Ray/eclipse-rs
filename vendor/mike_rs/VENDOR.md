# mike_rs, vendored

MIKE as released, for the example and the tests of "one key, both roles"
in eclipse-rs (README, "Randomisable keys"; ePrint 2026/2312, Section
10). The published crates `eclipse-rs` and `eclipse-verify` do not depend
on this crate: it is a dev-dependency of `eclipse-rs` (the example
`one_key`, the tests behind `--features mike-compat`) and a dependency of
the unpublished benchmark tool, and CI checks `cargo tree` for that.

| | |
|---|---|
| upstream | <https://github.com/tensor-MIKE/mike_rs> |
| commit | `0d79121dad71d1211c68f1f20e4d843fd44faf91` ("allow mike_rs to compile stable builds of rust by upgrading the fp2 crate to 0.5", 2026-10-06 16:14:56 +0100) |
| license | Apache-2.0, the file `LICENSE` here is upstream's, byte for byte (SHA-256 `919fea7000372cb486bb6463307c230424841efc5ac8fdbcb2c48a1db0902e35`); the eclipse-rs workspace is Apache-2.0 OR MIT, so the vendored crate is used under Apache-2.0 |
| copied | `Cargo.toml`, `LICENSE`, `README.md`, `.gitignore`, `src/`, `benches/`; not copied: `.git`, `.github/` (upstream's CI), `Cargo.lock` (the workspace lock file applies) |

## What changed

One parameter set added, nothing else:

- `src/fields/mod.rs`: the modulus `MIKE_SQI_I_MODULUS` of
  `p = 3 * 2^324 - 1` (six 64-bit limbs) and the field types `MikeSqiIFp`,
  `MikeSqiIFp2` through the `fp2` crate's macros, as the other moduli.
- `src/mike/public_parameters.rs`: the module `mike_p324_3_parameters`
  with `F = 324`, `C = 3`, `E = 228`, `N_P324_3 = 29` and the constants `A`,
  `A24 = (A + 2) / 4`, `x(P)`, `x(Q)`, `x(P - Q)` of MIKE's starting curve
  and its basis of `E_0[2^(e+2)]`, in the layout of the other sets.
- `src/mike/mod.rs`: the instance `MIKE_P324_3`.
- `src/mike/test_data.rs` and the known-answer test macro in
  `src/mike/mike_impl.rs`: the module `mike_p324_3_test_data` (Alice's and
  Bob's keys for the seeds `[0u8; 48]` and `[1u8; 48]` and their shared
  secret) and its `mike_kat!` instantiation, so the crate's own suite covers
  the new set the way it covers the published ones.
- `Cargo.toml`: `publish = false`.
- `src/elliptic/test_data.rs`: a leading blank line removed, so the
  workspace's `cargo fmt --check` passes; no code changed.

The constants were derived by mike_py (upstream
<https://github.com/tensor-MIKE/mike_py>, commit
`4c9bbf330ffaad86d5474526c97f5faeaaa18b36`, Apache-2.0, not vendored),
whose class derives every constant of a set from `(f, c, e)` exactly as it
does for its own sets (`Mike._precompute_starting_curve_data`): the
starting curve `E_0: y^2 = x^3 - x` carried to its Montgomery model with
`Q_0` above `(0, 0)`, the basis of `E_0[2^(f-1)]` lifted to order `2^f`
and multiplied by `2^(f - e - 2)`. The command, from `sage/mike_compat` of
eclipse-rs with a SageMath 10 Python:

```
MIKE_PY=/path/to/mike_py python mike_record.py shared ../../crates/eclipse-rs/tests/vectors/mike_p324_3.txt --params /tmp/out
```

writes the record the eclipse-rs test reads and, in `/tmp/out`, the two
modules above as pasted here. The test-data seeds are the ones upstream's
`mike_kat!` tests use, so `cargo test -p mike_rs` at this set is mike_rs
against mike_py byte for byte: key generation and shared secret. MIKE's
other sets are untouched; MIKE's own level-I sets stay selectable as
upstream has them (`MIKE_I`, with `--features conservative_parameters` for
the rigorous one).

## Why this prime

ECLIPSE's level-I prime, `3 * 2^324 - 1`, carries MIKE unchanged with its
fast level-I walk length `e = 228` (`e <= f - 2` holds with room, `E_0[2^(e+2)]`
is rational). Asked on the pqc-forum list on 2026-10-06 whether MIKE could
run on it, one of MIKE's authors answered: "we can use any prime p as long
as a large enough power of 2 divides p+1 ... for your use case you could
simply reuse the exact same primes as for SQIsign". The alternative, ECLIPSE
on MIKE's published primes, was built and measured too and is the appendix
of the paper; it is not shipped.
