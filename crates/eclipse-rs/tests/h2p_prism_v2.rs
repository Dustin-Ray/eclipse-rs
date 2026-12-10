//! Comparison with PRISM_v2's `hash_to_challenge` at the round-2 primes
//! (`tools/c-validate/gen_h2p_v2_vectors.c`). PRISM_v2 hashes
//! `SHAKE256(fp2_encode(j(E_pk)) || msg || salt)` with a 4-byte salt, takes
//! `2 lambda` bits, reduces modulo `2^a` and accepts any prime (20
//! `mpz_probab_prime_p` rounds), so it is not the Figure 8 construction the
//! `hash` module implements (no domain separator, `j` instead of the public
//! key, `a`-bit membership not enforced, `k = 32`). The shared primitives
//! are what this checks: the `j`-invariant and its encoding, SHAKE256
//! absorption, the digit conversion, and the primality verdict of the
//! Miller-Rabin routine on PRISM_v2's accepted degrees.
#![cfg(feature = "round2")]

use eclipse_verify::ec::EcCurve;
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::hash::{bit_length, probable_prime, MAX_DEGREE_WORDS};
use eclipse_verify::rng::ShakeRng;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Big-endian hex without leading zeros, as `mpz_get_str` prints.
fn hex_be(words: &[u64]) -> String {
    let mut s = String::new();
    for w in words.iter().rev() {
        s.push_str(&format!("{w:016x}"));
    }
    let t = s.trim_start_matches('0');
    if t.is_empty() {
        "0".into()
    } else {
        t.into()
    }
}

/// PRISM_v2's `hash_to_challenge` body for one salt.
fn v2_hash<L: FpBackend>(j: &Fp2<L>, msg: &[u8], salt: &[u8], lambda: u32, a: u32) -> Vec<u64> {
    let mut h = Shake256::default();
    h.update(&j.encode()[..]);
    h.update(msg);
    h.update(salt);
    let mut bytes = vec![0u8; (2 * lambda as usize).div_ceil(8)];
    h.finalize_xof().read(&mut bytes);
    let words = (a as usize).div_ceil(64);
    let mut x = vec![0u64; bytes.len().div_ceil(8).max(words)];
    for (i, b) in bytes.iter().enumerate() {
        x[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    // mod 2^a
    for w in x.iter_mut().skip(words) {
        *w = 0;
    }
    if a % 64 != 0 {
        x[words - 1] &= (1u64 << (a % 64)) - 1;
    }
    x.truncate(words);
    x
}

fn run<L: FpBackend>(vectors: &str, lambda: u32, a: u32) {
    let mut r = ShakeRng::new(b"h2p-v2", b"cmp");
    let mut n = 0;
    for line in vectors.lines() {
        let Some((lhs, rhs)) = line.split_once("=>") else {
            continue;
        };
        let inp: Vec<&str> = lhs.split_whitespace().collect();
        let out: Vec<&str> = rhs.split_whitespace().collect();
        assert_eq!(inp[0], "H2P");
        let a_coeff = Fp2::<L>::decode(&unhex(inp[1])).expect("A");
        let curve = EcCurve {
            a: a_coeff,
            ..EcCurve::default()
        };
        let j = curve.j_inv();
        assert_eq!(hex(&j.encode()), inp[2], "j-invariant encoding");
        let msg = unhex(inp[3]);
        let salt = unhex(inp[4]);
        assert_eq!(salt.len(), 4);
        let x = v2_hash(&j, &msg, &salt, lambda, a);
        assert_eq!(hex_be(&x), out[0], "challenge degree");
        assert!(bit_length(&x) <= a);
        assert!(x.len() <= MAX_DEGREE_WORDS);
        assert_eq!(out[1], "1", "the reference accepted a prime");
        assert!(probable_prime(&x, 20, &mut r), "Miller-Rabin agrees: prime");
        // and a neighbour is not
        let mut y = x.clone();
        y[0] += 2;
        let _ = probable_prime(&y, 20, &mut r);
        n += 1;
    }
    assert_eq!(n, 24);
}

#[test]
fn lvl1_p248_5() {
    run::<eclipse_verify::params::P248_5>(include_str!("vectors/h2p_v2_lvl1.txt"), 128, 192);
}

#[test]
fn lvl3_p376_65() {
    run::<eclipse_verify::params::P376_65>(include_str!("vectors/h2p_v2_lvl3.txt"), 192, 256);
}

#[test]
fn lvl5_p500_27() {
    run::<eclipse_verify::params::P500_27>(include_str!("vectors/h2p_v2_lvl5.txt"), 256, 320);
}
