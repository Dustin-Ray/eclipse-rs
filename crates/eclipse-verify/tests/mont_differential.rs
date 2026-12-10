//! The hash's Miller-Rabin test (`hash::probable_prime`) against a
//! big-integer Miller-Rabin on random odd numbers of every word count the
//! fixed-precision domain allows, primes of known status among them, under
//! both field-kernel paths on x86-64 (the assembly kernels of `mont_asm`
//! for 6 to 11 words and moduli below `2^(64 nw - 2)`, the portable CIOS
//! otherwise). Word counts, bit lengths at and just above the assembly
//! bound, and both paths must give the same verdicts as the big integers.

use eclipse_verify::hash::{probable_prime, MAX_DEGREE_WORDS};
use eclipse_verify::rng::Rng;
use num_bigint::BigUint;
use num_traits::{One, Zero};

/// xorshift128+, enough for test inputs and as the rounds' base source.
struct Xs(u64, u64);
impl Xs {
    fn next(&mut self) -> u64 {
        let mut s1 = self.0;
        let s0 = self.1;
        self.0 = s0;
        s1 ^= s1 << 23;
        self.1 = s1 ^ s0 ^ (s1 >> 17) ^ (s0 >> 26);
        self.1.wrapping_add(s0)
    }
}
impl Rng for Xs {
    fn fill(&mut self, out: &mut [u8]) -> bool {
        for c in out.chunks_mut(8) {
            let w = self.next().to_le_bytes();
            c.copy_from_slice(&w[..c.len()]);
        }
        true
    }
}

fn random_odd(r: &mut Xs, bits: u32) -> BigUint {
    let words = bits.div_ceil(64) as usize;
    let mut limbs: Vec<u64> = (0..words).map(|_| r.next()).collect();
    let top = bits - 64 * (words as u32 - 1);
    if top < 64 {
        limbs[words - 1] &= (1u64 << top) - 1;
    }
    limbs[words - 1] |= 1u64 << (top - 1);
    limbs[0] |= 1;
    BigUint::new(
        limbs
            .iter()
            .flat_map(|w| [*w as u32, (*w >> 32) as u32])
            .collect(),
    )
}

/// Miller-Rabin with `rounds` bases from `r`, on big integers.
fn big_mr(n: &BigUint, rounds: usize, r: &mut Xs) -> bool {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if *n < BigUint::from(4u32) {
        return *n >= two;
    }
    if (n & &one).is_zero() {
        return false;
    }
    let nm1 = n - &one;
    let s = nm1.trailing_zeros().unwrap();
    let d = &nm1 >> s;
    'rounds: for _ in 0..rounds {
        let base = loop {
            let b = random_odd(r, n.bits() as u32) % n;
            if b >= two && b < nm1 {
                break b;
            }
        };
        let mut y = base.modpow(&d, n);
        if y.is_one() || y == nm1 {
            continue;
        }
        for _ in 1..s {
            y = (&y * &y) % n;
            if y == nm1 {
                continue 'rounds;
            }
        }
        return false;
    }
    true
}

fn limbs(n: &BigUint, words: usize) -> Vec<u64> {
    let mut out = n.to_u64_digits();
    out.resize(words, 0);
    out
}

/// Random odd numbers of `bits` bits in `words` words: verdicts agree.
fn agree(bits: u32, words: usize, count: usize, r: &mut Xs, primes: &mut usize) {
    for _ in 0..count {
        let n = random_odd(r, bits);
        let expect = big_mr(&n, 16, r);
        let got = probable_prime(&limbs(&n, words), 16, r);
        assert_eq!(got, expect, "{bits} bits in {words} words: {n}");
        *primes += expect as usize;
    }
}

fn all_sizes(label: &str) {
    let mut r = Xs(0x1234_5678_9abc_def1, 0x0fed_cba9_8765_4321);
    let mut primes = 0;
    for words in 2..=MAX_DEGREE_WORDS {
        let wbits = 64 * words as u32;
        // the degrees' shapes (1 and 17 bits in the top word), the assembly
        // bound itself, and the two lengths above it that use the fallback
        for bits in [wbits - 63, wbits - 47, wbits - 2, wbits - 1, wbits] {
            agree(
                bits,
                words,
                if words >= 9 { 6 } else { 12 },
                &mut r,
                &mut primes,
            );
        }
        // leading zero words in the slice
        agree(wbits - 63, words + 1, 4, &mut r, &mut primes);
    }
    assert!(primes > 0, "{label}: no prime among the samples");
    // known primes and composites of the relevant sizes
    let two = BigUint::from(2u32);
    for (e, prime) in [(521u32, true), (607, true), (523, false), (601, false)] {
        let n = two.pow(e) - BigUint::one();
        let words = n.bits().div_ceil(64) as usize;
        assert_eq!(
            probable_prime(&limbs(&n, words), 20, &mut r),
            prime,
            "2^{e} - 1"
        );
    }
    // a Carmichael-like strong pseudoprime to base 2 is still rejected
    // with random bases: 2^520 + ... skip; the square of a prime is composite
    let p = loop {
        let c = random_odd(&mut r, 200);
        if big_mr(&c, 20, &mut r) {
            break c;
        }
    };
    let sq = &p * &p;
    assert!(!probable_prime(&limbs(&sq, 7), 20, &mut r), "p^2");
    eprintln!("{label}: {primes} primes among the random samples");
}

/// One test, so that the process-wide kernel choice is not flipped under
/// a concurrent run: the detected kernels first (the assembly on a CPU
/// with BMI2 and ADX), then the portable ones.
#[test]
fn verdicts_match_big_integers_on_both_paths() {
    eclipse_verify::fp::force_auto_arithmetic();
    all_sizes(eclipse_verify::fp::arithmetic_backend());
    eclipse_verify::fp::force_portable_arithmetic();
    all_sizes("forced portable");
    eclipse_verify::fp::force_auto_arithmetic();
}
