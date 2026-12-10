//! Properties of the salted hash-to-prime (P08): membership in `Primes_a`
//! against the quaternion layer's BPSW test as an oracle, the candidate
//! shape, the deterministic and randomized salt modes, and the expected
//! number of attempts.

use eclipse_rs::mp::{Ibz, Rng, ShakeRng};
use eclipse_rs::quat::integers::generate_random_prime;
use eclipse_verify::hash::{
    bit_length, hash_to_candidate, hash_to_prime, is_in_primes_a, probable_prime,
    sample_salt_and_prime, signing_rng_deterministic, signing_rng_randomized, Degree,
    HashToPrimeParams, LEVEL1, LEVEL3, LEVEL5, MAX_DEGREE_WORDS,
};

const N: usize = 30;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"h2p")
}

fn digits(x: &Ibz<N>) -> Degree {
    let mut d = [0u64; 11];
    x.to_digits(&mut d);
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out.copy_from_slice(&d[..MAX_DEGREE_WORDS]);
    out
}

fn from_degree(q: &Degree) -> Ibz<N> {
    Ibz::from_digits(q)
}

/// A random prime of exactly `bits` bits (the generator's `bitsize`
/// argument is one below the result's bit length, as in the reference).
fn gen_prime(bits: u32, r: &mut ShakeRng) -> Ibz<N> {
    let q = generate_random_prime::<N>(false, bits - 1, 64, r).unwrap();
    assert_eq!(q.bitsize() as u32, bits);
    q
}

/// The candidate is odd, has exactly `a` bits, and its low `a - 2` bits
/// above the constant one are the hash.
fn candidate_shape(p: &HashToPrimeParams, label: &str) {
    let mut r = rng(label);
    let mut salt = vec![0u8; p.salt_bytes];
    for i in 0..50u32 {
        r.fill(&mut salt);
        let (q, tag) = hash_to_candidate(p, b"evk-bytes", &i.to_le_bytes(), &salt);
        assert_eq!(bit_length(&q), p.a, "exactly a bits");
        assert!(tag[p.tag_bytes()..].iter().all(|&b| b == 0), "tag padded");
        assert_eq!(q[0] & 1, 1, "odd");
        assert!(q[p.words()..].iter().all(|&w| w == 0));
        // different salt, different candidate
        let mut salt2 = salt.clone();
        salt2[0] ^= 1;
        assert_ne!(
            q,
            hash_to_candidate(p, b"evk-bytes", &i.to_le_bytes(), &salt2).0
        );
        // and it depends on evk and msg
        assert_ne!(
            q,
            hash_to_candidate(p, b"evk-byteS", &i.to_le_bytes(), &salt).0
        );
        assert_ne!(
            q,
            hash_to_candidate(p, b"evk-bytes", &(i + 1).to_le_bytes(), &salt).0
        );
    }
}

/// Membership: the BPSW test of the quaternion layer agrees on random
/// a-bit odd numbers and on generated primes; a-bit composites and primes
/// of a - 1 and a + 1 bits are rejected.
fn membership(p: &HashToPrimeParams, label: &str) {
    let mut r = rng(label);
    let a = p.a;
    let words = p.words();
    let two_am1 = Ibz::<N>::one().mul_2exp(a - 1);
    let two_a = Ibz::<N>::one().mul_2exp(a);
    let mut primes = 0;
    for _ in 0..300 {
        let mut x = Ibz::rand_interval(&two_am1, &two_a.sub(&Ibz::one()), &mut r).unwrap();
        if x.is_even() {
            x = x.add(&Ibz::one());
        }
        let oracle = x.probab_prime(64, &mut r);
        let got = is_in_primes_a(&digits(&x)[..words], p, &mut r);
        assert_eq!(got, oracle, "verdicts agree on {}", x.bitsize());
        primes += got as u32;
    }
    assert!(primes > 0, "some a-bit primes were drawn");
    for _ in 0..20 {
        // an a-bit prime is accepted
        let q = gen_prime(a, &mut r);
        assert!(is_in_primes_a(&digits(&q)[..words], p, &mut r));
        // an a-bit product of two primes is rejected
        let f1 = gen_prime(a / 2, &mut r);
        let f2 = gen_prime(a / 2, &mut r);
        let c = f1.mul(&f2);
        assert!(c.bitsize() as u32 == a || c.bitsize() as u32 == a - 1);
        let cw = (c.bitsize() as usize).div_ceil(64).max(words);
        assert!(
            !is_in_primes_a(&digits(&c)[..cw], p, &mut r),
            "composite accepted"
        );
        assert!(!probable_prime(&digits(&c)[..cw], p.mr_rounds, &mut r));
        // primes of a - 1 and a + 1 bits are rejected
        let q1 = gen_prime(a - 1, &mut r);
        assert!(probable_prime(&digits(&q1)[..words], p.mr_rounds, &mut r));
        assert!(
            !is_in_primes_a(&digits(&q1)[..words], p, &mut r),
            "a - 1 bits accepted"
        );
        let q2 = gen_prime(a + 1, &mut r);
        let w2 = (a as usize + 1).div_ceil(64);
        assert!(probable_prime(&digits(&q2)[..w2], p.mr_rounds, &mut r));
        assert!(
            !is_in_primes_a(&digits(&q2)[..w2], p, &mut r),
            "a + 1 bits accepted"
        );
    }
    // small cases of the Miller-Rabin routine itself
    for (n, want) in [
        (2u64, true),
        (3, true),
        (4, false),
        (561, false),
        (65537, true),
    ] {
        assert_eq!(probable_prime(&[n], 5, &mut r), want, "{n}");
    }
    // a strong pseudoprime to the bases 2, 3, 5, 7: 151 * 751 * 28351
    assert!(!probable_prime(&[3_215_031_751u64], 5, &mut r));
    // the largest a-bit number is composite (2^a - 1 with a divisible by 64)
    let mut all_ones = [0u64; MAX_DEGREE_WORDS];
    for w in all_ones[..words].iter_mut() {
        *w = u64::MAX;
    }
    assert!(!is_in_primes_a(&all_ones[..words], p, &mut r));
}

/// Figure 8 round trip: the signer's sampled (salt, q) is what the
/// verifier recomputes; a changed salt or message is rejected (or gives a
/// different prime); the attempts are about a ln 2 / 2.
fn round_trip(p: &HashToPrimeParams, label: &str) {
    let evk = [7u8; 83];
    let mut total_attempts = 0u64;
    let runs = 12;
    for i in 0..runs {
        let msg = format!("message {i} for {label}");
        let mut det = signing_rng_deterministic(b"secret-key-bytes", msg.as_bytes());
        let mut salt = vec![0u8; p.salt_bytes];
        let (q, _tag, attempts) =
            sample_salt_and_prime(p, &evk, msg.as_bytes(), &mut salt, &mut det).unwrap();
        total_attempts += attempts as u64;
        assert_eq!(bit_length(&q), p.a);
        assert!(from_degree(&q).probab_prime(64, &mut rng("oracle")));
        // the verifier
        let mut vr = rng("verifier");
        assert_eq!(
            hash_to_prime(p, &evk, msg.as_bytes(), &salt, &mut vr).map(|(q, _)| q),
            Some(q),
            "verifier recomputes the prime"
        );
        let mut bad_salt = salt.clone();
        bad_salt[p.salt_bytes - 1] ^= 0x80;
        let other = hash_to_prime(p, &evk, msg.as_bytes(), &bad_salt, &mut vr).map(|(q, _)| q);
        assert!(other.is_none() || other != Some(q));
        let other = hash_to_prime(p, &evk, b"another message", &salt, &mut vr).map(|(q, _)| q);
        assert!(other.is_none() || other != Some(q));
        // deterministic mode: identical salts across runs
        let mut det2 = signing_rng_deterministic(b"secret-key-bytes", msg.as_bytes());
        let mut salt2 = vec![0u8; p.salt_bytes];
        let (q2, _tag2, attempts2) =
            sample_salt_and_prime(p, &evk, msg.as_bytes(), &mut salt2, &mut det2).unwrap();
        assert_eq!((salt2, q2, attempts2), (salt.clone(), q, attempts));
        // another key: another salt
        let mut det3 = signing_rng_deterministic(b"secret-key-bytez", msg.as_bytes());
        let mut salt3 = vec![0u8; p.salt_bytes];
        sample_salt_and_prime(p, &evk, msg.as_bytes(), &mut salt3, &mut det3).unwrap();
        assert_ne!(salt3, salt);
        // randomized mode: fresh entropy, different salts
        let mut e1 = rng(&format!("entropy-1-{i}"));
        let mut e2 = rng(&format!("entropy-2-{i}"));
        let mut r1 = signing_rng_randomized(&mut e1).unwrap();
        let mut r2 = signing_rng_randomized(&mut e2).unwrap();
        let mut s1 = vec![0u8; p.salt_bytes];
        let mut s2 = vec![0u8; p.salt_bytes];
        sample_salt_and_prime(p, &evk, msg.as_bytes(), &mut s1, &mut r1).unwrap();
        sample_salt_and_prime(p, &evk, msg.as_bytes(), &mut s2, &mut r2).unwrap();
        assert_ne!(s1, s2);
        assert_ne!(s1, salt);
    }
    let mean = total_attempts as f64 / runs as f64;
    let expected = p.a as f64 * core::f64::consts::LN_2 / 2.0;
    eprintln!("{label}: {mean:.1} candidates per prime on average (expected about {expected:.1})");
    assert!(mean > expected / 4.0 && mean < expected * 4.0);
}

/// Regression (P17 fuzz finding): a candidate given with leading zero
/// words in its slice must terminate and give the same verdict as the
/// exact-length slice. The base sampler used to mask the slice's top word
/// instead of the number's, leaving the draw unmasked and the rejection
/// loop spinning.
#[test]
fn leading_zero_words_terminate() {
    let mut r = rng("leading zeros");
    let q = gen_prime(192, &mut r);
    let d = digits(&q);
    assert!(is_in_primes_a(&d[..3], &LEVEL1, &mut r));
    assert!(is_in_primes_a(&d[..MAX_DEGREE_WORDS], &LEVEL1, &mut r));
    assert!(probable_prime(&d[..7], 8, &mut r));
    let c = gen_prime(96, &mut r).mul(&gen_prime(96, &mut r));
    let dc = digits(&c);
    assert!(!probable_prime(&dc[..MAX_DEGREE_WORDS], 8, &mut r));
    // the ECLIPSE degree with a longer slice than needed
    let s = {
        let mut s = [0u64; MAX_DEGREE_WORDS];
        s[0] = 0x1234_5678_9abc_def1;
        s
    };
    let dd = eclipse_verify::hsquares::squares_degree(&eclipse_verify::hsquares::LEVEL1, &s[..1]);
    let _ = probable_prime(&dd[..MAX_DEGREE_WORDS], 2, &mut r);
}

/// A randomness failure surfaces as `None` / `false`, never as a prime.
#[test]
fn randomness_failure() {
    struct Dead;
    impl Rng for Dead {
        fn fill(&mut self, _: &mut [u8]) -> bool {
            false
        }
    }
    let q = gen_prime(192, &mut rng("dead"));
    assert!(!is_in_primes_a(&digits(&q)[..3], &LEVEL1, &mut Dead));
    let mut salt = [0u8; 32];
    assert!(sample_salt_and_prime(&LEVEL1, b"evk", b"msg", &mut salt, &mut Dead).is_none());
    assert!(signing_rng_randomized(&mut Dead).is_none());
}

#[test]
fn parameters() {
    for (p, lambda) in [(&LEVEL1, 128u32), (&LEVEL3, 192), (&LEVEL5, 256)] {
        assert_eq!(p.a, lambda + 64, "a = n = lambda + log2 N_sign");
        assert_eq!(p.salt_bytes * 8, 2 * lambda as usize, "k = 2 lambda");
        assert_eq!(
            p.hash_bytes() * 8,
            p.a as usize - 2 + (8 - (p.a as usize - 2) % 8) % 8
        );
    }
    assert_eq!(
        [LEVEL1.mr_rounds, LEVEL3.mr_rounds, LEVEL5.mr_rounds],
        [22, 39, 55],
        "ePrint 2026/906 Table 4"
    );
}

macro_rules! h2p_tests {
    ($modname:ident, $params:ident) => {
        mod $modname {
            use super::*;
            #[test]
            fn candidate_shape() {
                super::candidate_shape(&$params, stringify!($modname));
            }
            #[test]
            fn membership() {
                super::membership(&$params, stringify!($modname));
            }
            #[test]
            fn round_trip() {
                super::round_trip(&$params, stringify!($modname));
            }
        }
    };
}

h2p_tests!(level1, LEVEL1);
h2p_tests!(level3, LEVEL3);
h2p_tests!(level5, LEVEL5);
