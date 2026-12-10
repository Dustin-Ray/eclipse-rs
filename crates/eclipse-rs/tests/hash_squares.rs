//! Properties of the salted `Hsquares` (P13): agreement with the Sage
//! reference on shared inputs, membership in `Squares_e'` against the
//! quaternion layer's BPSW test as an oracle, the rejections specified
//! for it (even `s`, `s >= 2^(e'-1)`, composite `d`), the salt round trip,
//! and the measured density and Miller-Rabin cost at every level.

use eclipse_rs::mp::{Ibz, Rng, ShakeRng};
use eclipse_verify::hash::{bit_length, probable_prime, Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::{
    hash_to_candidate, hash_to_squares, is_in_squares, sample_salt_and_squares, squares_degree,
    HashSquaresParams, LEVEL1, LEVEL3, LEVEL5,
};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use std::time::Instant;

const N: usize = 30;

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"hsq")
}

fn digits(x: &Ibz<N>) -> Degree {
    let mut d = [0u64; N];
    x.to_digits(&mut d);
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out.copy_from_slice(&d[..MAX_DEGREE_WORDS]);
    out
}

fn from_degree(q: &Degree) -> Ibz<N> {
    Ibz::from_digits(q)
}

fn from_hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn degree_from_hex(s: &str) -> Degree {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    let bytes = from_hex(&format!("{}{}", if s.len() % 2 == 1 { "0" } else { "" }, s));
    for (i, b) in bytes.iter().rev().enumerate() {
        out[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    out
}

fn params_for(ep: u32, salt_bytes: usize) -> HashSquaresParams {
    HashSquaresParams {
        tag_bytes: 16,
        ep,
        salt_bytes,
        mr_rounds: 24,
        mr_rounds_derived: 64,
    }
}

/// `2^(2e'-1) - s^2` as the Sage side computes it.
fn oracle_degree(p: &HashSquaresParams, s: &Ibz<N>) -> Ibz<N> {
    Ibz::<N>::one().mul_2exp(2 * p.ep - 1).sub(&s.mul(s))
}

/// The Sage vectors (`sage/toy/hsq_vectors.py`): same hash, same
/// mapping, same salt give the same `s`, the same `d` and the same
/// membership verdict; the signer's loop stops at the same salt.
#[test]
fn sage_vectors() {
    let text = include_str!("vectors/hsq_sage.txt");
    let mut r = rng("sage");
    let (mut singles, mut members, mut loops) = (0, 0, 0);
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let f: Vec<&str> = line.split(' ').collect();
        let ep: u32 = f[1].parse().unwrap();
        let salt_bytes: usize = f[2].parse().unwrap();
        let p = params_for(ep, salt_bytes);
        let evk = from_hex(f[3]);
        let msg = from_hex(f[4]);
        match f[0] {
            "single" => {
                let salt = from_hex(f[5]);
                let (s, tag) = hash_to_candidate(&p, &evk, &msg, &salt);
                assert_eq!(s, degree_from_hex(f[6]), "s at e' = {ep}");
                // the vector holds the whole high half of the digest; the tag
                // is its first `tag_bytes` (lambda / 8 by default, P21 lever 3)
                assert_eq!(
                    &tag[..p.tag_bytes()],
                    &from_hex(f[9])[..p.tag_bytes()],
                    "tag at e' = {ep}"
                );
                let d = squares_degree(&p, &s[..p.s_words()]);
                assert_eq!(d, degree_from_hex(f[7]), "d at e' = {ep}");
                let member = f[8] == "1";
                assert_eq!(
                    is_in_squares(&s[..p.s_words()], &p, &mut r),
                    member,
                    "membership at e' = {ep}"
                );
                let got = hash_to_squares(&p, &evk, &msg, &salt, &mut r);
                assert_eq!(got.is_some(), member);
                if let Some((s2, d2, _)) = got {
                    assert_eq!((s2, d2), (s, d));
                }
                singles += 1;
                members += member as u32;
            }
            "loop" => {
                // salts SHAKE256(seed || i) for i = 0, 1, ...: none of the
                // first attempts - 1 is accepted, the last one is
                let seed = from_hex(f[5]);
                let salt = from_hex(f[6]);
                let s = degree_from_hex(f[7]);
                let attempts: u32 = f[8].parse().unwrap();
                for i in 0..attempts {
                    let mut h = Shake256::default();
                    h.update(&seed);
                    h.update(&i.to_le_bytes());
                    let mut salt_i = vec![0u8; salt_bytes];
                    h.finalize_xof().read(&mut salt_i);
                    let got = hash_to_squares(&p, &evk, &msg, &salt_i, &mut r);
                    if i + 1 == attempts {
                        assert_eq!(salt_i, salt, "accepted salt at e' = {ep}");
                        assert_eq!(got.map(|(s, _, _)| s), Some(s), "accepted s at e' = {ep}");
                    } else {
                        assert!(got.is_none(), "salt {i} rejected at e' = {ep}");
                    }
                }
                loops += 1;
            }
            other => panic!("unknown record {other}"),
        }
    }
    assert!(singles >= 200 && members > 0 && loops >= 15);
    eprintln!("{singles} single vectors ({members} members), {loops} loop vectors agree with Sage");
}

/// Membership against the BPSW oracle, and the listed rejections.
fn membership(p: &HashSquaresParams, label: &str) {
    let mut r = rng(label);
    let sw = p.s_words();
    let two_ep1 = Ibz::<N>::one().mul_2exp(p.ep - 1);
    let mut accepted = 0;
    let mut composite_seen = false;
    for _ in 0..150 {
        let mut s = Ibz::rand_interval(&Ibz::one(), &two_ep1.sub(&Ibz::one()), &mut r).unwrap();
        if s.is_even() {
            s = s.add(&Ibz::one());
        }
        let d = oracle_degree(p, &s);
        assert_eq!(d.bitsize() as u32, p.degree_bits());
        assert_eq!(digits(&d), squares_degree(p, &digits(&s)[..sw]), "d agrees");
        let oracle = d.probab_prime(64, &mut r);
        let got = is_in_squares(&digits(&s)[..sw], p, &mut r);
        assert_eq!(got, oracle, "verdicts agree on s of {} bits", s.bitsize());
        accepted += got as u32;
        if !oracle {
            composite_seen = true;
            // an even s with the same d-parity class is rejected outright
            let even = s.add(&Ibz::one());
            assert!(
                !is_in_squares(&digits(&even)[..sw], p, &mut r),
                "even s accepted"
            );
        }
    }
    assert!(accepted > 0, "some members were drawn");
    assert!(composite_seen);
    // a member, then its rejections by shape
    let mut salt = vec![0u8; p.salt_bytes];
    let (s, d, _, _) = sample_salt_and_squares(p, b"evk", b"msg", &mut salt, &mut r).unwrap();
    assert!(is_in_squares(&s[..sw], p, &mut r));
    assert!(from_degree(&d).probab_prime(64, &mut r));
    assert_eq!(d[0] & 7, 7, "d = 7 mod 8");
    // even s: s + 1 and s - 1
    let mut e1 = s;
    e1[0] += 1;
    assert!(!is_in_squares(&e1[..sw], p, &mut r), "even s accepted");
    let mut e2 = s;
    e2[0] -= 1;
    assert!(!is_in_squares(&e2[..sw], p, &mut r), "even s accepted");
    // s = 0
    assert!(!is_in_squares(&[0u64; MAX_DEGREE_WORDS][..sw], p, &mut r));
    // s >= 2^(e'-1): 2^(e'-1) + 1 and 2^(e'-1) + s (odd, e' bits), given
    // with a spare limb so the length check is not what rejects them
    let big = |x: &Ibz<N>| digits(x);
    let s_big = two_ep1.add(&Ibz::one());
    assert!(
        !is_in_squares(&big(&s_big)[..sw + 1], p, &mut r),
        "2^(e'-1) + 1 accepted"
    );
    let s_big2 = two_ep1.add(&from_degree(&s));
    assert!(
        !is_in_squares(&big(&s_big2)[..sw + 1], p, &mut r),
        "e'-bit s accepted"
    );
    // composite d: walk odd s upwards until the oracle says composite
    let mut c = from_degree(&s).add(&Ibz::from_u32(2));
    while oracle_degree(p, &c).probab_prime(64, &mut r) {
        c = c.add(&Ibz::from_u32(2));
    }
    assert!(
        !is_in_squares(&digits(&c)[..sw], p, &mut r),
        "composite d accepted"
    );
    assert!(!probable_prime(
        &squares_degree(p, &digits(&c)[..sw])[..p.degree_words()],
        p.mr_rounds,
        &mut r
    ));
}

/// Signer and verifier agree; the salt and message are bound; the
/// deterministic and randomized modes behave as in P08; the density of
/// `Squares_e'` among odd `s` and the Miller-Rabin cost are measured.
fn round_trip(p: &HashSquaresParams, label: &str, p11_density: f64) {
    use eclipse_verify::hash::{signing_rng_deterministic, signing_rng_randomized};
    let evk = [7u8; 83];
    let runs = if cfg!(debug_assertions) { 25 } else { 3000 };
    let mut total_attempts = 0u64;
    let t0 = Instant::now();
    let mut member = None;
    for i in 0..runs {
        let msg = format!("message {i} for {label}");
        let mut det = signing_rng_deterministic(b"secret-key-bytes", msg.as_bytes());
        let mut salt = vec![0u8; p.salt_bytes];
        let (s, d, _tag, attempts) =
            sample_salt_and_squares(p, &evk, msg.as_bytes(), &mut salt, &mut det).unwrap();
        total_attempts += attempts as u64;
        assert!(bit_length(&s) < p.ep && s[0] & 1 == 1);
        assert_eq!(bit_length(&d), p.degree_bits());
        assert_eq!(from_degree(&d), oracle_degree(p, &from_degree(&s)));
        if i < 5 {
            assert!(from_degree(&d).probab_prime(64, &mut rng("oracle")));
            let mut vr = rng("verifier");
            assert_eq!(
                hash_to_squares(p, &evk, msg.as_bytes(), &salt, &mut vr).map(|(s, d, _)| (s, d)),
                Some((s, d)),
                "verifier recomputes s and d"
            );
            let mut bad_salt = salt.clone();
            bad_salt[p.salt_bytes - 1] ^= 0x80;
            let other = hash_to_squares(p, &evk, msg.as_bytes(), &bad_salt, &mut vr);
            assert!(other.is_none() || other.unwrap().0 != s);
            let other = hash_to_squares(p, &evk, b"another message", &salt, &mut vr);
            assert!(other.is_none() || other.unwrap().0 != s);
            let other = hash_to_squares(p, &[8u8; 83], msg.as_bytes(), &salt, &mut vr);
            assert!(other.is_none() || other.unwrap().0 != s);
            // deterministic mode repeats, another key or fresh entropy does not
            let mut det2 = signing_rng_deterministic(b"secret-key-bytes", msg.as_bytes());
            let mut salt2 = vec![0u8; p.salt_bytes];
            let (s2, d2, _tag2, attempts2) =
                sample_salt_and_squares(p, &evk, msg.as_bytes(), &mut salt2, &mut det2).unwrap();
            assert_eq!((salt2, s2, d2, attempts2), (salt.clone(), s, d, attempts));
            let mut det3 = signing_rng_deterministic(b"secret-key-bytez", msg.as_bytes());
            let mut salt3 = vec![0u8; p.salt_bytes];
            sample_salt_and_squares(p, &evk, msg.as_bytes(), &mut salt3, &mut det3).unwrap();
            assert_ne!(salt3, salt);
            let mut e1 = rng(&format!("entropy-{i}"));
            let mut r1 = signing_rng_randomized(&mut e1).unwrap();
            let mut s1 = vec![0u8; p.salt_bytes];
            sample_salt_and_squares(p, &evk, msg.as_bytes(), &mut s1, &mut r1).unwrap();
            assert_ne!(s1, salt);
        }
        member = Some(d);
    }
    let elapsed = t0.elapsed().as_secs_f64();
    let mean = total_attempts as f64 / runs as f64;
    let density = 1.0 / mean;
    let e1 = (p.ep - 1) as f64 * core::f64::consts::LN_2;
    let hardy_littlewood = 2f64.sqrt() * e1.ln() / e1;
    // Miller-Rabin on a member (t rounds, all pass) and on a typical composite
    let d = member.unwrap();
    let dw = p.degree_words();
    let mut r = rng("timing");
    let reps = if cfg!(debug_assertions) { 3 } else { 20 };
    let t1 = Instant::now();
    for _ in 0..reps {
        assert!(probable_prime(&d[..dw], p.mr_rounds, &mut r));
    }
    let per_member_ms = t1.elapsed().as_secs_f64() * 1e3 / reps as f64;
    eprintln!(
        "{label}: e' = {}, {runs} samples, {mean:.1} candidates per member (density {density:.4}; \
         P11 measured {p11_density}, Hardy-Littlewood {hardy_littlewood:.4}); \
         {:.2} ms per candidate on average, {per_member_ms:.2} ms for the {} rounds on a member ({:.3} ms per round)",
        p.ep,
        elapsed * 1e3 / total_attempts as f64,
        p.mr_rounds,
        per_member_ms / p.mr_rounds as f64
    );
    // within a factor 1.5 of the P11 measurement (statistical noise at 25
    // debug samples is larger; the release run is the record)
    let slack = if cfg!(debug_assertions) { 2.5 } else { 1.5 };
    assert!(
        density > p11_density / slack && density < p11_density * slack,
        "density {density} vs P11 {p11_density}"
    );
}

/// A randomness failure surfaces as `None` / `false`, never as a member.
#[test]
fn randomness_failure() {
    struct Dead;
    impl Rng for Dead {
        fn fill(&mut self, _: &mut [u8]) -> bool {
            false
        }
    }
    let mut salt = [0u8; 32];
    let (s, _, _, _) =
        sample_salt_and_squares(&LEVEL1, b"evk", b"msg", &mut salt, &mut rng("m")).unwrap();
    assert!(!is_in_squares(&s[..LEVEL1.s_words()], &LEVEL1, &mut Dead));
    assert!(hash_to_squares(&LEVEL1, b"evk", b"msg", &salt, &mut Dead).is_none());
    assert!(sample_salt_and_squares(&LEVEL1, b"evk", b"msg", &mut salt, &mut Dead).is_none());
}

#[test]
fn parameters() {
    for (p, lambda) in [(&LEVEL1, 128u32), (&LEVEL3, 192), (&LEVEL5, 256)] {
        assert_eq!(p.ep, lambda + 65, "e' = a + 1 = lambda + 65 (P12)");
        assert_eq!(p.salt_bytes * 8, 2 * lambda as usize, "k = 2 lambda");
        assert_eq!(p.degree_bits(), 2 * p.ep - 1);
        assert!(2 * p.s_words() <= MAX_DEGREE_WORDS && p.degree_words() <= MAX_DEGREE_WORDS);
    }
    assert_eq!(
        [LEVEL1.mr_rounds, LEVEL3.mr_rounds, LEVEL5.mr_rounds],
        [18, 28, 38],
        "tools/mr-rounds/squares_tables.out at 2^(lambda + 32)"
    );
}

macro_rules! hsq_tests {
    ($modname:ident, $params:ident, $density:expr) => {
        mod $modname {
            use super::*;
            #[test]
            fn membership() {
                super::membership(&$params, stringify!($modname));
            }
            #[test]
            fn round_trip() {
                super::round_trip(&$params, stringify!($modname), $density);
            }
        }
    };
}

hsq_tests!(level1, LEVEL1, 0.0128);
hsq_tests!(level3, LEVEL3, 0.0083);
hsq_tests!(level5, LEVEL5, 0.0075);
