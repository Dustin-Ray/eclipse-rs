//! The hash to two squares of the dimension-4 variant (feature `dim4`):
//! the rule on its outputs, and the number of candidates per accepted
//! output at the three levels with its cost in cycles, next to `Hsquares`.
//!
//! The count is ignored by default:
//!
//!     cargo test --release -p eclipse-rs --features dim4 --test dim4_hash -- --ignored --nocapture
//!
//! `ECLIPSE_DIM4_HITS` overrides the 2000 accepted outputs per level.
#![cfg(feature = "dim4")]

use eclipse_rs::mp::ShakeRng;
use eclipse_verify::dim4::hash::{
    hash_to_candidates, hash_to_two_squares, pair_in_range, sample_salt_and_two_squares,
    two_squares_degree, TwoSquaresParams, LEVEL1, LEVEL3, LEVEL5,
};
use eclipse_verify::hash::bit_length;
use eclipse_verify::hsquares::{self, sample_salt_and_squares};
use num_bigint::BigUint;

fn big(x: &[u64]) -> BigUint {
    let mut bytes = Vec::new();
    for w in x {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    BigUint::from_bytes_le(&bytes)
}

fn rdtsc() -> u64 {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::x86_64::_rdtsc()
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        0
    }
}

/// Every candidate obeys the rule, and `q` is the integer it should be.
#[test]
fn candidates_obey_the_rule() {
    for p in [LEVEL1, LEVEL3, LEVEL5] {
        let mut rng = ShakeRng::new(format!("dim4 rule {}", p.e).as_bytes(), b"tst");
        let mut salt = vec![0u8; p.salt_bytes];
        for _ in 0..2000 {
            use eclipse_rs::mp::Rng;
            assert!(rng.fill(&mut salt));
            let (a1, a2, _, _) = hash_to_candidates(&p, b"evk", b"msg", &salt);
            let sw = p.square_words();
            assert!(pair_in_range(&p, &a1[..sw], &a2[..sw]));
            assert!(a1[sw..].iter().all(|w| *w == 0) && a2[sw..].iter().all(|w| *w == 0));
            assert_eq!(a1[0] & 1, 1);
            assert_eq!(a2[0] & 3, 2);
            assert!(bit_length(&a1) < p.half() && bit_length(&a2) < p.half());
            let q = two_squares_degree(&p, &a1[..sw], &a2[..sw]);
            let want =
                (BigUint::from(1u8) << p.e as usize) - big(&a1) * big(&a1) - big(&a2) * big(&a2);
            assert_eq!(big(&q), want);
            assert_eq!(bit_length(&q), p.e, "q has exactly e bits");
            assert_eq!(q[0] & 7, 3, "q = 3 mod 8");
        }
    }
}

/// The signer's output is what the verifier recomputes, and another
/// message or salt gives another output or none.
#[test]
fn signer_and_verifier_agree() {
    for p in [LEVEL1, LEVEL3, LEVEL5] {
        let mut rng = ShakeRng::new(format!("dim4 agree {}", p.e).as_bytes(), b"tst");
        let mut salt = vec![0u8; p.salt_bytes];
        let evk = vec![7u8; 83];
        let coefficient = &evk[..evk.len() - 1];
        for i in 0..5 {
            let msg = format!("message {i}");
            let (out, attempts) =
                sample_salt_and_two_squares(&p, &evk, msg.as_bytes(), &mut salt, &mut rng).unwrap();
            assert!(attempts >= 1);
            let again = hash_to_two_squares(&p, coefficient, &evk, msg.as_bytes(), &salt);
            assert_eq!(again, Some(out));
            let other = hash_to_two_squares(&p, coefficient, &evk, b"other", &salt);
            assert_ne!(other, Some(out));
        }
    }
}

fn count(p: &TwoSquaresParams, h: &hsquares::HashSquaresParams, hits: u32) {
    let evk = vec![7u8; 83];
    let mut rng = ShakeRng::new(format!("dim4 count {}", p.e).as_bytes(), b"tst");
    let mut salt = vec![0u8; p.salt_bytes];
    let (mut cand, mut cyc) = (0u64, 0u64);
    for i in 0..hits {
        let msg = i.to_le_bytes();
        let t = rdtsc();
        let (_, attempts) =
            sample_salt_and_two_squares(p, &evk, &msg, &mut salt, &mut rng).unwrap();
        cyc += rdtsc() - t;
        cand += attempts as u64;
    }
    let mut salt = vec![0u8; h.salt_bytes];
    let (mut cand_h, mut cyc_h) = (0u64, 0u64);
    let hits_h = (hits / 4).max(1);
    for i in 0..hits_h {
        let msg = i.to_le_bytes();
        let t = rdtsc();
        let (_, _, _, attempts) =
            sample_salt_and_squares(h, &evk, &msg, &mut salt, &mut rng).unwrap();
        cyc_h += rdtsc() - t;
        cand_h += attempts as u64;
    }
    println!(
        "e = {}: {:.1} candidates per output over {} outputs, {:.2} Mcycles per output; \
         Hsquares e' = {}: {:.1} candidates over {} outputs, {:.2} Mcycles",
        p.e,
        cand as f64 / hits as f64,
        hits,
        cyc as f64 / hits as f64 / 1e6,
        h.ep,
        cand_h as f64 / hits_h as f64,
        hits_h,
        cyc_h as f64 / hits_h as f64 / 1e6,
    );
}

#[test]
#[ignore]
fn candidates_per_output() {
    let hits: u32 = std::env::var("ECLIPSE_DIM4_HITS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2000);
    count(&LEVEL1, &hsquares::LEVEL1, hits);
    count(&LEVEL3, &hsquares::LEVEL3, hits);
    count(&LEVEL5, &hsquares::LEVEL5, hits);
}
