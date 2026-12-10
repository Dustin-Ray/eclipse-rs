//! P18 item 2: the density of the dimension-4 hash target. PRISM-4D needs a
//! challenge prime `q` of exactly `a` bits such that `2^a - q` is a prime
//! `≡ 1 mod 4` (so that Cornacchia writes `2^a - q = x^2 + y^2` and the
//! degree-`q` isogeny embeds in a `(2^a, 2^a, 2^a, 2^a)`-isogeny). Counts
//! candidates per hit and the time per hit at `a = 192 / 256 / 320` with
//! the same hash-to-candidate and primality test as the salted
//! hash-to-prime, against `Hsquares` (about 78 / 120 / 133 candidates per
//! hit, P13). Ignored: `cargo test --release -p eclipse-rs --test hash4d_density
//! -- --ignored --nocapture` (`ECLIPSE_4D_HITS` overrides the 300 hits per
//! level).
//!
//! This is what is left in the tree of the feasibility study of September
//! 2026, which ruled out this design. Its sequel, a variant
//! that hashes to the two squares instead and was built and measured in
//! December 2026, is in `docs/DIM4.md`.

use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_verify::hash::{
    bit_length, hash_to_candidate, probable_prime, HashToPrimeParams, LEVEL1, LEVEL3, LEVEL5,
};
use std::time::Instant;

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

/// `2^a - q` as limbs (q has exactly a bits, so the result is below 2^(a-1)).
fn two_a_minus(q: &[u64], a: u32) -> Vec<u64> {
    let n = q.len() + 1; // 2^a needs one limb more than q when a is a multiple of 64
    let mut r = vec![0u64; n];
    let top = a as usize;
    r[top / 64] = 1u64 << (top % 64);
    let mut borrow = 0u64;
    for i in 0..n {
        let qi = if i < q.len() { q[i] } else { 0 };
        let (t1, b1) = r[i].overflowing_sub(qi);
        let (t2, b2) = t1.overflowing_sub(borrow);
        r[i] = t2;
        borrow = (b1 | b2) as u64;
    }
    assert_eq!(borrow, 0);
    r.truncate(q.len()); // 2^a - q < 2^(a-1) fits the original limbs
    r
}

fn measure(p: &HashToPrimeParams, hits_wanted: u32, mr_rounds: u32) -> String {
    let a = p.a;
    let words = p.words();
    let mut rng = ShakeRng::new(format!("4d-density-{a}").as_bytes(), b"p18");
    let mut salt = vec![0u8; p.salt_bytes];
    let (mut cand, mut q_prime, mut r_mod4, mut hits) = (0u64, 0u64, 0u64, 0u32);
    let mut cycles_per_hit = Vec::new();
    let mut c_start = rdtsc();
    let t0 = Instant::now();
    while hits < hits_wanted {
        rng.fill(&mut salt);
        cand += 1;
        let (q, _) = hash_to_candidate(p, b"evk", b"msg", &salt);
        debug_assert_eq!(bit_length(&q), a);
        // cheap filter first: 2^a - q ≡ 1 mod 4  <=>  q ≡ 3 mod 4 (2^a ≡ 0 mod 4)
        if q[0] & 3 != 3 {
            continue;
        }
        r_mod4 += 1;
        if !probable_prime(&q[..words], mr_rounds, &mut rng) {
            continue;
        }
        q_prime += 1;
        let r = two_a_minus(&q[..words], a);
        if !probable_prime(&r, mr_rounds, &mut rng) {
            continue;
        }
        hits += 1;
        let c = rdtsc();
        cycles_per_hit.push(c - c_start);
        c_start = c;
    }
    let secs = t0.elapsed().as_secs_f64();
    cycles_per_hit.sort_unstable();
    let med = cycles_per_hit[cycles_per_hit.len() / 2] as f64 / 1e6;
    let mean = cycles_per_hit.iter().sum::<u64>() as f64 / hits as f64 / 1e6;
    // the Hardy-Littlewood prediction: pairs (q, 2^a - q) both prime among odd q
    // have density 4 C_2 / ln(2^a)^2 (Goldbach-type constant 2 C_2 = 1.3203 for
    // n = 2^a), halved by the mod-4 filter: 2 C_2 / (a ln 2)^2 per candidate
    let ln_n = a as f64 * core::f64::consts::LN_2;
    let predicted = 2.0 * 0.6601618158 / (ln_n * ln_n);
    format!(
        "| {a} | {hits} | {cand} | {:.0} | {:.0} | {:.0} | {:.1} | {:.1} | {:.2} | {:.4} |",
        cand as f64 / hits as f64,
        1.0 / predicted,
        r_mod4 as f64 / q_prime as f64,
        med,
        mean,
        secs / hits as f64 * 1e3,
        hits as f64 / cand as f64 * 1e4
    )
}

#[test]
#[ignore = "P18 measurement, about a minute per level in release"]
fn dimension_4_hash_density() {
    let hits: u32 = std::env::var("ECLIPSE_4D_HITS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(300);
    // 8 Miller-Rabin rounds with random bases: enough for counting (a false
    // positive would need a strong pseudoprime to 8 random bases)
    let mut out = vec![
        "| a | hits | candidates | candidates per hit | Hardy-Littlewood prediction | q-prime tests per prime | Mcycles per hit (median) | (mean) | ms per hit | hits per 10^4 candidates |".to_string(),
        "|---|---|---|---|---|---|---|---|---|---|".to_string(),
    ];
    for p in [&LEVEL1, &LEVEL3, &LEVEL5] {
        out.push(measure(p, hits, 8));
        eprintln!("{}", out.last().unwrap());
    }
    println!("{}", out.join("\n"));
}
