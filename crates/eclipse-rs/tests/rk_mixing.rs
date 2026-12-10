//! Endpoint distribution of the `RandPK` walk on the toy prime (R03,
//! ePrint 2026/2312, Section 9): the statistical distance between the
//! distribution of the walk's endpoint over uniform kernel scalars and the
//! stationary distribution of the 2-isogeny graph, for walks of 1, 2 and 4
//! hops (`L/2`, `L`, `2L` with `L` the two hops the scheme uses), against
//! the sampling floor (the same statistic on an ideal sample of the
//! stationary distribution) and the Ramanujan (`l2`) bound
//! `SD <= sqrt(N) (k + 1) 2^(-k/2) / 2` for a walk of `k` steps.
//!
//! `p = 5 2^14 - 1 = 81919 = 3 mod 4`, `1 mod 3`: `N = (p - 1)/12 + 1/2 =
//! 6827` supersingular j-invariants, `j = 1728` with half weight.
//!
//! `RandPK`'s hop over a uniform index is the uniform distribution on the
//! `3 2^(f-3)` cyclic subgroups of order `2^(f-2)` (`eclipse_verify::rk`),
//! which is also the distribution of `<[4] K>` for a uniform point `K` of
//! order `2^f`: every cyclic subgroup of order `2^f` has `2^(f-1)`
//! generators, and `[4]` carries exactly four of those subgroups onto each
//! subgroup of order `2^(f-2)`. The test therefore samples the kernel
//! directly, from a uniform point of order `2^f` whichever 2-torsion point
//! it lies above, and runs the hop as `walk_hop` does (`hop_from_kernel`,
//! the same chain of 4-isogenies): at this toy prime SQIsign's
//! entangled-basis search (`TorsionBasisToHint`), which `walk_hop` runs for
//! the deterministic basis, has no solution on some curves (for `A = 42037
//! + 61611 i` no `b` with `1 + b^2` a non-square puts `-A/(1 + i b)` on the
//! curve), a small-prime artifact. Ignored; `ECLIPSE_RK_MIXING_WALKS` walks
//!   per length (default 400000):
//!
//!     cargo test --release -p eclipse-rs --features toy --test rk_mixing -- --ignored --nocapture
#![cfg(feature = "toy")]

use eclipse_verify::ec::basis::is_on_curve;
use eclipse_verify::ec::point::{ec_dbl_iter, ec_mul};
use eclipse_verify::ec::EcCurve;
use eclipse_verify::ec::EcPoint;
use eclipse_verify::fp::Fp2;
use eclipse_verify::params::Prime;
use eclipse_verify::params::P14_5 as L;
use eclipse_verify::rk::hop_from_kernel;
use eclipse_verify::rng::{Rng, ShakeRng};
use std::collections::HashMap;

const E_EXP: u32 = 14;
const P: f64 = 81919.0;

/// A uniform point of order `2^f` of `c` (its x-coordinate uniform among
/// those of the points of order `2^f`); with `off_origin`, one whose
/// 2-torsion point is not `(0, 0)`.
fn random_point_of_order_2f(
    c: &mut EcCurve<L>,
    rng: &mut ShakeRng,
    off_origin: bool,
) -> EcPoint<L> {
    let f = <L as Prime>::TWO_ADIC_EXPONENT;
    loop {
        let mut b = [0u8; 8];
        rng.fill(&mut b);
        let re = u64::from_le_bytes(b) & ((1 << 17) - 1);
        rng.fill(&mut b);
        let im = u64::from_le_bytes(b) & ((1 << 17) - 1);
        if re as f64 >= P || im as f64 >= P {
            continue;
        }
        let mut x = Fp2::<L>::from_small(re);
        x.im = eclipse_verify::fp::Fp::<L>::from_small(im);
        if !bool::from(is_on_curve(&x, c)) {
            continue;
        }
        let k = ec_mul(
            &EcPoint::from_x(x),
            &[<L as Prime>::COFACTOR],
            <L as Prime>::COFACTOR_BITLENGTH,
            c,
        );
        let t = ec_dbl_iter(&k, (f - 1) as usize, c);
        if bool::from(t.is_zero()) || (off_origin && bool::from(t.x.ct_is_zero())) {
            continue;
        }
        return k;
    }
}

/// One hop from `e` with a uniform kernel `<[4] K>`, `K` a uniform point of
/// order `2^f` (see the module documentation); the auxiliary 4-torsion
/// point the model change needs is `[2^(f-2)]` of a second random point.
fn hop(e: &EcCurve<L>, rng: &mut ShakeRng) -> EcCurve<L> {
    let f = <L as Prime>::TWO_ADIC_EXPONENT;
    let mut c = e.clone();
    c.normalize_curve_and_a24();
    let kernel = random_point_of_order_2f(&mut c, rng, false);
    let off = random_point_of_order_2f(&mut c, rng, true);
    let aux = ec_dbl_iter(&off, (f - 2) as usize, &mut c);
    hop_from_kernel(&c, &kernel, &aux).expect("hop")
}

fn j_key(e: &EcCurve<L>) -> Vec<u8> {
    e.j_inv().encode().to_vec()
}

/// Statistical distance of an empirical distribution (counts over `n`
/// draws) to the stationary distribution: weight `12/(p-1)` per generic
/// vertex, `6/(p-1)` for `j = 1728`, `N = 6827` vertices.
fn distance(counts: &HashMap<Vec<u8>, u64>, n: u64, j1728: &[u8]) -> f64 {
    let w = 12.0 / (P - 1.0);
    let mut sd = 0.0;
    let mut seen_weight = 0.0;
    for (j, &c) in counts {
        let wj = if j == j1728 { w / 2.0 } else { w };
        sd += (c as f64 / n as f64 - wj).abs();
        seen_weight += wj;
    }
    // unseen vertices contribute their whole weight
    sd += 1.0 - seen_weight;
    sd / 2.0
}

#[test]
#[ignore]
fn endpoint_distribution() {
    let walks: u64 = std::env::var("ECLIPSE_RK_MIXING_WALKS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400_000);
    let j1728 = Fp2::<L>::from_small(1728).encode().to_vec();
    // the start curve: the toy public key of the P11 model (any supersingular curve)
    let a = {
        let text = std::fs::read_to_string("../../sage/vectors/vectors_suf_5_14_ep8.json").unwrap();
        let key = "\"E_vk_A\": \"";
        let i = text.find(key).unwrap() + key.len();
        let j = text[i..].find('"').unwrap();
        let s = &text[i..i + j];
        let (mut re, mut im) = (0u64, 0u64);
        for term in s.split('+').map(str::trim) {
            if let Some(c) = term.strip_suffix("*i") {
                im = c.trim().parse().unwrap();
            } else {
                re = term.parse().unwrap();
            }
        }
        let mut x = Fp2::<L>::from_small(re);
        x.im = eclipse_verify::fp::Fp::<L>::from_small(im);
        x
    };
    let start = EcCurve::<L>::from_a(&a).unwrap();
    let n_vertices = ((P - 1.0) / 12.0 + 0.5) as u64;
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1) as u64;
    let mut rows = Vec::new();
    for hops in [1usize, 2, 4] {
        let k = hops as u32 * (E_EXP - 2);
        let t0 = std::time::Instant::now();
        let mut counts: HashMap<Vec<u8>, u64> = HashMap::new();
        let partials: Vec<HashMap<Vec<u8>, u64>> = std::thread::scope(|sc| {
            let handles: Vec<_> = (0..threads)
                .map(|t| {
                    let start = start.clone();
                    sc.spawn(move || {
                        let mut rng = ShakeRng::new(b"rk-mixing", &[hops as u8, t as u8]);
                        let mut local: HashMap<Vec<u8>, u64> = HashMap::new();
                        let my = walks / threads + u64::from(t < walks % threads);
                        for _ in 0..my {
                            let mut e = start.clone();
                            for _ in 0..hops {
                                e = hop(&e, &mut rng);
                            }
                            *local.entry(j_key(&e)).or_insert(0) += 1;
                        }
                        local
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for part in partials {
            for (j, c) in part {
                *counts.entry(j).or_insert(0) += c;
            }
        }
        eprintln!(
            "{hops} hops: {walks} walks in {:.0}s",
            t0.elapsed().as_secs_f64()
        );
        let sd = distance(&counts, walks, &j1728);
        let bound =
            (n_vertices as f64).sqrt() * (k as f64 + 1.0) * 2f64.powf(-(k as f64) / 2.0) / 2.0;
        rows.push((hops, k, counts.len(), sd, bound));
    }
    // the sampling floor: the same statistic on an ideal sample of the
    // stationary distribution (vertex i with weight 1, vertex 0 = 1728 with 1/2)
    let mut counts: HashMap<Vec<u8>, u64> = HashMap::new();
    let total = 2 * n_vertices - 1; // half-units
    let mut floor_rng = ShakeRng::new(b"rk-mixing", b"ideal");
    for _ in 0..walks {
        let mut b = [0u8; 8];
        floor_rng.fill(&mut b);
        let u = u64::from_le_bytes(b) % total;
        // half-units 0 -> vertex 1728; 1..: vertex 1 + (u-1)/2
        let v = if u == 0 { 0 } else { 1 + (u - 1) / 2 };
        let key = if v == 0 {
            j1728.clone()
        } else {
            v.to_le_bytes().to_vec()
        };
        *counts.entry(key).or_insert(0) += 1;
    }
    let floor = distance(&counts, walks, &j1728);
    println!("walks per length: {walks}; N = {n_vertices} vertices; sampling floor (ideal sample) SD = {floor:.4}");
    println!("| hops | steps k | distinct endpoints | measured SD | Ramanujan bound sqrt(N)(k+1)2^(-k/2)/2 |");
    println!("|---|---|---|---|---|");
    for (hops, k, distinct, sd, bound) in &rows {
        println!("| {hops} | {k} | {distinct} | {sd:.4} | {bound:.4} |");
    }
    let (_, _, _, sd_l, _) = rows[1];
    let (_, _, _, sd_2l, _) = rows[2];
    // two hops are within 5 % of the floor; four hops at the floor
    assert!(
        sd_l < floor * 1.05 + 0.005,
        "two hops mix: {sd_l} vs floor {floor}"
    );
    assert!(
        sd_2l < floor * 1.05 + 0.005,
        "four hops mix: {sd_2l} vs floor {floor}"
    );
}
