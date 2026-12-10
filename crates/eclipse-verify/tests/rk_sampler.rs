//! The `RandPK` hop sampler at the toy prime `p = 5 2^14 - 1` (ePrint
//! 2026/2312, the randomisable-keys appendix): the index range `[0, 3
//! 2^(f-3))` maps bijectively onto the cyclic subgroups of order `2^(f-2)`
//! of the start curve, and the rejection draw from the hash stream is
//! uniform on the range.
//!
//!     cargo test --release -p eclipse-verify --features toy --test rk_sampler -- --nocapture
#![cfg(feature = "toy")]

use eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint;
use eclipse_verify::ec::point::{ec_dbl, ec_dbl_iter, xadd};
use eclipse_verify::ec::{EcCurve, EcPoint, MAX_ORDER_WORDS};
use eclipse_verify::fp::Fp2;
use eclipse_verify::params::P14_5 as L;
use eclipse_verify::rk::{
    draw_index, h_path, hop_coefficients, hop_from_kernel, hop_kernel, walk_hop, PATH_DS,
};
use eclipse_verify::rng::ShakeRng;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use std::collections::HashSet;

/// `f` of the toy prime.
const F: usize = 14;

/// The toy public key of the P11 model (any supersingular curve would do).
fn start_curve() -> EcCurve<L> {
    let text = std::fs::read_to_string("../../sage/vectors/vectors_suf_5_14_ep8.json").unwrap();
    let key = "\"E_vk_A\": \"";
    let i = text.find(key).unwrap() + key.len();
    let j = text[i..].find('"').unwrap();
    let (mut re, mut im) = (0u64, 0u64);
    for term in text[i..i + j].split('+').map(str::trim) {
        if let Some(c) = term.strip_suffix("*i") {
            im = c.trim().parse().unwrap();
        } else {
            re = term.parse().unwrap();
        }
    }
    let mut a = Fp2::<L>::from_small(re);
    a.im = eclipse_verify::fp::Fp::<L>::from_small(im);
    EcCurve::<L>::from_a(&a).unwrap()
}

/// A model-independent name of the cyclic subgroup `<G>` of order `2^k`:
/// SHAKE256 of the sorted x-coordinates of its `2^(k-1)` pairs `{[n] G,
/// -[n] G}`, `n = 1 .. 2^(k-1)`, in affine form.
fn subgroup_name(g: &EcPoint<L>, k: usize, curve: &EcCurve<L>) -> [u8; 32] {
    let mut xs: Vec<Vec<u8>> = Vec::with_capacity(1 << (k - 1));
    let affine = |p: &EcPoint<L>| {
        let mut q = p.clone();
        q.normalize();
        q.x.encode().to_vec()
    };
    xs.push(affine(g));
    let mut prev = g.clone();
    let mut cur = ec_dbl(g, curve);
    for _ in 2..=(1usize << (k - 1)) {
        xs.push(affine(&cur));
        let next = xadd(&cur, g, &prev);
        prev = cur;
        cur = next;
    }
    xs.sort();
    let mut h = Shake256::default();
    for x in xs.iter() {
        h.update(x);
    }
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

#[test]
fn index_range_is_a_bijection_onto_the_cyclic_subgroups() {
    let k = F - 2;
    let range = 3usize << (F - 3);
    let mut curve = start_curve();
    let (basis, _) = ec_curve_to_basis_2f_to_hint(&mut curve, F as u32, 0).expect("basis");
    let aux = ec_dbl_iter(&basis.p, F - 2, &mut curve);
    let mut names: HashSet<[u8; 32]> = HashSet::with_capacity(range);
    let mut above_origin = 0usize;
    for u in 0..range {
        let mut idx = [0u64; MAX_ORDER_WORDS];
        idx[0] = u as u64;
        let (a, b) = hop_coefficients::<L>(&idx);
        assert!(
            a[0] == 1 && a[1..].iter().all(|&w| w == 0)
                || b[0] == 1 && b[1..].iter().all(|&w| w == 0)
        );
        let kp = hop_kernel::<L>(&basis, &idx, &curve).expect("kernel");
        // K has order 2^f: [2^(f-1)] K is a point of order 2
        let t2 = ec_dbl_iter(&kp, F - 1, &mut curve);
        assert!(
            bool::from(t2.is_two_torsion(&curve)),
            "index {u}: kernel point not of order 2^f"
        );
        let above = bool::from(t2.x.ct_is_zero());
        assert_eq!(
            above,
            u >= 1 << (F - 2),
            "index {u}: the branch and the 2-torsion point disagree"
        );
        above_origin += above as usize;
        // <[4] K> is a new subgroup of order 2^(f-2)
        let g = ec_dbl_iter(&kp, 2, &mut curve);
        assert!(bool::from(
            ec_dbl_iter(&g, k - 1, &mut curve).is_two_torsion(&curve)
        ));
        assert!(
            names.insert(subgroup_name(&g, k, &curve)),
            "index {u}: a subgroup seen before"
        );
        // the hop runs on it
        hop_from_kernel(&curve, &kp, &aux).expect("hop");
    }
    assert_eq!(names.len(), range);
    assert_eq!(above_origin, 1 << (F - 3));
    println!(
        "{range} indices gave {} distinct cyclic subgroups of order 2^{k} (3 2^{} is their number: the points (a : b) of P^1(Z/2^{k})), {above_origin} of them above (0, 0)",
        names.len(),
        k - 1
    );
}

#[test]
fn walk_hop_is_the_hop_of_its_index() {
    let mut curve = start_curve();
    let (basis, _) = ec_curve_to_basis_2f_to_hint(&mut curve, F as u32, 0).expect("basis");
    let aux = ec_dbl_iter(&basis.p, F - 2, &mut curve);
    for u in [0usize, 1, 4095, 4096, 4097, 6143] {
        let mut idx = [0u64; MAX_ORDER_WORDS];
        idx[0] = u as u64;
        let kp = hop_kernel::<L>(&basis, &idx, &curve).expect("kernel");
        let direct = hop_from_kernel(&curve, &kp, &aux).expect("hop");
        let mut c = curve.clone();
        let hop = walk_hop(&mut c, &idx).expect("walk_hop");
        assert!(
            bool::from(direct.a.ct_equal(&hop.a)),
            "index {u}: walk_hop differs"
        );
    }
}

#[test]
fn rejection_draw_is_uniform_on_the_index_range() {
    let range = 3usize << (F - 3);
    let n_rho = 1usize << 17;
    let mut counts = vec![0u64; range];
    let (mut draws, mut accepted) = (0u64, 0u64);
    for i in 0..n_rho {
        let rho = (i as u32).to_le_bytes();
        let idx = h_path::<L>(b"toy-key", &rho);
        let mut xof = ShakeRng::from_parts(&[PATH_DS, b"toy-key", &rho]);
        for u in idx.iter() {
            assert!(u[0] < range as u64 && u[1..].iter().all(|&w| w == 0));
            counts[u[0] as usize] += 1;
            let (v, d) = draw_index::<L>(&mut xof);
            assert_eq!(v, *u);
            draws += d as u64;
            accepted += 1;
        }
    }
    let n = accepted as f64;
    let e = n / range as f64;
    let chi2: f64 = counts.iter().map(|&c| (c as f64 - e).powi(2) / e).sum();
    let dof = (range - 1) as f64;
    let sd = (2.0 * dof).sqrt();
    let min = *counts.iter().min().unwrap();
    let max = *counts.iter().max().unwrap();
    let rejected = draws - accepted;
    let first: u64 = counts[..1 << (F - 2)].iter().sum();
    println!(
        "{accepted} indices from {draws} draws ({rejected} rejected, rate {:.4}, expected 0.25); counts over {range} bins: min {min}, max {max}, mean {e:.2}; chi-square {chi2:.1} against {dof} degrees of freedom (sd {sd:.1}); first branch {first} ({:.4}, expected 2/3)",
        rejected as f64 / draws as f64,
        first as f64 / n
    );
    assert!(
        (chi2 - dof).abs() < 5.0 * sd,
        "chi-square {chi2} against {dof}"
    );
    assert!((rejected as f64 / draws as f64 - 0.25).abs() < 0.01);
    assert!((first as f64 / n - 2.0 / 3.0).abs() < 0.01);
}
