//! Walk vectors of `RandPK` for the Sage checks (R02): for a few public-key
//! curves, the hop indices `u_i`, the hop kernels `x(K_i)` and the hop
//! codomains. Ignored; written on request:
//!
//!     cargo test --release -p eclipse-rs --features toy --test rk_export -- --ignored toy
//!     cargo test --release -p eclipse-rs --features round2 --test rk_export -- --ignored round2
//!
//! `sage/toy/check_rk_rust_walk.py` recomputes each index from the hash
//! stream and each hop as `E / <[4] K_i>` with Sage's generic isogenies
//! (toy prime), and `sage/toy/check_rk_swrk_walk.py` recomputes the hops
//! with the authors' x-only isogeny code of `isogeny_swrk` (round-2
//! `p248_5`). Fields are hex `Fp2` encodings (little-endian real part, then
//! imaginary part) and hex integers.

#![allow(dead_code)]

use eclipse_verify::ec::basis::ec_curve_to_basis_2f_to_hint;
use eclipse_verify::ec::{EcCurve, EcPoint};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::rk::{h_path, hop_kernel, walk_hop, HOPS};
use std::fmt::Write as _;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn fp2_hex<L: FpBackend>(x: &Fp2<L>) -> String {
    hex(&x.encode()[..])
}

fn x_hex<L: FpBackend>(p: &EcPoint<L>) -> String {
    let mut q = p.clone();
    q.normalize();
    fp2_hex(&q.x)
}

/// The walk from each curve with `rho = label`, one line per hop:
/// `key hop A_in u x(K) A_out`.
fn export<L: FpBackend + PrimePrecomp>(curves: &[Fp2<L>], out: &mut String) {
    let f = L::TWO_ADIC_EXPONENT;
    for (k, a) in curves.iter().enumerate() {
        let mut e = EcCurve::<L>::from_a(a).expect("curve");
        let rho = format!("rk-walk-{k}");
        let rr = h_path::<L>(&a.encode()[..], rho.as_bytes());
        for (hop, r) in rr.iter().enumerate().take(HOPS) {
            let a_in = {
                let mut c = e.clone();
                c.normalize();
                fp2_hex(&c.a)
            };
            let (basis, _) = ec_curve_to_basis_2f_to_hint(&mut e, f, 0).expect("basis");
            let kernel = hop_kernel::<L>(&basis, r, &e).unwrap();
            let next = walk_hop(&mut e, r).expect("hop");
            let mut rr_hex = String::new();
            for w in r[..L::ORDER_WORDS].iter().rev() {
                write!(rr_hex, "{w:016x}").unwrap();
            }
            writeln!(
                out,
                "{k} {hop} {a_in} {rr_hex} {} {}",
                x_hex(&kernel),
                fp2_hex(&next.a)
            )
            .unwrap();
            e = next;
        }
    }
}

fn parse_sage_fp2<L: FpBackend>(s: &str) -> Fp2<L> {
    // "46499*i + 17654", "17654", "46499*i"
    let (mut re, mut im) = (0u64, 0u64);
    for term in s.split('+').map(str::trim) {
        if let Some(c) = term.strip_suffix("*i") {
            im = c.trim().parse().unwrap();
        } else if term == "i" {
            im = 1;
        } else {
            re = term.parse().unwrap();
        }
    }
    let mut x = Fp2::<L>::from_small(re);
    x.im = eclipse_verify::fp::Fp::<L>::from_small(im);
    x
}

#[test]
#[ignore]
#[cfg(feature = "toy")]
fn toy_walk_vectors() {
    use eclipse_verify::params::P14_5 as L;
    let mut curves = Vec::new();
    for name in [
        "vectors_suf_5_14_ep6.json",
        "vectors_suf_5_14_ep8.json",
        "vectors_suf_5_14_ep12.json",
    ] {
        let text = std::fs::read_to_string(format!("../../sage/vectors/{name}")).unwrap();
        let key = "\"E_vk_A\": \"";
        let i = text.find(key).unwrap() + key.len();
        let j = text[i..].find('"').unwrap();
        curves.push(parse_sage_fp2::<L>(&text[i..i + j]));
    }
    let mut out = String::from(
        "# RandPK walk on p = 5 2^14 - 1: key hop A_in u x(K) A_out (hop = E / <[4] K>, K the kernel point of index u)\n",
    );
    export::<L>(&curves, &mut out);
    std::fs::write("tests/vectors/rk_walk_toy.txt", out).unwrap();
}

#[test]
#[ignore]
#[cfg(feature = "round2")]
fn round2_walk_vectors() {
    use eclipse_rs::mp::ShakeRng;
    use eclipse_rs::salt_prism::{keygen, level1_round2, SecretKey};
    use eclipse_verify::params::P248_5 as L;
    const N: usize = eclipse_rs::precomp::p248_5::IBZ_NLIMBS;
    let level = level1_round2();
    let mut rng = ShakeRng::new(b"rk-export", b"key");
    let mut curves = Vec::new();
    for _ in 0..3 {
        let sk: SecretKey<L, N> = keygen(&level, &mut rng).unwrap();
        curves.push(sk.pk.curve.a.clone());
    }
    let mut out = String::from(
        "# RandPK walk on p = 5 2^248 - 1: key hop A_in u x(K) A_out (hop = E / <[4] K>, K the kernel point of index u)\n",
    );
    export::<L>(&curves, &mut out);
    std::fs::write("tests/vectors/rk_walk_p248_5.txt", out).unwrap();
}
