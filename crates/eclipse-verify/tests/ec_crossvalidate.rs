//! Value-for-value comparison of the curve layer with the SQIsign C
//! reference. Vectors come from `tools/c-validate/gen_ec_vectors.c` (round 3
//! for the round-3 primes, the round-2 subset for the round-2 primes); see
//! that file for the record formats.

mod common;

use common::hex;
use eclipse_verify::ec::basis::*;
use eclipse_verify::ec::isogeny::*;
use eclipse_verify::ec::normalize::*;
use eclipse_verify::ec::pairing::*;
use eclipse_verify::ec::point::*;
use eclipse_verify::ec::{EcBasis, EcCurve, EcIsogEven, EcPoint, MAX_ORDER_WORDS};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::precomp::PrimePrecomp;

fn fp2<L: FpBackend>(s: &str) -> Fp2<L> {
    Fp2::<L>::decode(&hex::decode(s).expect("hex")).expect("canonical Fp2")
}

fn point<L: FpBackend>(s: &str) -> EcPoint<L> {
    if s == "inf" {
        EcPoint::identity()
    } else {
        EcPoint::from_x(fp2::<L>(s))
    }
}

fn scalar(s: &str) -> [u64; MAX_ORDER_WORDS] {
    let bytes = hex::decode(s).expect("hex");
    let mut out = [0u64; MAX_ORDER_WORDS];
    for (i, chunk) in bytes.chunks(8).enumerate() {
        let mut w = [0u8; 8];
        w[..chunk.len()].copy_from_slice(chunk);
        out[i] = u64::from_le_bytes(w);
    }
    out
}

fn xhex<L: FpBackend>(p: &EcPoint<L>) -> String {
    if bool::from(p.is_zero()) {
        return "inf".into();
    }
    let mut q = p.clone();
    q.normalize();
    hex(&q.x.encode())
}

fn curve_from<L: FpBackend>(a: &str) -> EcCurve<L> {
    let mut e = EcCurve::<L>::from_a(&fp2::<L>(a)).expect("valid A");
    e.normalize_curve_and_a24();
    e
}

/// Compare a basis. Round-2 files (`lenient`) accept either root of the
/// difference quadratic for `x(P - Q)`: the round-2 reference scales the
/// biquadratics differently, so its deterministic choice between `x(P - Q)`
/// and `x(P + Q)` can differ from round 3's.
fn assert_basis<L: FpBackend>(
    label: &str,
    b: &EcBasis<L>,
    want: &[&str],
    line: usize,
    lenient: bool,
    curve: &EcCurve<L>,
) {
    assert_eq!(xhex(&b.p), want[0], "line {line}: {label} x(P)");
    assert_eq!(xhex(&b.q), want[1], "line {line}: {label} x(Q)");
    if lenient {
        let (plus, minus) = difference_points(&b.p, &b.q, curve);
        let got_minus = xhex(&minus);
        let got_plus = xhex(&plus);
        assert!(
            want[2] == got_minus || want[2] == got_plus,
            "line {line}: {label} x(P-Q) is neither difference candidate"
        );
    } else {
        assert_eq!(xhex(&b.pmq), want[2], "line {line}: {label} x(P-Q)");
    }
}

fn run<L: FpBackend + PrimePrecomp>(vectors: &str) {
    let f = L::TWO_ADIC_EXPONENT;
    let w = L::ORDER_WORDS;
    let mut e0 = EcCurve::<L>::init();
    e0.normalize_curve_and_a24();
    let mut counts = std::collections::HashMap::new();
    let mut lenient = false;
    // the reference's own basis for the current curve, used downstream in
    // round-2 mode where the difference-point convention differs
    let mut ref_basis: Option<EcBasis<L>> = None;
    let basis_for =
        |e: &mut EcCurve<L>, ref_basis: &Option<EcBasis<L>>, lenient: bool| -> EcBasis<L> {
            let (b, _) = ec_curve_to_basis_2f_to_hint(e, f, 0).expect("basis");
            match ref_basis {
                Some(rb) if lenient => rb.clone(),
                _ => b,
            }
        };
    for (idx, line) in vectors.lines().enumerate() {
        let n = idx + 1;
        if let Some(rest) = line.strip_prefix('#') {
            lenient = rest.contains("GEN=v2");
            continue;
        }
        if line.trim().is_empty() {
            continue;
        }
        let (lhs, rhs) = line.split_once('|').unwrap_or((line, ""));
        let inp: Vec<&str> = lhs.split_whitespace().collect();
        let out: Vec<&str> = rhs.split_whitespace().collect();
        *counts.entry(inp[0]).or_insert(0) += 1;
        match inp[0] {
            "E0BASIS" => {
                let (b, hint) = ec_curve_to_basis_2f_to_hint(&mut e0.clone(), f, 0).expect("basis");
                assert_eq!(hint, 0);
                assert_basis("E0 basis", &b, &inp[1..4], n, lenient, &e0);
            }
            "CHAIN" => {
                let m = scalar(inp[1]);
                let mut e = e0.clone();
                let b0 = ec_curve_to_basis_2f_from_hint(&mut e, f, 0).expect("basis");
                let length = f - (f % 2) - 2;
                let k = ec_ladder3pt(&m[..w], &b0.p, &b0.q, &b0.pmq, &e).expect("ladder");
                let k = ec_dbl_iter(&k, (f - length) as usize, &mut e);
                let e1 = iso_isogeny_2chain(&EcIsogEven {
                    curve: e,
                    kernel: k,
                    length,
                })
                .expect("chain");
                assert_eq!(hex(&e1.a.encode()), out[0], "line {n}: chain codomain A");
            }
            "BASIS" => {
                let mut e = curve_from::<L>(inp[1]);
                let (b, hint) = ec_curve_to_basis_2f_to_hint(&mut e, f, 0).expect("basis");
                assert_eq!(hint.to_string(), out[0], "line {n}: hint");
                assert_basis("basis", &b, &out[1..4], n, lenient, &e);
                ref_basis = Some(EcBasis::new(point(out[1]), point(out[2]), point(out[3])));
            }
            "BASISE" => {
                let mut e = curve_from::<L>(inp[1]);
                let es: u32 = inp[2].parse().unwrap();
                let (b, hint) = ec_curve_to_basis_2f_to_hint(&mut e, f, es).expect("basis");
                assert_eq!(hint.to_string(), out[0], "line {n}: hint (e)");
                assert_basis("basis (e)", &b, &out[1..4], n, lenient, &e);
            }
            "FROMHINT" => {
                let mut e = curve_from::<L>(inp[1]);
                let es: u32 = inp[2].parse().unwrap();
                let hint: u8 = inp[3].parse().unwrap();
                let b = ec_curve_to_basis_2f_from_hint(&mut e, es, hint).expect("basis");
                assert_basis("from hint", &b, &out[0..3], n, lenient, &e);
            }
            "LADDER" => {
                let mut e = curve_from::<L>(inp[1]);
                let a = scalar(inp[2]);
                let c = scalar(inp[3]);
                let m = scalar(inp[4]);
                let b = basis_for(&mut e, &ref_basis, lenient);
                let r1 = ec_mul(&b.p, &a[..w], f as usize, &mut e);
                assert_eq!(xhex(&r1), out[0], "line {n}: [a]P");
                let r2 = ec_ladder3pt(&m[..w], &b.p, &b.q, &b.pmq, &e).expect("ladder3pt");
                assert_eq!(xhex(&r2), out[1], "line {n}: P + [m]Q");
                let r3 = ec_biscalar_mul(&a[..w], &c[..w], f as usize, &b, &e).expect("biscalar");
                assert_eq!(xhex(&r3), out[2], "line {n}: [a]P + [c]Q");
                let r4 =
                    ec_biscalar_mul_verif(&a[..w], &c[..w], f as usize, &b, &mut e).expect("verif");
                assert_eq!(xhex(&r4), out[3], "line {n}: [a]P + [c]Q (vartime)");
            }
            "BARY" => {
                let mut e = curve_from::<L>(inp[1]);
                let (b, _) = ec_curve_to_basis_2f_to_hint(&mut e, f, 0).expect("basis");
                let uvw = ec_points_to_bary_coordinates(&b.p, &b.q, &b.pmq);
                assert_eq!(hex(&uvw.u.encode()), out[0], "line {n}: u");
                assert_eq!(hex(&uvw.v.encode()), out[1], "line {n}: v");
                assert_eq!(hex(&uvw.w.encode()), out[2], "line {n}: w");
            }
            "TATE" | "WEIL" => {
                let mut e = curve_from::<L>(inp[1]);
                let es: u32 = inp[2].parse().unwrap();
                let b = basis_for(&mut e, &ref_basis, lenient);
                let bh = ec_dbl_iter_basis(&b, (f - es) as usize, &mut e);
                let v = if inp[0] == "TATE" {
                    reduced_tate(es, &bh.p, &bh.q, &bh.pmq, &mut e)
                } else {
                    weil(es, &bh.p, &bh.q, &bh.pmq, &mut e)
                };
                assert_eq!(hex(&v.encode()), out[0], "line {n}: {}", inp[0]);
            }
            "DLOG" => {
                let mut e = curve_from::<L>(inp[1]);
                let es: u32 = inp[2].parse().unwrap();
                let b = basis_for(&mut e, &ref_basis, lenient);
                let sc: Vec<[u64; MAX_ORDER_WORDS]> = inp[3..7].iter().map(|s| scalar(s)).collect();
                // rebuild R, S, R - S as the harness did: d = r - s mod 2^e
                let mut d = [[0u64; MAX_ORDER_WORDS]; 2];
                for (k, dk) in d.iter_mut().enumerate() {
                    let mut borrow = 0u64;
                    for (i, di) in dk.iter_mut().enumerate().take(w) {
                        let (x, o1) = sc[k][i].overflowing_sub(sc[k + 2][i]);
                        let (x, o2) = x.overflowing_sub(borrow);
                        *di = x;
                        borrow = (o1 | o2) as u64;
                        let lo = i * 64;
                        if lo >= es as usize {
                            *di = 0;
                        } else if lo + 64 > es as usize {
                            *di &= (1u64 << (es as usize - lo)) - 1;
                        }
                    }
                }
                let mk = |x: &[u64], y: &[u64], e: &mut EcCurve<L>| {
                    let p = ec_biscalar_mul(x, y, es as usize, &b, e).expect("in span");
                    ec_dbl_iter(&p, (f - es) as usize, e)
                };
                let r = mk(&sc[0][..w], &sc[1][..w], &mut e);
                let s = mk(&sc[2][..w], &sc[3][..w], &mut e);
                let rms = mk(&d[0][..w], &d[1][..w], &mut e);
                let rs = EcBasis::new(r, s, rms);
                let res = ec_dlog_2_tate(&b, &rs, &mut e, es).expect("dlog");
                // x-only points determine (a, b) only up to a global sign; the
                // round-2 reference's Jacobian lift can pick the other one
                let neg = |v: &[u64]| -> Vec<u64> {
                    let mut out = vec![0u64; w];
                    let mut borrow = 0u64;
                    for i in 0..w {
                        let (x, o1) = 0u64.overflowing_sub(v[i]);
                        let (x, o2) = x.overflowing_sub(borrow);
                        out[i] = x;
                        borrow = (o1 | o2) as u64;
                        let lo = i * 64;
                        if lo >= es as usize {
                            out[i] = 0;
                        } else if lo + 64 > es as usize {
                            out[i] &= (1u64 << (es as usize - lo)) - 1;
                        }
                    }
                    out
                };
                for pair in [(0, 1), (2, 3)] {
                    let want0 = scalar(out[pair.0]);
                    let want1 = scalar(out[pair.1]);
                    let exact = res[pair.0][..w] == want0[..w] && res[pair.1][..w] == want1[..w];
                    let negated = lenient
                        && neg(&res[pair.0][..w]) == want0[..w]
                        && neg(&res[pair.1][..w]) == want1[..w];
                    assert!(exact || negated, "line {n}: dlog outputs {:?}", pair);
                }
            }
            "THETA" => {
                let mut e = curve_from::<L>(inp[1]);
                let m = scalar(inp[2]);
                let (b, _) = ec_curve_to_basis_2f_to_hint(&mut e, f, 0).expect("basis");
                let k = ec_ladder3pt(&m[..w], &b.p, &b.q, &b.pmq, &e).expect("ladder3pt");
                let k = ec_dbl_iter(&k, (f - 2) as usize, &mut e);
                let (e2, mat) = ec_theta_to_montgomery(&k).expect("theta");
                assert_eq!(hex(&e2.a.encode()), out[0], "line {n}: canonical A");
                assert_eq!(hex(&mat.a.encode()), out[1], "line {n}: M.a");
                assert_eq!(hex(&mat.b.encode()), out[2], "line {n}: M.b");
                assert_eq!(hex(&mat.c.encode()), out[3], "line {n}: M.c");
                assert_eq!(hex(&mat.d.encode()), out[4], "line {n}: M.d");
            }
            other => panic!("unknown record {other}"),
        }
    }
    assert!(
        counts.contains_key("BASIS") && counts.contains_key("DLOG") && counts.contains_key("TATE")
    );
}

#[test]
fn p324_3_matches_nist_v3() {
    run::<eclipse_verify::params::P324_3>(include_str!("vectors/ec_p324_3.txt"));
}

#[test]
fn p500_27_matches_nist_v3() {
    run::<eclipse_verify::params::P500_27>(include_str!("vectors/ec_p500_27.txt"));
}

#[test]
fn p664_17_matches_nist_v3() {
    run::<eclipse_verify::params::P664_17>(include_str!("vectors/ec_p664_17.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p248_5_matches_nist_v2_subset() {
    run::<eclipse_verify::params::P248_5>(include_str!("vectors/ec_p248_5.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p376_65_matches_nist_v2_subset() {
    run::<eclipse_verify::params::P376_65>(include_str!("vectors/ec_p376_65.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p500_27_matches_nist_v2_subset() {
    run::<eclipse_verify::params::P500_27>(include_str!("vectors/ec_p500_27_v2.txt"));
}
