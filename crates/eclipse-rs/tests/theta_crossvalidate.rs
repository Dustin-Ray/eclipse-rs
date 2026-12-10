//! Cross-validation of the theta chains against the SQIsign round-3
//! reference: `tools/c-validate/gen_hd_vectors.c` runs the reference on the
//! kernels written by `write_inputs` and its output is compared here.
//!
//! Regenerate with `tools/c-validate/run.sh`, which runs the ignored
//! `write_inputs` test first.

mod theta_common;

use eclipse_verify::ec::EcCurve;
use eclipse_verify::fp::FpBackend;
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::theta::chain::theta_chain_compute_and_eval;
use eclipse_verify::theta::{
    ChainMode, ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints,
};
use std::fmt::Write as _;
use theta_common::*;

struct Case<L: FpBackend> {
    name: String,
    n: u32,
    e12: ThetaCoupleCurve<L>,
    ker: ThetaKernelCouplePoints<L>,
    pts: Vec<ThetaCouplePoint<L>>,
}

fn curve_hex<L: FpBackend>(e: &EcCurve<L>) -> String {
    format!("{} {}", fp2_hex(&e.a), fp2_hex(&e.c))
}

impl<L: FpBackend> Case<L> {
    fn write(&self, out: &mut String) {
        writeln!(out, "CASE {} {}", self.name, self.n).unwrap();
        writeln!(out, "E1 {}", curve_hex(&self.e12.e1)).unwrap();
        writeln!(out, "E2 {}", curve_hex(&self.e12.e2)).unwrap();
        writeln!(
            out,
            "KER {} {}",
            couple_hex(&self.ker.t1),
            couple_hex(&self.ker.t2)
        )
        .unwrap();
        for p in &self.pts {
            writeln!(out, "PT {}", couple_hex(p)).unwrap();
        }
        writeln!(out, "END").unwrap();
    }
}

/// The cases for one prime: Kani kernels of three lengths with the E0
/// bases pushed, the dual chain of the first, and a kernel of a truncated
/// chain that must be rejected.
fn cases<L: FpBackend + PrimePrecomp>(f: u32, words: usize, p_bits: u32, g: &Gens) -> Vec<Case<L>> {
    let p = prime::<L>();
    let b0 = e0_basis::<L>();
    let e12 = ThetaCoupleCurve {
        e1: e0::<L>(),
        e2: e0::<L>(),
    };
    let n_min = p_bits / 2 + 2;
    let mut out = Vec::new();
    for (idx, n) in [n_min, (n_min + f - 2) / 2, f - 2].into_iter().enumerate() {
        let (u, endo) = find_endomorphism(n, &p, g, f, idx as u32 + 7);
        let kk = kani_kernel::<L>(n, &u, &endo, f, words, g);
        let pts = vec![
            ThetaCouplePoint::on_e1(b0.p.clone()),
            ThetaCouplePoint::on_e1(b0.q.clone()),
            ThetaCouplePoint::on_e1(b0.pmq.clone()),
            ThetaCouplePoint::on_e2(b0.p.clone()),
            ThetaCouplePoint::on_e2(b0.q.clone()),
            ThetaCouplePoint::on_e2(b0.pmq.clone()),
            ThetaCouplePoint::on_e1(kk.basis_n2.p.clone()),
            ThetaCouplePoint::on_e1(kk.basis_n2.q.clone()),
        ];
        out.push(Case {
            name: format!("kani{n}"),
            n,
            e12: e12.clone(),
            ker: kk.ker.clone(),
            pts: pts.clone(),
        });
        if idx == 0 {
            // dual chain
            let mut dom = e12.clone();
            if let Some(res) =
                theta_chain_compute_and_eval(n as u16, &mut dom, &kk.ker, &pts, ChainMode::Both)
            {
                let imgs: Vec<ThetaCouplePoint<L>> = res.images.iter().flatten().cloned().collect();
                out.push(Case {
                    name: format!("dual{n}"),
                    n,
                    e12: res.codomain.clone(),
                    ker: ThetaKernelCouplePoints {
                        t1: imgs[6].clone(),
                        t2: imgs[7].clone(),
                    },
                    pts: vec![
                        ThetaCouplePoint::on_e1(imgs[0].p1.clone()),
                        ThetaCouplePoint::on_e1(imgs[1].p1.clone()),
                        ThetaCouplePoint::on_e1(imgs[2].p1.clone()),
                        ThetaCouplePoint::on_e2(imgs[0].p2.clone()),
                        ThetaCouplePoint::on_e2(imgs[1].p2.clone()),
                        ThetaCouplePoint::on_e2(imgs[2].p2.clone()),
                    ],
                });
            }
            // truncated: [2] ker with length n - 1, codomain not a product
            out.push(Case {
                name: format!("trunc{}", n - 1),
                n: n - 1,
                e12: e12.clone(),
                ker: ThetaKernelCouplePoints {
                    t1: kk.ker.t1.double(&e12),
                    t2: kk.ker.t2.double(&e12),
                },
                pts: vec![],
            });
        }
    }
    out
}

/// Parse the reference output into `(case, mode) -> (ok, E3, E4, images)`.
type Result3 = (bool, Vec<String>);

fn parse_results(s: &str) -> std::collections::HashMap<(String, i32), Result3> {
    let mut map = std::collections::HashMap::new();
    let mut case = String::new();
    let mut cur: Option<(i32, bool, Vec<String>)> = None;
    let flush = |cur: &mut Option<(i32, bool, Vec<String>)>,
                 case: &str,
                 map: &mut std::collections::HashMap<_, _>| {
        if let Some((mode, ok, lines)) = cur.take() {
            map.insert((case.to_string(), mode), (ok, lines));
        }
    };
    for line in s.lines() {
        let mut it = line.split_whitespace();
        match it.next() {
            Some("CASE") => {
                flush(&mut cur, &case, &mut map);
                case = it.next().unwrap().to_string();
            }
            Some("RES") => {
                flush(&mut cur, &case, &mut map);
                let mode: i32 = it.next().unwrap().parse().unwrap();
                let ok = it.next().unwrap() == "1";
                cur = Some((mode, ok, Vec::new()));
            }
            Some("E3") | Some("E4") | Some("IMG") => {
                cur.as_mut().unwrap().2.push(line.to_string());
            }
            _ => {}
        }
    }
    flush(&mut cur, &case, &mut map);
    map
}

fn mode_of(m: i32) -> ChainMode {
    match m {
        0 => ChainMode::Both,
        1 => ChainMode::E1,
        2 => ChainMode::E2,
        _ => ChainMode::Verify,
    }
}

fn check<L: FpBackend + PrimePrecomp>(cases: &[Case<L>], vectors: &str) {
    let res = parse_results(vectors);
    assert!(!res.is_empty(), "no reference results");
    for c in cases {
        for mode in [0, 1, 2, -1] {
            let (ok, lines) = res
                .get(&(c.name.clone(), mode))
                .unwrap_or_else(|| panic!("no reference result for {} mode {mode}", c.name));
            let mut dom = c.e12.clone();
            let got =
                theta_chain_compute_and_eval(c.n as u16, &mut dom, &c.ker, &c.pts, mode_of(mode));
            assert_eq!(got.is_some(), *ok, "{} mode {mode}: success flag", c.name);
            let Some(got) = got else { continue };
            let e3 = parse_curve::<L>(&lines[0]);
            let e4 = parse_curve::<L>(&lines[1]);
            let imgs: Vec<ThetaCouplePoint<L>> =
                lines[2..].iter().map(|l| parse_couple::<L>(l)).collect();
            assert_eq!(imgs.len(), c.pts.len());
            let check_e1 = mode == 0 || mode == 1 || mode == -1;
            let check_e2 = mode == 0 || mode == 2;
            if check_e1 {
                assert!(
                    curves_equal(&got.codomain.e1, &e3),
                    "{} mode {mode}: E3",
                    c.name
                );
            }
            if check_e2 {
                assert!(
                    curves_equal(&got.codomain.e2, &e4),
                    "{} mode {mode}: E4",
                    c.name
                );
            }
            for (j, (a, b)) in got.images.iter().flatten().zip(imgs.iter()).enumerate() {
                if check_e1 {
                    assert!(
                        points_equal(&a.p1, &b.p1),
                        "{} mode {mode}: image {j} on E3",
                        c.name
                    );
                }
                if check_e2 {
                    assert!(
                        points_equal(&a.p2, &b.p2),
                        "{} mode {mode}: image {j} on E4",
                        c.name
                    );
                }
            }
        }
    }
}

fn parse_curve<L: FpBackend>(line: &str) -> EcCurve<L> {
    let v: Vec<&str> = line.split_whitespace().collect();
    EcCurve::<L> {
        a: fp2_from_hex::<L>(v[1]),
        c: fp2_from_hex::<L>(v[2]),
        ..Default::default()
    }
}

fn parse_couple<L: FpBackend>(line: &str) -> ThetaCouplePoint<L> {
    let v: Vec<&str> = line.split_whitespace().collect();
    ThetaCouplePoint::new(
        eclipse_verify::ec::EcPoint::new(fp2_from_hex::<L>(v[1]), fp2_from_hex::<L>(v[2])),
        eclipse_verify::ec::EcPoint::new(fp2_from_hex::<L>(v[3]), fp2_from_hex::<L>(v[4])),
    )
}

macro_rules! hd_tests {
    ($modname:ident, $lp:path, $vp:path, $sp:path, $name:literal $(, $cfg:meta)?) => {
        $(#[cfg($cfg)])?
        mod $modname {
            use super::*;
            use $lp as L;
            use $sp as s;
            use $vp as v;

            fn all_cases() -> Vec<Case<L>> {
                cases::<L>(
                    v::TWO_ADIC_EXPONENT,
                    v::NWORDS_ORDER,
                    s::P_BITS,
                    &Gens {
                        g2: mat_from_bytes(&s::ACTION_GEN2),
                        g3: mat_from_bytes(&s::ACTION_GEN3),
                        g4: mat_from_bytes(&s::ACTION_GEN4),
                    },
                )
            }

            /// Writes the reference harness input. Run by `run.sh`.
            #[test]
            #[ignore]
            fn write_inputs() {
                let mut out = String::new();
                for c in all_cases() {
                    c.write(&mut out);
                }
                let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/hd_inputs_", $name, ".txt");
                std::fs::write(path, out).expect("write inputs");
            }

            #[test]
            fn crossvalidate() {
                let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/hd_", $name, ".txt");
                let Ok(vectors) = std::fs::read_to_string(path) else {
                    eprintln!("skipping: {path} not found");
                    return;
                };
                check::<L>(&all_cases(), &vectors);
            }
        }
    };
}

hd_tests!(
    p324_3,
    eclipse_verify::params::P324_3,
    eclipse_verify::precomp::p324_3,
    eclipse_rs::precomp::p324_3,
    "p324_3"
);
hd_tests!(
    p500_27,
    eclipse_verify::params::P500_27,
    eclipse_verify::precomp::p500_27,
    eclipse_rs::precomp::p500_27,
    "p500_27"
);
hd_tests!(
    p664_17,
    eclipse_verify::params::P664_17,
    eclipse_verify::precomp::p664_17,
    eclipse_rs::precomp::p664_17,
    "p664_17"
);
