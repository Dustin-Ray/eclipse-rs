//! Byte-for-byte cross-validation of every field backend against the
//! SQIsign C reference implementation.
//!
//! The vector files under `tests/vectors/` are produced by
//! `tools/c-validate/run.sh`, which builds a small harness against the
//! reference's `gf` library for each parameter set (the-sqisign at tag
//! `nist-v3` for the round-3 primes, `nist-v2` for the round-2 ones) and
//! prints the results of a fixed sequence of operations on SHAKE256-derived
//! inputs. See that directory's README for regeneration.

mod common;

use common::hex;
use eclipse_verify::fp::{Fp, Fp2, FpBackend};
use hybrid_array::typenum::Unsigned;
use subtle::Choice;

fn unhex(s: &str) -> Vec<u8> {
    hex::decode(s).expect("hex field")
}

fn check<L: FpBackend>(label: &str, got: &[u8], want: &str, line: usize) {
    assert_eq!(
        hex(got),
        want,
        "{}: line {line}: {label} mismatch",
        core::any::type_name::<L>()
    );
}

fn fp<L: FpBackend>(s: &str) -> Fp<L> {
    Fp::<L>::decode(&unhex(s)).expect("canonical input from C")
}

fn fp2<L: FpBackend>(s: &str) -> Fp2<L> {
    Fp2::<L>::decode(&unhex(s)).expect("canonical input from C")
}

/// Which reference generation produced a vector file. They differ in the
/// sign convention of the `Fp2` square root.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Gen {
    V2,
    V3,
}

fn run<L: FpBackend>(vectors: &str) {
    let mut gen = None;
    let mut fp_lines = 0;
    let mut fp2_lines = 0;
    let mut red_lines = 0;
    for (idx, line) in vectors.lines().enumerate() {
        let line_no = idx + 1;
        if line.starts_with('#') || line.trim().is_empty() {
            if let Some(rest) = line.strip_prefix("# ") {
                let nb: usize = rest
                    .split("FP_ENCODED_BYTES=")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .and_then(|s| s.parse().ok())
                    .expect("header carries FP_ENCODED_BYTES");
                assert_eq!(
                    nb,
                    L::FpEncodedBytes::USIZE,
                    "vector file is for another prime"
                );
                gen = Some(match rest.split("GEN=").nth(1).map(str::trim) {
                    Some("v2") => Gen::V2,
                    Some("v3") => Gen::V3,
                    other => panic!("unknown generation tag {other:?}"),
                });
            }
            continue;
        }
        let (lhs, rhs) = line.split_once('|').expect("record separator");
        let inputs: Vec<&str> = lhs.split_whitespace().collect();
        let outputs: Vec<&str> = rhs.split_whitespace().collect();
        match inputs[0] {
            "fp" => {
                fp_lines += 1;
                let a = fp::<L>(inputs[1]);
                let b = fp::<L>(inputs[2]);
                let k = u32::from_str_radix(inputs[3], 16).expect("k");
                let c = |x: &Fp<L>| x.encode().to_vec();
                check::<L>("a+b", &c(&a.add(&b)), outputs[0], line_no);
                check::<L>("a-b", &c(&a.sub(&b)), outputs[1], line_no);
                check::<L>("-a", &c(&a.neg()), outputs[2], line_no);
                check::<L>("a*b", &c(&a.mul(&b)), outputs[3], line_no);
                check::<L>("a^2", &c(&a.sqr()), outputs[4], line_no);
                check::<L>("1/a", &c(&a.inv()), outputs[5], line_no);
                check::<L>("sqrt(a^2)", &c(&a.sqr().sqrt()), outputs[6], line_no);
                let is_sq = if bool::from(a.is_square()) { "1" } else { "0" };
                assert_eq!(is_sq, outputs[7], "line {line_no}: is_square");
                check::<L>("a^((p-3)/4)", &c(&a.exp3div4()), outputs[8], line_no);
                check::<L>("a/2", &c(&a.half()), outputs[9], line_no);
                check::<L>("a/3", &c(&a.div3()), outputs[10], line_no);
                check::<L>("a*k", &c(&a.mul_small(k)), outputs[11], line_no);
            }
            "fp2" => {
                fp2_lines += 1;
                let a = fp2::<L>(inputs[1]);
                let b = fp2::<L>(inputs[2]);
                let c = |x: &Fp2<L>| x.encode().to_vec();
                check::<L>("a*b", &c(&a.mul(&b)), outputs[0], line_no);
                check::<L>("a^2", &c(&a.sqr()), outputs[1], line_no);
                check::<L>("1/a", &c(&a.inv()), outputs[2], line_no);
                let root = match gen.expect("header before records") {
                    Gen::V3 => a.sqr().sqrt(),
                    Gen::V2 => a.sqr().sqrt_canonical_even(),
                };
                check::<L>("sqrt(a^2)", &c(&root), outputs[3], line_no);
                let is_sq = if bool::from(a.is_square()) { "1" } else { "0" };
                assert_eq!(is_sq, outputs[4], "line {line_no}: fp2 is_square");
                if gen == Some(Gen::V3) {
                    let lt = if bool::from(a.less_than(&b)) {
                        "1"
                    } else {
                        "0"
                    };
                    assert_eq!(lt, outputs[5], "line {line_no}: fp2 less_than");
                    check::<L>("i*a", &c(&a.mul_by_i(Choice::from(1))), outputs[6], line_no);
                    check::<L>(
                        "-i*a",
                        &c(&a.mul_by_i(Choice::from(0))),
                        outputs[7],
                        line_no,
                    );
                }
            }
            "red" => {
                red_lines += 1;
                let input = if inputs.len() > 1 {
                    unhex(inputs[1])
                } else {
                    Vec::new()
                };
                let got = Fp::<L>::decode_reduce(&input).encode().to_vec();
                check::<L>("decode_reduce", &got, outputs[0], line_no);
            }
            other => panic!("unknown record {other}"),
        }
    }
    assert_eq!(fp_lines, 32);
    assert_eq!(fp2_lines, 32);
    assert_eq!(red_lines, 9);
}

#[test]
fn p324_3_matches_nist_v3() {
    run::<eclipse_verify::params::P324_3>(include_str!("vectors/fp_p324_3.txt"));
}

#[test]
fn p500_27_matches_nist_v3() {
    run::<eclipse_verify::params::P500_27>(include_str!("vectors/fp_p500_27.txt"));
}

#[test]
fn p664_17_matches_nist_v3() {
    run::<eclipse_verify::params::P664_17>(include_str!("vectors/fp_p664_17.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p248_5_matches_nist_v2() {
    run::<eclipse_verify::params::P248_5>(include_str!("vectors/fp_p248_5.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p500_27_matches_nist_v2() {
    run::<eclipse_verify::params::P500_27>(include_str!("vectors/fp_p500_27_v2.txt"));
}

#[cfg(feature = "round2")]
#[test]
fn p376_65_matches_nist_v2() {
    run::<eclipse_verify::params::P376_65>(include_str!("vectors/fp_p376_65.txt"));
}
