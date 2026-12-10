//! Value-for-value (and bound-for-bound) comparison of the integer layer
//! with the SQIsign round-3 reference, on the vectors written by
//! `tools/c-validate/gen_mp_vectors.c`.

mod mp_common;

use eclipse_rs::mp::Ibz;
use mp_common::*;

fn run<const N: usize>(vectors: &str) {
    let mut count = 0usize;
    for line in vectors.lines() {
        let Some((lhs, rhs)) = line.split_once(" => ") else {
            continue;
        };
        let inp: Vec<&str> = lhs.split_whitespace().collect();
        let out: Vec<&str> = rhs.split_whitespace().collect();
        let op = inp[0];
        let i = |k: usize| parse_ibz::<N>(inp[k]);
        let int = |s: &str| s.parse::<i64>().unwrap();
        // outputs are compared as the reference prints them (limbs and
        // bound), so that values the reference leaves non-normalised are
        // compared limb for limb too
        let check = |got: &Ibz<N>, want: &str| {
            assert!(
                fmt_ibz(got) == want,
                "{op}: line `{line}`\n got {}\nwant {want}",
                fmt_ibz(got)
            );
        };
        let o = |k: usize| out[k];
        count += 1;
        match op {
            "ADD" => check(&i(1).add(&i(2)), o(0)),
            "SUB" => check(&i(1).sub(&i(2)), o(0)),
            "MUL" => check(&i(1).mul(&i(2)), o(0)),
            "NEG" => check(&i(1).neg(), o(0)),
            "ABS" => check(&i(1).abs(), o(0)),
            "CMP" => assert_eq!(i(1).cmp(&i(2)) as i64, int(out[0]), "{line}"),
            "BITSIZE" => {
                let a = i(1);
                assert_eq!(a.bitsize() as i64, int(out[0]), "{line}");
                assert_eq!(a.bitsize_ct() as i64, int(out[1]), "{line}");
                assert_eq!(a.size_in_base(10) as i64, int(out[2]), "{line}");
            }
            "TWOADIC" => assert_eq!(i(1).two_adic() as i64, int(out[0]), "{line}"),
            "DIV" => {
                let (q, r) = i(1).div(&i(2));
                check(&q, o(0));
                check(&r, o(1));
            }
            "MOD" => check(&i(1).modulo(&i(2)), o(0)),
            "DIV2EXP" => check(&i(1).div_2exp(int(inp[2]) as u32), o(0)),
            "MUL2EXP" => check(&i(1).mul_2exp(int(inp[2]) as u32), o(0)),
            "MOD2EXP" => check(&i(1).mod2exp(int(inp[2]) as u32), o(0)),
            "GCD" => check(&i(1).gcd(&i(2)), o(0)),
            "XGCD" => {
                let (g, u, v) = i(1).xgcd(&i(2));
                check(&g, o(0));
                check(&u, o(1));
                check(&v, o(2));
            }
            "INVMOD" => {
                let r = i(1).invmod(&i(2));
                assert_eq!(r.is_some() as i64, int(out[0]), "{line}");
                if let Some(inv) = r {
                    check(&inv, o(1));
                }
            }
            "MULINT" => check(
                &i(1).mul_by_int_and_set_bound(int(inp[2]) as i32, int(inp[3]) as i32),
                o(0),
            ),
            "ADDINT" => check(
                &i(1).add_int_and_set_bound(int(inp[2]) as i32, int(inp[3]) as i32),
                o(0),
            ),
            "SETBOUND" => {
                let mut c = i(1);
                c.set_bound(int(inp[2]) as i32);
                check(&c, o(0));
                let mut d = i(1);
                d.set_bound_ct(int(inp[2]) as i32);
                check(&d, o(1));
            }
            "EXTRACT" => {
                let a = i(1);
                let off = int(inp[2]) as i32;
                assert_eq!(a.extract_u64(off), out[0].parse::<u64>().unwrap(), "{line}");
                assert_eq!(a.extract_i64(off), int(out[1]), "{line}");
            }
            "LTMASK" => {
                assert_eq!(
                    (i(1).ct_lt_mask(&i(2)) == u64::MAX) as i64,
                    int(out[0]),
                    "{line}"
                );
                assert_eq!(
                    (i(1).ct_nonzero_mask() == u64::MAX) as i64,
                    int(out[1]),
                    "{line}"
                );
            }
            "LEGENDRE" => assert_eq!(i(1).legendre(&i(2)) as i64, int(out[0]), "{line}"),
            "CTSHIFT" => check(
                &i(1).ct_shift(int(inp[2]) as i32, int(inp[3]) as i32, int(inp[4]) as i32),
                o(0),
            ),
            "CTSHL" => check(
                &i(1).ct_shl(int(inp[2]) as i32, int(inp[3]) as i32, int(inp[4]) as i32),
                o(0),
            ),
            "HIGHMULP" => check(
                &i(1).ct_highmul_p(&i(2), int(inp[3]) as i32, int(inp[4]) as i32),
                o(0),
            ),
            "HIGHMULS" => check(
                &i(1).ct_highmul_s(
                    &i(2),
                    int(inp[3]) as i32,
                    int(inp[4]) as i32,
                    int(inp[5]) as i32,
                ),
                o(0),
            ),
            "ROUNDSHIFT" => check(
                &i(1).ct_round_shift_limb(int(inp[2]) as i32, int(inp[3]) as i32),
                o(0),
            ),
            "FPRECIP" => {
                let (w, s) = Ibz::ct_fp_recip(&i(1), int(inp[2]) as i32, int(inp[3]) as u32);
                check(&w, o(0));
                assert_eq!(s as i64, int(out[1]), "{line}");
            }
            "SQRTFLOOR" => check(&i(1).sqrt_floor(), o(0)),
            "POWMOD" => check(&i(1).pow_mod(&i(2), &i(3)), o(0)),
            "INVMAT" => {
                let (mut a, mut b, mut c, mut d) = (i(1), i(2), i(3), i(4));
                let ok = Ibz::invmat(&mut a, &mut b, &mut c, &mut d, int(inp[5]) as i32);
                assert_eq!(ok as i64, int(out[0]), "{line}");
                if ok {
                    check(&a, o(1));
                    check(&b, o(2));
                    check(&c, o(3));
                    check(&d, o(4));
                }
            }
            "CRT" => check(&Ibz::crt(&i(1), &i(2), &i(3), &i(4)), o(0)),
            "PRIME" => {
                let mut d = default_domain("unused");
                assert_eq!(
                    i(1).probab_prime(int(inp[2]) as u32, &mut d) as i64,
                    int(out[0]),
                    "{line}"
                );
            }
            "PRIMER" => {
                let mut d = default_domain(inp[3]);
                assert_eq!(
                    i(1).probab_prime(int(inp[2]) as u32, &mut d) as i64,
                    int(out[0]),
                    "{line}"
                );
            }
            "SQRTMODP" => {
                let mut d = default_domain("unused");
                let r = i(1).sqrt_mod_p(&i(2), &mut d);
                assert_eq!(r.is_some() as i64, int(out[0]), "{line}");
                if let Some(r) = r {
                    check(&r, o(1));
                }
            }
            "SQRTMODPR" => {
                let mut d = default_domain(inp[3]);
                let r = i(1).sqrt_mod_p(&i(2), &mut d);
                assert_eq!(r.is_some() as i64, int(out[0]), "{line}");
                if let Some(r) = r {
                    check(&r, o(1));
                }
            }
            "SQRTM1V" => {
                let r = Ibz::sqrt_m1_mod_verified(&i(1));
                assert_eq!(r.is_some() as i64, int(out[0]), "{line}");
                if let Some(r) = r {
                    check(&r, o(1));
                }
            }
            "SQRTM1R" => {
                let mut d = default_domain(inp[2]);
                check(&Ibz::sqrt_m1_mod(&i(1), &mut d).unwrap(), o(0));
            }
            "RANDINT" => {
                let mut d = default_domain(inp[3]);
                check(&Ibz::rand_interval(&i(1), &i(2), &mut d).unwrap(), o(0));
                check(&Ibz::rand_interval_minm_m(1000, &mut d).unwrap(), o(1));
            }
            other => panic!("unknown record {other}"),
        }
    }
    assert!(count > 100, "too few records");
}

/// The harness inputs are reproduced here and must match what it printed.
fn inputs_match<const N: usize>(vectors: &str) {
    let mut rng = DetRng::new("basic");
    let mut lines = vectors.lines().filter(|l| l.starts_with("ADD "));
    for _ in 0..24 {
        let sa = SIZES[rng.u32() as usize % SIZES.len()];
        let sb = SIZES[rng.u32() as usize % SIZES.len()];
        let a: Ibz<N> = rng.ibz(sa, true);
        let b: Ibz<N> = rng.ibz(sb, true);
        let line = lines.next().expect("ADD record");
        let toks: Vec<&str> = line.split_whitespace().collect();
        assert!(
            ibz_eq_exact(&a, &parse_ibz::<N>(toks[1])),
            "input a: {line}"
        );
        assert!(
            ibz_eq_exact(&b, &parse_ibz::<N>(toks[2])),
            "input b: {line}"
        );
        // the harness draws more values per iteration; skip them the same way
        let _ = rng.u32(); // shift
        let _ = rng.u32(); // k
        let _ = rng.u32(); // nb
        let _ = rng.u32(); // off
        let _: Ibz<N> = rng.ibz(200, false); // legendre modulus
    }
}

macro_rules! mp_tests {
    ($modname:ident, $n:literal, $file:literal) => {
        mod $modname {
            use super::*;
            const V: &str = include_str!($file);

            #[test]
            fn crossvalidate() {
                run::<$n>(V);
            }

            #[test]
            fn inputs() {
                inputs_match::<$n>(V);
            }
        }
    };
}

mp_tests!(p324_3, 30, "vectors/mp_p324_3.txt");
mp_tests!(p500_27, 40, "vectors/mp_p500_27.txt");
mp_tests!(p664_17, 55, "vectors/mp_p664_17.txt");
