//! Value-for-value comparison of the generated precomputed constants with
//! the SQIsign reference implementation.
//!
//! `tests/vectors/precomp_*.txt` are produced by
//! `tools/c-validate/extract_precomp.py` from the reference's
//! `src/precomp/ref/<variant>/` files (the-sqisign at `nist-v3` for the
//! round-3 primes, `nist-v2` for the round-2 ones), with Montgomery-form
//! field elements converted back to canonical integers. Layouts differ, so
//! the comparison is on values, not bytes.

use num_bigint::BigUint;
use std::collections::HashMap;

fn parse(vectors: &str) -> (bool, HashMap<&str, Vec<&str>>) {
    let mut map = HashMap::new();
    let mut v3 = false;
    for line in vectors.lines() {
        if let Some(rest) = line.strip_prefix("# ") {
            v3 = rest.contains("GEN=v3");
            continue;
        }
        let mut it = line.split_whitespace();
        let key = it.next().expect("key");
        map.insert(key, it.collect());
    }
    (v3, map)
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn int_le(bytes: &[u8]) -> BigUint {
    BigUint::from_bytes_le(bytes)
}

fn int_hex(s: &str) -> BigUint {
    BigUint::parse_bytes(s.as_bytes(), 16).expect("hex integer")
}

macro_rules! check_prime {
    ($testname:ident, $vp:path, $sp:path, $file:literal $(, $cfg:meta)?) => {
        $(#[cfg($cfg)])?
        #[test]
        fn $testname() {
            use $vp as v;
            use $sp as s;
            let (v3, m) = parse(include_str!($file));

            // E0 basis x-coordinates
            assert_eq!(hex_of(&v::E0_BASIS_PX), m["E0_BASIS_PX"][0], "x(P0)");
            assert_eq!(hex_of(&v::E0_BASIS_QX), m["E0_BASIS_QX"][0], "x(Q0)");
            assert_eq!(hex_of(&v::E0_BASIS_PMQX), m["E0_BASIS_PMQX"][0], "x(P0 - Q0)");

            // Action matrices: reference order is [0][0], [0][1], [1][0], [1][1]
            let mats: [(&str, &[[[u8; s::ENTRY_BYTES]; 2]; 2]); 6] = [
                ("ACTION_I", &s::ACTION_I),
                ("ACTION_J", &s::ACTION_J),
                ("ACTION_K", &s::ACTION_K),
                ("ACTION_GEN2", &s::ACTION_GEN2),
                ("ACTION_GEN3", &s::ACTION_GEN3),
                ("ACTION_GEN4", &s::ACTION_GEN4),
            ];
            for (name, mat) in mats {
                let want = &m[name];
                let got = [&mat[0][0], &mat[0][1], &mat[1][0], &mat[1][1]];
                for (idx, entry) in got.iter().enumerate() {
                    assert_eq!(int_le(*entry), int_hex(want[idx]), "{name}[{idx}]");
                }
            }

            // Prime-only quaternion sizes
            if let Some(v) = m.get("QUAT_P_BITS") {
                assert_eq!(s::P_BITS.to_string(), v[0]);
            }
            if let Some(v) = m.get("QUAT_SQRT_P_BITS") {
                assert_eq!(s::SQRT_P_BITS.to_string(), v[0]);
                assert_eq!(int_le(&s::SQRT_P_LE), int_hex(m["QUAT_SQRT_P_HEX"][0]));
            }
            if let Some(v) = m.get("QUAT_qlapoty_used_power_of_two") {
                assert_eq!(s::QLAPOTY_USED_POWER_OF_TWO.to_string(), v[0]);
                assert_eq!(s::EQUIV_NORM_BITS.to_string(), m["QUAT_equiv_norm_bits"][0]);
                assert_eq!(s::PROD_NORM_BITS.to_string(), m["QUAT_prod_norm_bits"][0]);
            }
            assert_eq!(v::TWO_ADIC_EXPONENT.to_string(), m["TORSION_EVEN_POWER"][0]);
            assert_eq!(v::COFACTOR_BITLENGTH.to_string(), m["P_COFACTOR_FOR_2F_BITLENGTH"][0]);
            assert_eq!(v::NWORDS_ORDER.to_string(), m["NWORDS_ORDER"][0]);
            assert_eq!(v::LOG2P.to_string(), m["LOG2P"][0]);
            assert_eq!(v::TORSION_2POWER_BYTES.to_string(), m["TORSION_2POWER_BYTES"][0]);
            let _ = v3;
        }
    };
}

macro_rules! check_level {
    ($testname:ident, $lv:path, $file:literal) => {
        #[test]
        fn $testname() {
            use $lv as l;
            let (v3, m) = parse(include_str!($file));
            assert!(v3, "level constants are compared for round-3 files only");
            assert_eq!(l::LAMBDA.to_string(), m["SECURITY_BITS"][0]);
            assert_eq!(l::LAMBDA.to_string(), m["CHALLENGE_BITS"][0]);
            assert_eq!(l::LAMBDA.to_string(), m["CHALLENGE_POWER"][0]);
            assert_eq!(l::RESPONSE_BITS.to_string(), m["RESPONSE_BITS"][0]);
            assert_eq!(l::RESPONSE_BYTES.to_string(), m["RESPONSE_BYTES"][0]);
            assert_eq!(l::CHALLENGE_BYTES.to_string(), m["CHALLENGE_BYTES"][0]);
            assert_eq!(l::HASH_ITERATIONS.to_string(), m["HASH_ITERATIONS"][0]);
            assert_eq!(
                l::TORSION_EVEN_POWER.to_string(),
                m["TORSION_EVEN_POWER"][0]
            );
            assert_eq!(l::PUBLICKEY_BYTES.to_string(), m["PUBLICKEY_BYTES"][0]);
            assert_eq!(l::SECRETKEY_BYTES.to_string(), m["SECRETKEY_BYTES"][0]);
            assert_eq!(l::SIGNATURE_BYTES.to_string(), m["SIGNATURE_BYTES"][0]);
            assert_eq!(
                l::PRIMALITY_NUM_ITER.to_string(),
                m["QUAT_primality_num_iter"][0]
            );
            assert_eq!(
                l::EQUIV_BOUND_COEFF.to_string(),
                m["QUAT_equiv_bound_coeff"][0]
            );
            assert_eq!(
                l::DEGREE_NORM_BITS.to_string(),
                m["QUAT_degree_norm_bits"][0]
            );
            assert_eq!(int_le(&l::DEG_MIX_LE), int_hex(m["SEC_DEGREE"][0]), "D_mix");
            assert_eq!(
                int_le(&l::DEG_MIX_LE),
                int_hex(m["COM_DEGREE"][0]),
                "D_mix = COM_DEGREE"
            );
            assert_eq!(
                int_le(&l::RI_COFACTOR_LE),
                int_hex(m["QUAT_PRIME_COFACTOR"][0]),
                "RICofactor"
            );
            // 2^lambda constants are trivially derived; check the reference agrees
            let two_lambda = BigUint::from(1u32) << l::LAMBDA;
            assert_eq!(two_lambda, int_hex(m["TWO_TO_SECURITY_BITS"][0]));
            assert_eq!(
                &two_lambda << 2u32,
                int_hex(m["TWO_TO_CHALLENGE_PLUS_TWO_BITS"][0])
            );
            assert_eq!(
                BigUint::from(1u32) << l::TORSION_EVEN_POWER,
                int_hex(m["TORSION_PLUS_2POWER"][0])
            );
        }
    };
}

check_prime!(
    p324_3_matches_nist_v3,
    eclipse_verify::precomp::p324_3,
    eclipse_rs::precomp::p324_3,
    "vectors/precomp_p324_3.txt"
);
check_prime!(
    p500_27_matches_nist_v3,
    eclipse_verify::precomp::p500_27,
    eclipse_rs::precomp::p500_27,
    "vectors/precomp_p500_27.txt"
);
check_prime!(
    p664_17_matches_nist_v3,
    eclipse_verify::precomp::p664_17,
    eclipse_rs::precomp::p664_17,
    "vectors/precomp_p664_17.txt"
);
check_prime!(
    p248_5_matches_nist_v2,
    eclipse_verify::precomp::p248_5,
    eclipse_rs::precomp::p248_5,
    "vectors/precomp_p248_5.txt",
    feature = "round2"
);
check_prime!(
    p376_65_matches_nist_v2,
    eclipse_verify::precomp::p376_65,
    eclipse_rs::precomp::p376_65,
    "vectors/precomp_p376_65.txt",
    feature = "round2"
);

check_level!(
    level1_matches_nist_v3,
    eclipse_verify::params::sqisign_v3::p324_3,
    "vectors/precomp_p324_3.txt"
);
check_level!(
    level3_matches_nist_v3,
    eclipse_verify::params::sqisign_v3::p500_27,
    "vectors/precomp_p500_27.txt"
);
check_level!(
    level5_matches_nist_v3,
    eclipse_verify::params::sqisign_v3::p664_17,
    "vectors/precomp_p664_17.txt"
);
