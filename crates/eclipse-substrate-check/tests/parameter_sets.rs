//! The shipped parameter sets are exactly the two of
//! `eclipse_verify::params::ParameterSet`, and each has what shipping
//! requires: both known-answer files, hash-checked MIKE constants on its
//! prime, and a row in the bench record. A set added without one of them
//! fails here (the recipe is `docs/ADDING_A_PRIME.md`).

use eclipse_rs::mike::{
    MikeSet, MIKE_P324_3, MIKE_P324_3_SHA3_256, MIKE_RIGOROUS_L1, MIKE_RIGOROUS_L1_SHA3_256,
};
use eclipse_verify::params::{MikeRigorousL1, ParameterSet, Shared};

#[test]
fn exactly_the_two_shipped_sets() {
    assert_eq!(ParameterSet::ALL.len(), 2);
    assert_eq!(
        ParameterSet::ALL,
        [ParameterSet::Shared, ParameterSet::MikeRigorousL1]
    );
    assert_eq!(ParameterSet::Shared.prime(), (3, 324));
    assert_eq!(ParameterSet::MikeRigorousL1.prime(), (117, 374));
}

#[test]
fn every_set_has_kats_constants_and_a_bench_row() {
    let bench =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/BENCH.md"))
            .expect("docs/BENCH.md");
    for set in ParameterSet::ALL {
        let name = set.prime_name();
        for file in [
            format!("ECLIPSE_{name}.rsp"),
            format!("ECLIPSE_{name}_chain.rsp"),
        ] {
            let path = format!("{}/tests/kat/{file}", env!("CARGO_MANIFEST_DIR"));
            let text = std::fs::read_to_string(&path)
                .unwrap_or_else(|_| panic!("{set:?}: missing {path}"));
            assert!(
                text.contains("count = 19"),
                "{set:?}: {file} has fewer than 20 entries"
            );
        }
        // the MIKE constants on the prime, with the digest the generator recorded
        let (c, f) = set.prime();
        let mike: &MikeSet = eclipse_rs::mike::SETS
            .iter()
            .copied()
            .find(|s| s.c == c && s.f == f)
            .unwrap_or_else(|| panic!("{set:?}: no MIKE constants on its prime"));
        let digest = match set {
            ParameterSet::Shared => {
                assert!(std::ptr::eq(mike, &MIKE_P324_3));
                MIKE_P324_3_SHA3_256
            }
            ParameterSet::MikeRigorousL1 => {
                assert!(std::ptr::eq(mike, &MIKE_RIGOROUS_L1));
                MIKE_RIGOROUS_L1_SHA3_256
            }
        };
        assert_eq!(
            mike.digest(),
            digest,
            "{set:?}: constants changed under their digest"
        );
        assert!(
            MikeSet::for_prime::<Shared>().is_some()
                && MikeSet::for_prime::<MikeRigorousL1>().is_some()
        );
        // a bench row naming the prime on the assembly path
        let row = format!("{name}, ");
        assert!(
            bench.lines().any(|l| l.starts_with("| ECLIPSE")
                && l.contains(&row)
                && l.contains("asm (dispatch)")),
            "{set:?}: no ECLIPSE bench row for {name} in docs/BENCH.md"
        );
    }
}
