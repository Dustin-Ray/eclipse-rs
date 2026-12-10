//! The Bitcoin key-management checklist (the example `bitcoin_checklist`,
//! whose rows this test shares) as assertions: rows 0 to 6 pass on one
//! ECLIPSE/MIKE key at the shared level-I prime, row 7 (multisig) is
//! skipped with its reason.
#![cfg(feature = "mike-compat")]

#[path = "../examples/bitcoin_checklist/rows.rs"]
mod rows;

#[test]
fn checklist_rows_0_to_6_pass_and_7_is_skipped() {
    let rows = rows::run_all();
    assert_eq!(rows.len(), 8);
    for (i, row) in rows.iter().enumerate().take(7) {
        assert!(row.is_done(), "row {i}");
    }
    assert!(matches!(rows[7], rows::Row::Skipped(_)));
    println!("{}", rows::table(&rows));
}
