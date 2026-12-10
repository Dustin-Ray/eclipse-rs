//! The Bitcoin key-management checklist of
//! conduition.io/cryptography/isogenies-intro, row by row, on one
//! ECLIPSE/MIKE key at the shared level-I prime.
//!
//!     cargo run --example bitcoin_checklist --features mike-compat

mod rows;

fn main() {
    let rows = rows::run_all();
    println!();
    print!("{}", rows::table(&rows));
}
