//! The group `G` of changes of level-2 theta structure that the verifier
//! enumerates (`theta::group`, the table of `tools/gen-theta-group`):
//!
//! - its 11520 elements are distinct, and the identity and the derived
//!   constant `omega` are among them;
//! - every element normalises the Heisenberg action of `A[2]` on the four
//!   coordinates (conjugation carries each of the sixteen Pauli-type
//!   matrices to one of them), and is unitary up to scale, so the set lies
//!   in the normaliser `N`;
//! - the set is closed under left multiplication by the nine generators
//!   and contains the identity, so it contains the group they generate.
//!
//! With `|N| <= |Sp(4, F_2)| * 16 = 11520` (an element of `N` induces an
//! automorphism of `H(2)` fixing `k^*`, injectively modulo scalars by
//! Schur's lemma, and such an automorphism is a symplectic map of `(Z/2)^4`
//! with one of sixteen characters), the three together say the table is
//! exactly `N`: the group the completeness lemma of ePrint 2026/2312,
//! Section 4, enumerates.
//!
//! The arithmetic here is exact, on Gaussian integers; the verifier's
//! `ThetaChange::apply` is checked against it on a random field point.

use eclipse_verify::eclipse::OMEGA;
use eclipse_verify::fp::Fp2;
use eclipse_verify::params::P324_3;
use eclipse_verify::theta::group::{iter, ThetaChange, ORDER};
use eclipse_verify::theta::ThetaPoint;
use std::collections::HashSet;

type Gi = (i64, i64);
type Mat = [[Gi; 4]; 4];
const UNITS: [Gi; 4] = [(1, 0), (-1, 0), (0, 1), (0, -1)];

fn mul(a: Gi, b: Gi) -> Gi {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn add(a: Gi, b: Gi) -> Gi {
    (a.0 + b.0, a.1 + b.1)
}

fn matmul(a: &Mat, b: &Mat) -> Mat {
    let mut out = [[(0, 0); 4]; 4];
    for (r, row) in out.iter_mut().enumerate() {
        for (c, cell) in row.iter_mut().enumerate() {
            *cell = (0..4).fold((0, 0), |s, k| add(s, mul(a[r][k], b[k][c])));
        }
    }
    out
}

/// The conjugate transpose, the inverse up to scale of a matrix that is
/// unitary up to scale.
fn adjoint(a: &Mat) -> Mat {
    let mut out = [[(0, 0); 4]; 4];
    for (r, row) in out.iter_mut().enumerate() {
        for (c, cell) in row.iter_mut().enumerate() {
            *cell = (a[c][r].0, -a[c][r].1);
        }
    }
    out
}

fn to_mat(g: &ThetaChange) -> Mat {
    let codes = g.codes();
    let mut m = [[(0, 0); 4]; 4];
    for (r, row) in m.iter_mut().enumerate() {
        for (c, cell) in row.iter_mut().enumerate() {
            if codes[r][c] != 0 {
                *cell = UNITS[(codes[r][c] - 1) as usize];
            }
        }
    }
    m
}

/// The entry codes of the matrix scaled so that its first non-zero entry
/// is 1; `None` if some entry is not a unit times that one.
fn normalise(m: &Mat) -> Option<[[u8; 4]; 4]> {
    let e = m.iter().flatten().copied().find(|x| *x != (0, 0))?;
    let mut codes = [[0u8; 4]; 4];
    for (r, row) in codes.iter_mut().enumerate() {
        for (c, cell) in row.iter_mut().enumerate() {
            let x = m[r][c];
            if x != (0, 0) {
                *cell = 1 + UNITS.iter().position(|u| mul(*u, e) == x)? as u8;
            }
        }
    }
    Some(codes)
}

fn key_of(m: &Mat) -> u64 {
    ThetaChange::from_codes(normalise(m).expect("not a unit multiple")).key()
}

fn kron(a: [[Gi; 2]; 2], b: [[Gi; 2]; 2]) -> Mat {
    let mut m = [[(0, 0); 4]; 4];
    for (r, row) in m.iter_mut().enumerate() {
        for (c, cell) in row.iter_mut().enumerate() {
            *cell = mul(a[r >> 1][c >> 1], b[r & 1][c & 1]);
        }
    }
    m
}

const ONE: Gi = (1, 0);
const I: Gi = (0, 1);
const ZERO: Gi = (0, 0);
const ID2: [[Gi; 2]; 2] = [[ONE, ZERO], [ZERO, ONE]];
const H2: [[Gi; 2]; 2] = [[ONE, ONE], [ONE, (-1, 0)]];
const S2: [[Gi; 2]; 2] = [[ONE, ZERO], [ZERO, I]];
const X2: [[Gi; 2]; 2] = [[ZERO, ONE], [ONE, ZERO]];
const Z2: [[Gi; 2]; 2] = [[ONE, ZERO], [ZERO, (-1, 0)]];

fn generators() -> Vec<Mat> {
    let mut cz = kron(ID2, ID2);
    cz[3][3] = (-1, 0);
    vec![
        kron(H2, ID2),
        kron(ID2, H2),
        kron(S2, ID2),
        kron(ID2, S2),
        cz,
        kron(X2, ID2),
        kron(ID2, X2),
        kron(Z2, ID2),
        kron(ID2, Z2),
    ]
}

/// The Heisenberg action `X^a Z^b`, sixteen matrices, as keys.
fn paulis() -> (Vec<Mat>, HashSet<u64>) {
    let mut mats = Vec::new();
    for a in 0..4usize {
        for b in 0..4usize {
            let mut m = [[(0, 0); 4]; 4];
            for (r, row) in m.iter_mut().enumerate() {
                row[r ^ a] = if (b & r).count_ones() % 2 == 1 {
                    (-1, 0)
                } else {
                    (1, 0)
                };
            }
            mats.push(m);
        }
    }
    let keys = mats.iter().map(key_of).collect();
    (mats, keys)
}

#[test]
fn table_is_the_group_of_theta_structure_changes() {
    let elements: Vec<ThetaChange> = iter().collect();
    assert_eq!(elements.len(), ORDER);
    // compared after scaling, since the Heisenberg factor of an element
    // may put a unit other than 1 in the first non-zero entry
    let keys: HashSet<u64> = elements.iter().map(|g| key_of(&to_mat(g))).collect();
    assert_eq!(keys.len(), ORDER, "the elements are projectively distinct");
    assert!(
        keys.contains(&key_of(&to_mat(&ThetaChange::IDENTITY))),
        "the identity"
    );
    assert!(
        keys.contains(&key_of(&to_mat(&OMEGA))),
        "the derived constant"
    );

    let (pauli_mats, pauli_keys) = paulis();
    assert_eq!(pauli_keys.len(), 16);
    assert!(pauli_keys.is_subset(&keys), "the Heisenberg action is in G");
    let scalar_keys: HashSet<u64> = [key_of(&kron(ID2, ID2))].into_iter().collect();
    for g in &elements {
        let m = to_mat(g);
        let adj = adjoint(&m);
        assert!(
            scalar_keys.contains(&key_of(&matmul(&m, &adj))),
            "{:#x}: unitary up to scale",
            g.key()
        );
        for p in &pauli_mats {
            let conj = matmul(&matmul(&m, p), &adj);
            assert!(
                pauli_keys.contains(&key_of(&conj)),
                "{:#x}: normalises the Heisenberg action",
                g.key()
            );
        }
    }

    for (n, gen) in generators().iter().enumerate() {
        assert!(keys.contains(&key_of(gen)), "generator {n} is in G");
        for g in &elements {
            let product = matmul(gen, &to_mat(g));
            assert!(
                keys.contains(&key_of(&product)),
                "generator {n} times {:#x} is in G",
                g.key()
            );
        }
    }
}

#[test]
fn apply_matches_the_exact_matrix() {
    // a point with four distinct non-zero coordinates, and the element's
    // action computed two ways: the verifier's `apply`, and the exact
    // matrix applied coordinate by coordinate through `unit`
    let coord = |k: u64| {
        let mut x = Fp2::<P324_3>::one();
        for _ in 0..k {
            x = x.add(&Fp2::<P324_3>::one());
        }
        x.mul_by_i(subtle::Choice::from(0)).add(&x)
    };
    let p = ThetaPoint {
        x: coord(3),
        y: coord(7),
        z: coord(11),
        t: coord(19),
    };
    let coords = [&p.x, &p.y, &p.z, &p.t];
    for g in iter().step_by(97).chain(std::iter::once(OMEGA)) {
        let got = g.apply(&p);
        let codes = g.codes();
        let want = |r: usize| {
            let mut acc = Fp2::<P324_3>::zero();
            for (c, x) in coords.iter().enumerate() {
                if codes[r][c] != 0 {
                    acc = acc.add(&eclipse_verify::theta::group::unit(x, codes[r][c] - 1));
                }
            }
            acc
        };
        for (r, out) in [&got.x, &got.y, &got.z, &got.t].into_iter().enumerate() {
            assert!(bool::from(out.ct_equal(&want(r))), "{:#x} row {r}", g.key());
        }
    }
}
