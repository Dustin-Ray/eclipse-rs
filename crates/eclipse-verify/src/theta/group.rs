//! The group `G` of changes of level-2 theta structure on a principally
//! polarised abelian surface, as it acts on theta coordinates: the
//! normaliser, in `PGL_4`, of the Heisenberg action of `A[2]` on the four
//! coordinates (Mumford, Equations defining abelian varieties I, Section 1;
//! ePrint 2026/2312, Section 4, the completeness lemma). `|G| = 11520 =
//! |Sp(4, F_2)| * 16`; every element has entries in `{0, 1, -1, i, -i}`
//! after scaling. The table `group_table.rs` holds one representative per
//! coset of the Heisenberg action and is generated, with the group's
//! definition and generators, by `tools/gen-theta-group`.
//!
//! The shipped verifier applies the derived constant `omega` and rejects
//! when it does not carry the null point of `A_1` to that of `A_2`
//! (`eclipse::find_omega`, the verifier's stage 6); the enumeration of
//! `G` after the constant is compiled in only under the `omega-search`
//! feature, for the tests.

pub use super::group_table::ORDER;
use super::group_table::REPS;
use super::ThetaPoint;
use crate::fp::{Fp2, FpBackend};
use subtle::Choice;

/// `x` times the fourth root of unity number `k`: `1, -1, i, -i`
/// (`mul_by_i` always multiplies by `±i`, its flag picks the sign).
pub fn unit<L: FpBackend>(x: &Fp2<L>, k: u8) -> Fp2<L> {
    let by_i = x.mul_by_i(Choice::from(1));
    let y = Fp2::select(x, &by_i, Choice::from((k >> 1) & 1));
    Fp2::select(&y, &y.neg(), Choice::from(k & 1))
}

/// An element of `G`: a `4 x 4` matrix with entries in `{0, 1, -1, i,
/// -i}`, acting on theta coordinates by `out_r = sum_c m[r][c] in_c`. An
/// entry is stored as `0` for zero and `1 + k` for the unit `k` of
/// [`unit()`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThetaChange {
    codes: [[u8; 4]; 4],
}

impl ThetaChange {
    /// The identity.
    pub const IDENTITY: Self =
        Self::from_codes([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]);

    /// The element with these entry codes.
    pub const fn from_codes(codes: [[u8; 4]; 4]) -> Self {
        Self { codes }
    }

    /// The element with this key: entry `(r, c)` in bits `3 (4 r + c)` to
    /// `3 (4 r + c) + 2`.
    pub const fn from_key(key: u64) -> Self {
        let mut codes = [[0u8; 4]; 4];
        let mut r = 0;
        while r < 4 {
            let mut c = 0;
            while c < 4 {
                codes[r][c] = ((key >> (3 * (4 * r + c))) & 7) as u8;
                c += 1;
            }
            r += 1;
        }
        Self { codes }
    }

    /// The key of this element (the inverse of [`Self::from_key`]).
    pub fn key(&self) -> u64 {
        let mut k = 0u64;
        for (r, row) in self.codes.iter().enumerate() {
            for (c, code) in row.iter().enumerate() {
                k |= (*code as u64) << (3 * (4 * r + c));
            }
        }
        k
    }

    /// The entry codes.
    pub fn codes(&self) -> [[u8; 4]; 4] {
        self.codes
    }

    /// The element number `index` of `G`, `0 <= index < ORDER`: the coset
    /// representative `index / 16` composed on the left with the
    /// Heisenberg element `X^a Z^b`, `a = (index % 16) / 4`, `b = index %
    /// 4`, whose action is `(P v)_r = (-1)^<b|r> v_(r xor a)`.
    pub fn element(index: usize) -> Self {
        let rep = Self::from_key(REPS[index / 16]);
        let (a, b) = ((index % 16) / 4, index % 4);
        let mut codes = [[0u8; 4]; 4];
        for (r, row) in codes.iter_mut().enumerate() {
            let negate = (b & r).count_ones() % 2 == 1;
            for (c, out) in row.iter_mut().enumerate() {
                let code = rep.codes[r ^ a][c];
                *out = if code != 0 && negate {
                    ((code - 1) ^ 1) + 1
                } else {
                    code
                };
            }
        }
        Self { codes }
    }

    /// Apply the element to a theta point.
    pub fn apply<L: FpBackend>(&self, p: &ThetaPoint<L>) -> ThetaPoint<L> {
        let c = [&p.x, &p.y, &p.z, &p.t];
        let row = |r: usize| {
            let mut acc = Fp2::<L>::zero();
            for (j, x) in c.iter().enumerate() {
                let code = self.codes[r][j];
                if code != 0 {
                    acc.add_assign(&unit(x, code - 1));
                }
            }
            acc
        };
        ThetaPoint {
            x: row(0),
            y: row(1),
            z: row(2),
            t: row(3),
        }
    }
}

/// Every element of `G`, in the order of [`ThetaChange::element`].
pub fn iter() -> impl Iterator<Item = ThetaChange> {
    (0..ORDER).map(ThetaChange::element)
}
