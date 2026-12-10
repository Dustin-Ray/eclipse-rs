//! Public-key re-randomisation (`RandPK`, ePrint 2026/2312, Section 8 and
//! the randomisable-keys appendix): a deterministic, secret-free walk from
//! `E_vk` of two `2^(f-2)`-isogenies whose kernels are read off
//! `H_path(A(E_vk), rho)`, ending in a public key of the same form as a
//! fresh one. A verifier can derive a child public key with this module
//! alone; the matching secret-key transfer is `eclipse_rs::rk::rand_sk`.
//!
//! `H_path`: `SHAKE256("ECLIPSE-rk-path-v1" || A(E_vk) || rho)` squeezed
//! into one index per hop, an integer `u` uniform in `[0, 3 2^(f-3))`,
//! drawn by rejection ([`draw_index`]): `f - 1` bits per draw
//! (`ceil((f-1)/8)` bytes, the bits above `f - 1` masked), accepted unless
//! `u >= 3 2^(f-3)`, i.e. unless bits `f-2` and `f-3` are both set. A draw
//! is accepted with probability `3/4`, so a hop costs `4/3` draws on average
//! and the index is unbiased. Hop `i` starts from the deterministic basis
//! `(P_i, Q_i)` of `E_{i-1}[2^f]` ([`ec_curve_to_basis_2f_to_hint`], the
//! basis convention `[2^(f-1)] Q_i = (0, 0)`) and takes the kernel point
//! `K_i = P_i + [u] Q_i` when `u < 2^(f-2)`, and `K_i = [s] P_i + Q_i` with
//! `s = 2 (u - 2^(f-2))` otherwise ([`hop_coefficients`]). `K_i` has order
//! `2^f`, and `<[4] K_i>` runs once through every cyclic subgroup of order
//! `2^(f-2)` as `u` runs through its range: the first `2^(f-2)` values give
//! the subgroups whose 2-torsion point is not `(0, 0)`, the other `2^(f-3)`
//! those above `(0, 0)`, `3 2^(f-3)` in all (the appendix). The hop is the
//! `2^(f-2)`-isogeny with kernel `<[4] K_i>`, computed by the chain of
//! 4-isogenies of [`iso_isogeny_2chain_from`] (as SQIsign's challenge is:
//! a `2^(f-2)`-isogeny from a kernel point of order `2^f`), which reads the
//! codomain's canonical Montgomery model off the last 4-torsion point. That
//! chain takes a kernel point whose 2-torsion point is not `(0, 0)`; when
//! `K_i` lies above `(0, 0)` the hop first changes to the Montgomery model
//! of the same curve in which `[2^(f-1)] P_i` sits at `(0, 0)`
//! ([`hop_from_kernel`], [`model_with_origin_at`]), a change of
//! coordinates only. The hop degree is
//! `2^(f-2)` (322 / 498 / 662 bits) and the walk `2^(2f-4)` (644 / 996 /
//! 1324 bits). Each hop recomputes the deterministic basis on its own start
//! curve, the `H_path` structure of the SQIsign-RK Sage code
//! (`isogeny_swrk`); the second hop may undo steps of the first, which the
//! bound of the appendix allows for.
//!
//! The endpoint's hint is `TorsionBasisToHint` at `2^t`, the variant's
//! torsion (`e' + 2` for ECLIPSE, `a + 2` for salt-PRISM), so
//! `RandPK` takes `t`; the walk itself does not depend on it.

use crate::ec::basis::ec_curve_to_basis_2f_to_hint;
use crate::ec::isogeny::iso_isogeny_2chain_from;
use crate::ec::normalize::ec_apply_isomorphism;
use crate::ec::point::{ec_dbl, ec_dbl_iter, ec_ladder3pt};
use crate::ec::{EcBasis, EcChangeCoordMatrix, EcCurve, EcPoint, MAX_ORDER_WORDS};
use crate::fp::{Fp2, FpBackend};
use crate::precomp::PrimePrecomp;
use crate::rng::{Rng, ShakeRng};
use crate::salt_prism::{PublicKey, MAX_PUBLICKEY_BYTES};

/// Domain separator of `H_path`.
pub const PATH_DS: &[u8] = b"ECLIPSE-rk-path-v1";

/// Hops of the walk (`2^(f-2)` each; ePrint 2026/2312, Section 8 on why two).
pub const HOPS: usize = 2;

/// The walk's hop indices: `HOPS` little-endian integers in `[0, 3 2^(f-3))`.
pub type PathScalars = [[u64; MAX_ORDER_WORDS]; HOPS];

/// Bit `i` of a little-endian word array.
#[inline]
fn bit(w: &[u64; MAX_ORDER_WORDS], i: usize) -> bool {
    (w[i / 64] >> (i % 64)) & 1 == 1
}

/// One hop index from the stream `xof` by rejection (the module
/// documentation): `f - 1` bits per draw, accepted when below `3 2^(f-3)`.
/// Returns the index and the number of draws it took.
pub fn draw_index<L: FpBackend>(xof: &mut impl Rng) -> ([u64; MAX_ORDER_WORDS], u32) {
    let f = L::TWO_ADIC_EXPONENT as usize;
    let bits = f - 1;
    let nbytes = bits.div_ceil(8);
    let mut draws = 0u32;
    loop {
        let mut buf = [0u8; 8 * MAX_ORDER_WORDS];
        xof.fill(&mut buf[..nbytes]);
        draws += 1;
        let mut u = [0u64; MAX_ORDER_WORDS];
        for (i, w) in u.iter_mut().enumerate() {
            *w = u64::from_le_bytes(buf[8 * i..8 * i + 8].try_into().unwrap());
        }
        if bits % 64 != 0 {
            u[bits / 64] &= (1u64 << (bits % 64)) - 1;
        }
        // u < 3 2^(f-3): not both of the two top bits of the f-1 drawn
        if !(bit(&u, f - 2) && bit(&u, f - 3)) {
            return (u, draws);
        }
    }
}

/// `H_path(A(E_vk), rho)`: the hop indices of the walk. `a_bytes` is the
/// encoded Montgomery coefficient of `E_vk` (the public key bytes without
/// the hint), `rho` the randomiser.
pub fn h_path<L: FpBackend>(a_bytes: &[u8], rho: &[u8]) -> PathScalars {
    let mut xof = ShakeRng::from_parts(&[PATH_DS, a_bytes, rho]);
    let mut out = [[0u64; MAX_ORDER_WORDS]; HOPS];
    for u in out.iter_mut() {
        *u = draw_index::<L>(&mut xof).0;
    }
    out
}

/// The kernel point of the hop with index `u` as `(a, b)` with `K = [a] P +
/// [b] Q` on the deterministic basis: `(1, u)` for `u < 2^(f-2)`, else
/// `(2 (u - 2^(f-2)), 1)`, an even `a` below `2^(f-2)`.
pub fn hop_coefficients<L: FpBackend>(
    u: &[u64; MAX_ORDER_WORDS],
) -> ([u64; MAX_ORDER_WORDS], [u64; MAX_ORDER_WORDS]) {
    let f = L::TWO_ADIC_EXPONENT as usize;
    let mut one = [0u64; MAX_ORDER_WORDS];
    one[0] = 1;
    if !bit(u, f - 2) {
        return (one, *u);
    }
    let mut s = *u;
    s[(f - 2) / 64] &= !(1u64 << ((f - 2) % 64));
    let mut carry = 0u64;
    for w in s.iter_mut() {
        let top = *w >> 63;
        *w = (*w << 1) | carry;
        carry = top;
    }
    (s, one)
}

/// The kernel point `[a] P + [b] Q` of the hop with index `u`
/// ([`hop_coefficients`]) on `basis`, by one three-point ladder: `P + [u] Q`
/// in the first branch, `Q + [s] P` in the second (`x(Q - P) = x(P - Q)`).
/// `curve` must be the basis's curve with `A24` normalised.
pub fn hop_kernel<L: FpBackend>(
    basis: &EcBasis<L>,
    u: &[u64; MAX_ORDER_WORDS],
    curve: &EcCurve<L>,
) -> Option<EcPoint<L>> {
    let f = L::TWO_ADIC_EXPONENT as usize;
    let w = L::ORDER_WORDS;
    let (a, b) = hop_coefficients::<L>(u);
    if bit(u, f - 2) {
        ec_ladder3pt(&a[..w], &basis.q, &basis.p, &basis.pmq, curve)
    } else {
        ec_ladder3pt(&b[..w], &basis.p, &basis.q, &basis.pmq, curve)
    }
}

/// The Montgomery model of `curve` (normalised, `A = a`) in which the
/// 2-torsion point `[2] t4` sits at `(0, 0)`, from a point `t4` of order 4
/// not above `(0, 0)`, and the x-line map onto it. With `alpha = x([2]
/// t4)`, a root of `x^2 + A x + 1`, and `lambda = x(t4) - alpha`, so that
/// `lambda^2 = alpha^2 - 1` (the 4-torsion points above `alpha` are the
/// ones at `x = +-1` of the new model), the map is `x -> (x - alpha) /
/// lambda`, i.e. `(X : Z) -> (X - alpha Z : lambda Z)`, and the coefficient
/// `A' = (2 alpha - 1/alpha) / lambda`: `y^2 = x (x - alpha)(x - 1/alpha)`
/// becomes `lambda^3 x' (x' + alpha/lambda)(x' + (alpha - 1/alpha)/lambda)`.
/// The model is the curve or its quadratic twist, which the x-only
/// arithmetic does not distinguish. `None` if `t4` is not such a point.
pub fn model_with_origin_at<L: FpBackend>(
    curve: &EcCurve<L>,
    t4: &EcPoint<L>,
) -> Option<(EcCurve<L>, EcChangeCoordMatrix<L>)> {
    let mut c = curve.clone();
    c.normalize_curve_and_a24();
    let mut t2 = ec_dbl(t4, &c);
    if !bool::from(t2.is_two_torsion(&c)) || bool::from(t2.x.ct_is_zero()) {
        return None;
    }
    t2.normalize();
    let alpha = t2.x.clone();
    let mut t = t4.clone();
    t.normalize();
    let lambda = t.x.sub(&alpha);
    if bool::from(lambda.ct_is_zero()) {
        return None;
    }
    let alpha_inv = alpha.inv();
    let a = alpha.add(&alpha).sub(&alpha_inv).mul(&lambda.inv());
    let mut model = EcCurve::<L>::init();
    model.a = a;
    model.normalize_curve_and_a24();
    let m = EcChangeCoordMatrix {
        a: Fp2::one(),
        b: alpha.neg(),
        c: Fp2::zero(),
        d: lambda,
    };
    Some((model, m))
}

/// The `2^(f-2)`-isogeny from `curve` with kernel `<[4] K>` for a kernel
/// point `K` of order `2^f`, whichever 2-torsion point it lies above; its
/// codomain in canonical form. `aux` is a point of order 4 of `curve` not
/// above `(0, 0)` (the walk takes `[2^(f-2)] P` of the deterministic
/// basis), used only when `K` lies above `(0, 0)`: the chain's formulas
/// want the kernel's 2-torsion point away from `(0, 0)`, so the hop then
/// changes to the Montgomery model of the curve with `[2] aux` at `(0, 0)`
/// ([`model_with_origin_at`]), carrying `K` along; the codomain's canonical
/// form does not depend on the domain's model. `None` if `K` does not have
/// order `2^f` or a chain step fails.
pub fn hop_from_kernel<L: FpBackend>(
    curve: &EcCurve<L>,
    kernel: &EcPoint<L>,
    aux: &EcPoint<L>,
) -> Option<EcCurve<L>> {
    let f = L::TWO_ADIC_EXPONENT as usize;
    let mut c = curve.clone();
    c.normalize_curve_and_a24();
    let t2 = ec_dbl_iter(kernel, f - 1, &mut c);
    if !bool::from(t2.is_two_torsion(&c)) {
        return None;
    }
    if !bool::from(t2.x.ct_is_zero()) {
        return iso_isogeny_2chain_from(&c, kernel, f as u32);
    }
    let (model, m) = model_with_origin_at(&c, aux)?;
    let mut k = kernel.clone();
    ec_apply_isomorphism(&mut k, &m);
    iso_isogeny_2chain_from(&model, &k, f as u32)
}

/// One hop: the `2^(f-2)`-isogeny from `curve` with the kernel of index `u`
/// on the deterministic basis of `curve[2^f]`; its codomain in canonical
/// form. `curve` is normalised in place (its basis is what a caller pulling
/// the kernel back needs; [`ec_curve_to_basis_2f_to_hint`] recomputes it).
pub fn walk_hop<L: FpBackend + PrimePrecomp>(
    curve: &mut EcCurve<L>,
    u: &[u64; MAX_ORDER_WORDS],
) -> Option<EcCurve<L>> {
    let f = L::TWO_ADIC_EXPONENT;
    let (basis, _) = ec_curve_to_basis_2f_to_hint(curve, f, 0)?;
    let kernel = hop_kernel::<L>(&basis, u, curve)?;
    let aux = ec_dbl_iter(&basis.p, (f - 2) as usize, curve);
    hop_from_kernel(curve, &kernel, &aux)
}

/// The whole walk from `curve`: the endpoint `E'_vk` in canonical form.
pub fn walk<L: FpBackend + PrimePrecomp>(
    curve: &EcCurve<L>,
    indices: &PathScalars,
) -> Option<EcCurve<L>> {
    let mut e = curve.clone();
    for u in indices.iter() {
        e = walk_hop(&mut e, u)?;
    }
    Some(e)
}

/// The public key `(E, hint)` with the hint at `2^t`, as key generation
/// emits it; `None` if the bounded basis search fails on the curve.
pub fn public_key_at<L: FpBackend + PrimePrecomp>(
    mut curve: EcCurve<L>,
    t: u32,
) -> Option<PublicKey<L>> {
    let (_, hint) = ec_curve_to_basis_2f_to_hint(&mut curve, t, 0)?;
    curve.is_a24_computed_and_normalized = false;
    Some(PublicKey { curve, hint })
}

/// `RandPK(pk, rho)` with the hint at `2^t`: the derived public key, in the
/// encoding of a fresh one. Deterministic in `(pk, rho)`. `None` only if a
/// hop's chain fails, which a valid public key never causes.
pub fn rand_pk<L: FpBackend + PrimePrecomp>(
    t: u32,
    pk: &PublicKey<L>,
    rho: &[u8],
) -> Option<PublicKey<L>> {
    let mut buf = [0u8; MAX_PUBLICKEY_BYTES];
    let bytes = pk.to_bytes(&mut buf);
    let indices = h_path::<L>(&bytes[..bytes.len() - 1], rho);
    let e = walk(&pk.curve, &indices)?;
    public_key_at(e, t)
}
