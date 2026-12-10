//! ECLIPSE in dimension 4, experimental (feature `dim4`).
//!
//! ECLIPSE hashes the message to one square `s` and signs with an isogeny
//! of prime degree `2^(2e'-1) - s^2`, checked in dimension 2. Here the
//! message is hashed to two squares `(a1, a2)` ([`hash`]), the signature
//! is an isogeny `phi: E_vk -> E_sig` of prime degree `q = 2^e - a1^2 -
//! a2^2`, and the verifier embeds it in a chain of `e` steps in dimension
//! 4, of which it computes one half. The degree is half as long as
//! ECLIPSE's, and so is the torsion the signature carries.
//!
//! Keys are ECLIPSE's. The signature is the salt, `E_sig`, the images of
//! the key's basis of `E_vk[2^r]`, `r = e/2 + 2`, as three coefficients,
//! and the tag ([`encode`]). The verifier:
//!
//! 1. recomputes `(a1, a2, q)` and the tag from the hash of the key, the
//!    message and the signature's salt, and tests `q` as ECLIPSE's verifier
//!    tests its degree (Miller-Rabin with bases derived from the digest);
//! 2. compares the tag;
//! 3. decodes the signature strictly, the fourth coefficient recovered
//!    from `q`;
//! 4. runs the dimension-4 check on `(E_vk, E_sig)`, the basis and its
//!    images, `q` and `(a1, a2)`, with two kernel points and one
//!    half-chain, and with the third component of the chain's image
//!    compared with the signature's two points.
//!
//! The comparison in step 4 is what fixes the signature's points. The
//! chain and its image condition on the squares alone accept `(R', S')`
//! and `([c] R', [c] S')` for every `c` with `c^2 = 1` modulo `2^r`: the
//! sign, which the normalised matrix removes as in ECLIPSE, and `c = 1 +
//! 2^(r-1)`, which nothing in the format removes. ECLIPSE's verifier
//! compares the second component of its chain's image with the signature's
//! points for the same reason.
//!
//! The dimension-4 chain is `sqisign-verify`'s, called on explicit data;
//! curves and points cross to it as bytes. It allocates, so this feature
//! needs a global allocator, unlike the rest of the crate.
//!
//! Not the scheme the paper specifies, not covered by its proof or its
//! Lean files, not a stable format, not audited.

pub mod encode;
pub mod hash;

use crate::ec::basis::ec_curve_to_basis_2f_from_hint;
use crate::ec::pairing::{weil, DlogTable};
use crate::ec::point::{ec_dbl_iter, ec_dbl_iter_basis, test_basis_order_twof, xadd};
use crate::ec::{EcBasis, EcCurve, EcPoint};
use crate::eclipse::{is_canonical, SufLevel};
use crate::fp::Fp2;
use crate::hash::{tag_matches, MAX_TAG_BYTES};
use crate::params::{P324_3, P500_27, P664_17};
use crate::salt_prism::{PublicKey, Signature, MAX_PUBLICKEY_BYTES};
use hash::TwoSquaresParams;
use sqisign_verify::fp::Fp2 as HdFp2;
use sqisign_verify::hd::{
    hd_verify_explicit, HdExplicit, HdExplicitOptions, HdLevel, HdVerifyOptions, U6, W,
};
pub use sqisign_verify::hd::{HalfChains, HdReject, KernelPoints};

/// The variant's parameters at a level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dim4Params {
    /// Security parameter.
    pub lambda: u32,
    /// The hash to two squares: `e`, the salt, the Miller-Rabin rounds, the
    /// tag.
    pub hash: TwoSquaresParams,
}

impl Dim4Params {
    /// `e`: the chain has `e` steps, `q` has `e` bits.
    pub const fn e(&self) -> u32 {
        self.hash.e
    }
    /// `r = e/2 + 2`: the torsion of the basis, the modulus of the
    /// signature's coefficients.
    pub const fn torsion(&self) -> u32 {
        self.hash.e / 2 + 2
    }
}

/// Level I: `e = 194`.
pub const LEVEL1: Dim4Params = Dim4Params {
    lambda: 128,
    hash: hash::LEVEL1,
};
/// Level III: `e = 258`.
pub const LEVEL3: Dim4Params = Dim4Params {
    lambda: 192,
    hash: hash::LEVEL3,
};
/// Level V: `e = 322`.
pub const LEVEL5: Dim4Params = Dim4Params {
    lambda: 256,
    hash: hash::LEVEL5,
};

/// A level of the variant: ECLIPSE's level (the key's), the variant's
/// parameters, and the same prime as `sqisign-verify` knows it.
pub trait Dim4Level: SufLevel {
    /// The variant's parameters.
    const DIM4: Dim4Params;
    /// The prime in `sqisign-verify`.
    type Hd: HdLevel;
}

impl Dim4Level for P324_3 {
    const DIM4: Dim4Params = LEVEL1;
    type Hd = sqisign_verify::P324_3;
}
impl Dim4Level for P500_27 {
    const DIM4: Dim4Params = LEVEL3;
    type Hd = sqisign_verify::P500_27;
}
impl Dim4Level for P664_17 {
    const DIM4: Dim4Params = LEVEL5;
    type Hd = sqisign_verify::P664_17;
}

/// Why a signature is rejected, by the step that rejects it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dim4Reject {
    /// Not the length of a signature.
    Length,
    /// The hash of the salt gives no prime `q`.
    NotInSet,
    /// The tag is not the hash's.
    Tag,
    /// The strict decoder refuses the bytes.
    Decode,
    /// A point of the signature has no lift to its curve.
    Lift,
    /// The dimension-4 check refuses the isogeny.
    Chain(HdReject),
}

/// What the verifier reports beside the verdict.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dim4Report {
    /// The half-chain ran with four kernel points because the check of
    /// [`KernelPoints::TwoWithImageCheck`] failed.
    pub fell_back: bool,
}

/// The options of the dimension-4 check. The default is the verifier of
/// the variant: two kernel points with the check at the gluing, one
/// half-chain, the third component of the image compared with the
/// signature's points, and no second test of the points' orders and
/// pairings, which the key's preparation and the strict decoder have
/// established.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dim4Options {
    /// The kernel points carried after the gluing.
    pub kernel_points: KernelPoints,
    /// The half-chains computed.
    pub half_chains: HalfChains,
    /// Test again, inside the dimension-4 check, that the four points have
    /// order dividing `2^r` and that the pairings match `q`.
    pub check_points: bool,
    /// Compare the third component of the chain's image with the
    /// signature's points (see the module). Off, the check accepts the
    /// points multiplied by `1 + 2^(r-1)`: for measurements and tests.
    pub bind_images: bool,
}

impl Default for Dim4Options {
    fn default() -> Self {
        Self {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::One,
            check_points: false,
            bind_images: true,
        }
    }
}

/// A public key prepared for the variant: the key's basis of `E_vk[2^r]`
/// (the `[2^(e'+2-r)]` multiple of its ECLIPSE basis, so that keys and
/// secret keys are ECLIPSE's unchanged), the logarithm table of its Weil
/// pairing, the encoded key, and the key's side of the dimension-4 check:
/// the basis as affine points and the two points of order `2^f` above
/// them that the image condition is evaluated on.
pub struct Dim4Key<L: Dim4Level> {
    pk: PublicKey<L>,
    dlog: DlogTable<L>,
    evk: [u8; MAX_PUBLICKEY_BYTES],
    evk_len: usize,
    a_dom: HdFp2<L::Hd>,
    basis: [[HdFp2<L::Hd>; 2]; 2],
    t: [HdFp2<L::Hd>; 2],
    t_s: [HdFp2<L::Hd>; 2],
}

/// `X / Z`, or `None` for the point at infinity.
fn affine_x<L: Dim4Level>(p: &EcPoint<L>) -> Option<Fp2<L>> {
    (!bool::from(p.z.ct_is_zero())).then(|| p.x.mul(&p.z.inv()))
}

/// `x (x^2 + A x + 1)`.
fn curve_rhs<L: Dim4Level>(x: &Fp2<L>, a: &Fp2<L>) -> Fp2<L> {
    x.sqr().add(&a.mul(x)).add(&Fp2::one()).mul(x)
}

/// `(x, y)` on `y^2 = x^3 + A x^2 + x` for a root `y`, or `None` when `x`
/// is not the abscissa of a point of the curve over the field.
fn lift_point<L: Dim4Level>(x: &Fp2<L>, a: &Fp2<L>) -> Option<[Fp2<L>; 2]> {
    let rhs = curve_rhs(x, a);
    let y = rhs.sqrt();
    bool::from(y.sqr().ct_equal(&rhs)).then(|| [x.clone(), y])
}

/// A basis given as `x(P), x(Q), x(P - Q)` as two affine points: `P` with
/// a root for `y`, and `Q` by the Okeya-Sakurai formula, so that the
/// difference of the two points is the third abscissa. The pair is
/// defined up to a common sign, as the basis is.
fn lift_basis<L: Dim4Level>(b: &EcBasis<L>, a: &Fp2<L>) -> Option<[[Fp2<L>; 2]; 2]> {
    let xp = affine_x(&b.p)?;
    let xq = affine_x(&b.q)?;
    let xd = affine_x(&b.pmq)?;
    let p = lift_point(&xp, a)?;
    if bool::from(p[1].ct_is_zero()) {
        return None;
    }
    // y_Q = ((x_P - x_Q)^2 x_D - (x_P + x_Q + 2A)(x_P x_Q + 1) + 2A) / (2 y_P)
    let two_a = a.add(a);
    let num = xp
        .sub(&xq)
        .sqr()
        .mul(&xd)
        .sub(&xp.add(&xq).add(&two_a).mul(&xp.mul(&xq).add(&Fp2::one())))
        .add(&two_a);
    let yq = num.mul(&p[1].add(&p[1]).inv());
    // Q on the curve with this ordinate: fails if the third abscissa is
    // not that of a difference of the first two
    if !bool::from(yq.sqr().ct_equal(&curve_rhs(&xq, a))) {
        return None;
    }
    Some([p, [xq, yq]])
}

/// A field element of this crate as `sqisign-verify`'s, through its bytes.
fn to_hd<L: Dim4Level>(x: &Fp2<L>) -> Option<HdFp2<L::Hd>> {
    HdFp2::<L::Hd>::decode(&x.encode()[..])
}

fn point_to_hd<L: Dim4Level>(p: &[Fp2<L>; 2]) -> Option<[HdFp2<L::Hd>; 2]> {
    Some([to_hd::<L>(&p[0])?, to_hd::<L>(&p[1])?])
}

impl<L: Dim4Level> Dim4Key<L> {
    /// Prepare `pk`. `None` if the key is malformed, as ECLIPSE's prepared
    /// key: coefficient not a valid curve, `C != 1`, basis not of its
    /// order, model not canonical, pairing not primitive.
    pub fn new(pk: &PublicKey<L>) -> Option<Self> {
        let params = &L::DIM4;
        let key_torsion = L::PARAMS.torsion();
        let r = params.torsion();
        if r > key_torsion {
            return None;
        }
        if !EcCurve::<L>::verify_a(&pk.curve.a) || !bool::from(pk.curve.c.ct_is_one()) {
            return None;
        }
        let mut curve = pk.curve.clone();
        let key_basis = ec_curve_to_basis_2f_from_hint(&mut curve, key_torsion, pk.hint)?;
        if !test_basis_order_twof(&key_basis, &curve, key_torsion as usize) {
            return None;
        }
        if !is_canonical(&mut curve, &key_basis, key_torsion) {
            return None;
        }
        let basis = ec_dbl_iter_basis(&key_basis, (key_torsion - r) as usize, &mut curve);
        let z_vk = weil(r, &basis.p, &basis.q, &basis.pmq, &mut curve);
        let dlog = DlogTable::new(&z_vk, r)?;
        // the points of order 2^f of the image condition, above the two
        // basis points: the first point of the hint basis at the full
        // power of two, and whichever of its second point and the other
        // difference lies above the second (the hint basis fixes its
        // difference point at each torsion separately)
        let f = L::TWO_ADIC_EXPONENT;
        let full = ec_curve_to_basis_2f_from_hint(&mut curve, f, pk.hint)?;
        let t = lift_point(&affine_x(&full.p)?, &curve.a)?;
        let other = xadd(&full.p, &full.pmq, &full.q);
        let above_q = |c: &EcPoint<L>, curve: &mut EcCurve<L>| {
            bool::from(ec_dbl_iter(c, (f - r) as usize, curve).ct_equal(&basis.q))
        };
        let top_q = if above_q(&full.q, &mut curve) {
            full.q.clone()
        } else if above_q(&other, &mut curve) {
            other
        } else {
            return None;
        };
        let t_s = lift_point(&affine_x(&top_q)?, &curve.a)?;
        let lifted = lift_basis(&basis, &curve.a)?;
        let mut evk = [0u8; MAX_PUBLICKEY_BYTES];
        let evk_len = pk.to_bytes(&mut evk).len();
        Some(Self {
            pk: pk.clone(),
            dlog,
            evk,
            evk_len,
            a_dom: to_hd::<L>(&curve.a)?,
            basis: [point_to_hd::<L>(&lifted[0])?, point_to_hd::<L>(&lifted[1])?],
            t: point_to_hd::<L>(&t)?,
            t_s: point_to_hd::<L>(&t_s)?,
        })
    }

    /// The key.
    pub fn public_key(&self) -> &PublicKey<L> {
        &self.pk
    }

    /// The encoded key, as the hash absorbs it.
    pub fn encoded(&self) -> &[u8] {
        &self.evk[..self.evk_len]
    }

    /// The key's coefficient as the wire encodes it: what seeds the
    /// derived Miller-Rabin bases.
    pub fn coefficient(&self) -> &[u8] {
        &self.evk[..self.evk_len.saturating_sub(1)]
    }

    /// The logarithm table of `e(P_vk, Q_vk)` at `2^r`, for the decoder.
    pub fn dlog_table(&self) -> &DlogTable<L> {
        &self.dlog
    }

    /// `Verify`: whether `signature` is a signature of `msg` under the
    /// key.
    pub fn verify(&self, msg: &[u8], signature: &[u8]) -> bool {
        verify_bytes::<L>(self, msg, signature, &Dim4Options::default()).is_ok()
    }
}

/// `Verify` with options, the verdict as the step that rejects: see the
/// module for the four steps.
pub fn verify_bytes<L: Dim4Level>(
    key: &Dim4Key<L>,
    msg: &[u8],
    signature: &[u8],
    opts: &Dim4Options,
) -> Result<Dim4Report, Dim4Reject> {
    let params = &L::DIM4;
    let (salt, wire_tag) =
        encode::salt_and_tag::<L>(params, signature).ok_or(Dim4Reject::Length)?;
    let h = hash::hash_to_two_squares(&params.hash, key.coefficient(), key.encoded(), msg, salt)
        .ok_or(Dim4Reject::NotInSet)?;
    let mut tag = [0u8; MAX_TAG_BYTES];
    tag[..wire_tag.len()].copy_from_slice(wire_tag);
    if !tag_matches(params.hash.tag_bytes, &h.tag, &tag) {
        return Err(Dim4Reject::Tag);
    }
    let sig = encode::signature_from_bytes::<L>(params, &key.dlog, &h.q, signature)
        .ok_or(Dim4Reject::Decode)?;
    check_isogeny::<L>(key, &sig, &h.a1, &h.a2, &h.q, opts)
}

/// The dimension-4 check alone: `sig`'s curve and points as the images of
/// the key's basis under an isogeny of degree `q`, with the squares `(a1,
/// a2)`, all three given by the caller as limbs. [`verify_bytes`] calls it
/// with the hash's values on a signature it has just decoded; the tests
/// call it with other values. Not a verifier: nothing here binds the data
/// to a message, and `check_points` off assumes a decoded signature.
#[doc(hidden)]
pub fn check_isogeny<L: Dim4Level>(
    key: &Dim4Key<L>,
    sig: &Signature<L>,
    a1: &[u64],
    a2: &[u64],
    q: &[u64],
    opts: &Dim4Options,
) -> Result<Dim4Report, Dim4Reject> {
    let params = &L::DIM4;
    if !bool::from(sig.curve.c.ct_is_one()) {
        return Err(Dim4Reject::Lift);
    }
    let images = lift_basis(&sig.basis, &sig.curve.a).ok_or(Dim4Reject::Lift)?;
    let limbs = |x: &[u64], n: usize| -> Option<[u64; 6]> {
        let mut out = [0u64; 6];
        for (i, w) in x.iter().enumerate() {
            if i < n {
                out[i] = *w;
            } else if *w != 0 {
                return None;
            }
        }
        Some(out)
    };
    let small = |x: &[u64]| limbs(x, 3).map(|l| W::from_limbs(&l[..3]));
    let malformed = Dim4Reject::Chain(HdReject::MalformedInput);
    let x = HdExplicit::<L::Hd> {
        a_dom: key.a_dom.clone(),
        a_cod: to_hd::<L>(&sig.curve.a).ok_or(Dim4Reject::Lift)?,
        e: params.e(),
        q: U6(limbs(q, 6).ok_or(malformed)?),
        squares: [small(a1).ok_or(malformed)?, small(a2).ok_or(malformed)?],
        basis: key.basis.clone(),
        images: [
            point_to_hd::<L>(&images[0]).ok_or(Dim4Reject::Lift)?,
            point_to_hd::<L>(&images[1]).ok_or(Dim4Reject::Lift)?,
        ],
        t: key.t.clone(),
        t_s: Some(key.t_s.clone()),
    };
    let (verdict, report) = hd_verify_explicit::<L::Hd>(
        &x,
        &HdExplicitOptions {
            chain: HdVerifyOptions {
                kernel_points: opts.kernel_points,
                half_chains: opts.half_chains,
                ..HdVerifyOptions::default()
            },
            check_points: opts.check_points,
            bind_images: opts.bind_images,
        },
    );
    verdict.map_err(Dim4Reject::Chain)?;
    Ok(Dim4Report {
        fell_back: report.fell_back[0] || report.fell_back[1],
    })
}
