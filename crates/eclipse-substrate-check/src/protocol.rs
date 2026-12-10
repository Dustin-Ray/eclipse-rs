//! Key generation, signing and verification (`keygen.c`, `sign.c`,
//! `verify.c`, `common.c`), statement for statement.

use crate::encode::public_key_to_bytes;
use crate::params::Params;
use eclipse_rs::id2iso::{
    arbitrary_isogeny_evaluation, change_of_basis_matrix_tate, change_of_basis_matrix_tate_invert,
    endomorphism_application_even_basis, ideal_to_isogeny_qlapoty, kernel_dlogs_to_ideal_even,
    matrix_application_even_basis, Id2IsoStats,
};
use eclipse_rs::mp::{Ibz, Rng, ShakeRng, SplitRng};
use eclipse_rs::quat::protocol::response_element;
use eclipse_rs::quat::{Mat2x2, QuatIdeal, Vec2};
use eclipse_verify::ec::basis::{ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint};
use eclipse_verify::ec::isogeny::iso_isogeny_2chain;
use eclipse_verify::ec::point::{ec_biscalar_mul_verif, ec_dbl_iter_basis, ec_ladder3pt, ec_mul};
use eclipse_verify::ec::{EcBasis, EcCurve, EcIsogEven, MAX_ORDER_WORDS};
use eclipse_verify::fp::{Fp2, FpBackend};
use eclipse_verify::params::Prime;
use eclipse_verify::precomp::{PrimePrecomp, EXTRA_TORSION};
use eclipse_verify::theta::chain::theta_chain_compute_and_eval;
use eclipse_verify::theta::{
    ChainMode, ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints,
};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

/// `scalar_t`: `NWORDS_ORDER` little-endian digits (zero-padded here).
pub type Scalar = [u64; MAX_ORDER_WORDS];

/// `public_key_t`.
#[derive(Clone, Debug)]
pub struct PublicKey<L: Prime> {
    /// `E_pk`, with `C = 1` once encoded.
    pub curve: EcCurve<L>,
    /// Hint for the canonical basis of `E_pk[2^(CHALLENGE_BITS + 2)]`.
    pub hint_pk: u8,
}

/// `secret_key_t` (the canonical basis is not kept: signing recomputes
/// nothing from it).
#[derive(Clone, Debug)]
pub struct SecretKey<L: Prime, const N: usize> {
    /// `E_pk`.
    pub curve: EcCurve<L>,
    /// The secret ideal in inert form.
    pub secret_ideal: QuatIdeal<N>,
    /// Change of basis from the canonical basis of `E_pk[2^(CHALLENGE_BITS
    /// + 2)]` to the image of `E0`'s basis, reduced modulo
    /// `2^CHALLENGE_BITS` and normalised.
    pub mat_bacan_to_ba0_two: Mat2x2<N>,
}

/// `signature_t`.
#[derive(Clone, Debug)]
pub struct Signature<L: Prime> {
    /// Montgomery coefficient of the auxiliary curve.
    pub e_aux_a: Fp2<L>,
    /// Change of basis on the challenge curve, entries in
    /// `[0, 2^(RESPONSE_BITS + 2))`, normalised.
    pub mat_bchall_can_to_bchall: [[Scalar; 2]; 2],
    /// The challenge scalar.
    pub chall_coeff: Scalar,
    /// Basis hint of the auxiliary curve.
    pub hint_aux: u8,
    /// Basis hint of the challenge curve.
    pub hint_chall: u8,
}

/// `HD_EXTRA_TORSION`: the chains of `sign` and `verify` use two more bits
/// of torsion than their length.
const HD_EXTRA_TORSION: u32 = 2;

/// `prng_seed`: the 48-byte root seed, from which the domain streams are
/// derived (`prng_domain_seed`).
fn prng_seed(entropy: &mut impl Rng) -> Option<[u8; 48]> {
    let mut seed = [0u8; 48];
    entropy.fill(&mut seed).then_some(seed)
}

fn domain(seed: &[u8; 48], dom: &[u8; 3]) -> ShakeRng {
    ShakeRng::new(seed, dom)
}

fn digits<const N: usize>(x: &Ibz<N>) -> Scalar {
    let mut d = [0u64; MAX_ORDER_WORDS];
    x.to_digits(&mut d);
    d
}

/// `hash_to_challenge`: `SHAKE256("SQI" || pk || A_com || msg)`, the first
/// `CHALLENGE_BYTES` as a little-endian scalar. `A_com` is taken as
/// stored, without normalisation, as in the reference.
pub fn hash_to_challenge<L: FpBackend, const N: usize>(
    params: &Params<N>,
    pk: &PublicKey<L>,
    com_curve: &EcCurve<L>,
    msg: &[u8],
) -> Scalar {
    let mut h = Shake256::default();
    h.update(b"SQI");
    h.update(&public_key_to_bytes(pk));
    h.update(&com_curve.a.encode()[..]);
    h.update(msg);
    let mut bytes = vec![0u8; params.challenge_bytes];
    h.finalize_xof().read(&mut bytes);
    let mut s = [0u64; MAX_ORDER_WORDS];
    for (i, b) in bytes.iter().enumerate() {
        s[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    s
}

/// `protocols_keygen`. `entropy` stands for `randombytes`: it supplies the
/// 48-byte root seed and nothing else. `None` only on an entropy failure
/// or an impossible discrete logarithm.
pub fn keygen<L: FpBackend + PrimePrecomp, const N: usize>(
    params: &Params<N>,
    entropy: &mut impl Rng,
) -> Option<(PublicKey<L>, SecretKey<L, N>)> {
    let alg = &params.alg;
    let act = &params.act;
    let seed = prng_seed(entropy)?;
    let mut def = domain(&seed, b"def");
    let mut key = SplitRng {
        domain: domain(&seed, b"key"),
        default: &mut def,
    };
    debug_assert_eq!(params.torsion_even_power, L::TWO_ADIC_EXPONENT);

    // iterating until a solution has been found
    let (mut secret_ideal, mut curve, b_0_two) = loop {
        let Some(ideal) = QuatIdeal::random_given_prime_norm(&params.sec_degree, alg, &mut key)
        else {
            continue;
        };
        // replacing the secret key ideal by a shorter equivalent one
        let Some((_, ideal)) = ideal.small_equivalent_coprime(Some(&Ibz::zero()), alg, &mut key)
        else {
            continue;
        };
        let Some((curve, basis)) = arbitrary_isogeny_evaluation::<L, N>(&ideal, alg, act, &mut key)
        else {
            continue;
        };
        break (ideal, curve, basis);
    };

    // a deterministic basis with a hint, and the change of basis to the
    // image of E0's basis
    let f_chall = params.challenge_bits + EXTRA_TORSION;
    let (canonical_basis, hint_pk) = ec_curve_to_basis_2f_to_hint(&mut curve, f_chall, 0)?;
    let mut mat: Mat2x2<N> =
        change_of_basis_matrix_tate(&canonical_basis, &b_0_two, &mut curve, f_chall)?;
    for row in mat.0.iter_mut() {
        for x in row.iter_mut() {
            *x = x.mod2exp(params.challenge_bits);
        }
    }
    mat.normalize(params.challenge_bits);

    // the public key is the curve without precomputation
    let mut pk_curve = curve.clone();
    pk_curve.is_a24_computed_and_normalized = false;
    debug_assert!(bool::from(pk_curve.c.ct_is_one()));

    // the known bounds
    let fp_bits = 8 * params.fp_encoded_bytes as i32;
    secret_ideal.norm.set_bound(fp_bits + 1);
    secret_ideal.x.set_bound(fp_bits + 1);
    secret_ideal.y.set_bound(fp_bits + 1);
    for row in mat.0.iter_mut() {
        for x in row.iter_mut() {
            x.set_bound(8 * params.challenge_bytes as i32 + 1);
        }
    }

    Some((
        PublicKey {
            curve: pk_curve,
            hint_pk,
        },
        SecretKey {
            curve,
            secret_ideal,
            mat_bacan_to_ba0_two: mat,
        },
    ))
}

/// `protocols_sign`. `None` where the reference returns 0 (the negligible
/// non-coprimality events, a failed chain) or on an entropy failure.
pub fn sign<L: FpBackend + PrimePrecomp, const N: usize>(
    params: &Params<N>,
    pk: &PublicKey<L>,
    sk: &SecretKey<L, N>,
    msg: &[u8],
    entropy: &mut impl Rng,
) -> Option<Signature<L>> {
    let alg = &params.alg;
    let act = &params.act;
    let f = L::TWO_ADIC_EXPONENT;
    let reduced_order = params.response_bits + HD_EXTRA_TORSION;
    let seed = prng_seed(entropy)?;
    let mut def = domain(&seed, b"def");

    // the commitment: a prime-norm ideal, its small equivalent coprime to
    // two, and its isogeny with the images of E0's basis
    let (mut e_com, b_com, ideal_commit) = {
        let mut com = SplitRng {
            domain: domain(&seed, b"com"),
            default: &mut def,
        };
        let ideal = QuatIdeal::random_given_prime_norm(&params.sec_degree, alg, &mut com)?;
        let (_, ideal) = ideal.small_equivalent_coprime(Some(&Ibz::two()), alg, &mut com)?;
        let (e_com, b_com) = arbitrary_isogeny_evaluation::<L, N>(&ideal, alg, act, &mut com)?;
        (e_com, b_com, ideal)
    };

    // the challenge: a scalar, the kernel P + [s] Q in the canonical basis
    // of E_pk, pulled back to E0 through the secret key's basis change
    let chall_coeff = hash_to_challenge(params, pk, &e_com, msg);
    let vec = Vec2([
        Ibz::set(1, 2),
        Ibz::from_digits(&chall_coeff[..L::ORDER_WORDS]),
    ]);
    let vec = sk.mat_bacan_to_ba0_two.eval(&vec);
    let (ideal_chall_two, chall_split) =
        kernel_dlogs_to_ideal_even(&vec, params.challenge_bits, alg, act)?;

    // the response and the auxiliary ideal
    let (ideal_skchall, resp_quat, deg_odd, sk_chall_quat, aux_ideal, mut aux_split) = {
        let mut res = SplitRng {
            domain: domain(&seed, b"res"),
            default: &mut def,
        };
        let (ideal_skchall, resp_quat, deg_odd, sk_chall_quat) = response_element(
            &sk.secret_ideal,
            &ideal_chall_two,
            Some(&chall_split),
            &ideal_commit,
            params.response_bits - 1,
            alg,
            &mut res,
        )?;
        if !ideal_skchall.norm.gcd(&ideal_commit.norm).is_one() {
            // "Non-coprime resp norms. This should never happen."
            return None;
        }
        let remain = Ibz::<N>::one().mul_2exp(params.response_bits);
        let mut random_aux_norm = remain.sub(&deg_odd);
        random_aux_norm.set_bound(params.response_bits as i32 + 1);
        let (aux_ideal, aux_split) = QuatIdeal::random_given_arbitrary_odd_norm(
            &random_aux_norm,
            &sk_chall_quat,
            alg,
            &mut res,
        )?;
        (
            ideal_skchall,
            resp_quat,
            deg_odd,
            sk_chall_quat,
            aux_ideal,
            aux_split,
        )
    };
    let _ = sk_chall_quat;
    if !aux_ideal.norm.gcd(&ideal_skchall.norm).is_one()
        || !aux_ideal.norm.gcd(&sk.secret_ideal.norm).is_one()
    {
        // "Non-coprime aux norms. This should never happen."
        return None;
    }
    let ideal_skchall_aux = QuatIdeal::intersect_o0(&aux_ideal, &ideal_skchall, Some(&aux_split));

    // 2^(RESPONSE_BITS + HD_EXTRA_TORSION): the torsion above the kernel
    let remain = Ibz::<N>::one().mul_2exp(params.response_bits + HD_EXTRA_TORSION);

    // the isogeny of the intersection, and the response applied to the
    // images of E0's basis
    let out = ideal_to_isogeny_qlapoty::<L, N>(
        &ideal_skchall_aux,
        alg,
        act,
        &mut def,
        &mut Id2IsoStats::default(),
    )?;
    let mut e_aux = out.codomain;
    let mut b_aux = out.basis;
    let degree_resp_inv = ideal_skchall.norm.invmod(&remain)?;
    for c in aux_split.coord.0.iter_mut().take(2) {
        *c = c.mul(&degree_resp_inv).modulo(&remain);
    }
    for c in aux_split.coord.0.iter_mut().skip(2) {
        c.set_bound(remain.get_bound());
    }
    let resp_aux_quat = aux_split.mul(&resp_quat, alg);
    endomorphism_application_even_basis(&mut b_aux, &e_aux, &resp_aux_quat, f, false, alg, act)?;

    // reduce both bases to the relevant order
    let b_com = ec_dbl_iter_basis(&b_com, (f - reduced_order) as usize, &mut e_com);
    let b_aux = ec_dbl_iter_basis(&b_aux, (f - reduced_order) as usize, &mut e_aux);

    // the (2^RESPONSE_BITS, 2^RESPONSE_BITS)-isogeny E_com x E_aux ->
    // E_aux2 x E_chall2 with kernel <(B_com.P, [1/deg] B_aux.P), (B_com.Q,
    // [1/deg] B_aux.Q)>, pushing B_com
    let degree_resp_inv = deg_odd.invmod(&remain)?;
    let mut e12 = ThetaCoupleCurve {
        e1: e_com,
        e2: e_aux,
    };
    let mut ker = ThetaKernelCouplePoints::from_bases(&b_com, &b_aux);
    let scalar = digits(&degree_resp_inv);
    let scalar = &scalar[..L::ORDER_WORDS];
    ker.t1.p2 = ec_mul(&ker.t1.p2, scalar, reduced_order as usize, &mut e12.e2);
    ker.t2.p2 = ec_mul(&ker.t2.p2, scalar, reduced_order as usize, &mut e12.e2);
    let push = [
        ThetaCouplePoint::on_e1(b_com.p.clone()),
        ThetaCouplePoint::on_e1(b_com.q.clone()),
        ThetaCouplePoint::on_e1(b_com.pmq.clone()),
    ];
    let out = theta_chain_compute_and_eval(
        params.response_bits as u16,
        &mut e12,
        &ker,
        &push,
        ChainMode::Both,
    )?;
    let img = |i: usize| out.images[i].as_ref().expect("pushed point");
    // the auxiliary curve is the second factor, the challenge curve the first
    let mut e_aux_2 = out.codomain.e2.clone();
    let mut e_chall = out.codomain.e1.clone();
    let b_aux_2 = EcBasis::new(img(0).p2.clone(), img(1).p2.clone(), img(2).p2.clone());
    let mut b_chall_2 = EcBasis::new(img(0).p1.clone(), img(1).p1.clone(), img(2).p1.clone());

    // set_aux_curve_signature
    e_aux_2.normalize();
    let e_aux_a = e_aux_2.a.clone();

    // compute_and_set_basis_change_matrix
    let (b_can_chall, hint_chall) = ec_curve_to_basis_2f_to_hint(&mut e_chall, f, reduced_order)?;
    let (b_aux_2_can, hint_aux) = ec_curve_to_basis_2f_to_hint(&mut e_aux_2, f, reduced_order)?;
    let mut mat_baux2_to_baux2_can: Mat2x2<N> =
        change_of_basis_matrix_tate_invert(&b_aux_2_can, &b_aux_2, &mut e_aux_2, reduced_order)?;
    matrix_application_even_basis(
        &mut b_chall_2,
        &e_chall,
        &mut mat_baux2_to_baux2_can,
        reduced_order,
        true,
    )?;
    let mut mat_bchall_can_to_bchall: Mat2x2<N> =
        change_of_basis_matrix_tate(&b_chall_2, &b_can_chall, &mut e_chall, reduced_order)?;
    mat_bchall_can_to_bchall.normalize(reduced_order);
    let mut mat = [[[0u64; MAX_ORDER_WORDS]; 2]; 2];
    for (row, src) in mat.iter_mut().zip(mat_bchall_can_to_bchall.0.iter()) {
        for (x, s) in row.iter_mut().zip(src.iter()) {
            debug_assert!(s.bitsize() as u32 <= reduced_order);
            *x = digits(s);
        }
    }

    Some(Signature {
        e_aux_a,
        mat_bchall_can_to_bchall: mat,
        chall_coeff,
        hint_aux,
        hint_chall,
    })
}

/// `check_canonical_basis_change_matrix`: entries in `[0, 2^(RESPONSE_BITS
/// + 2))` and the matrix normalised.
fn check_canonical_basis_change_matrix<L: FpBackend, const N: usize>(
    params: &Params<N>,
    sig: &Signature<L>,
) -> bool {
    let mid = Ibz::<N>::one().mul_2exp(params.response_bits + HD_EXTRA_TORSION - 1);
    let bound = mid.mul_2exp(1);
    let mut normal = false;
    for row in sig.mat_bchall_can_to_bchall.iter() {
        for x in row.iter() {
            let tmp = Ibz::<N>::from_digits(&x[..L::ORDER_WORDS]);
            if !tmp.is_positive() || tmp >= bound {
                return false;
            }
            if normal {
                continue;
            }
            if tmp > mid {
                return false;
            }
            normal = tmp < mid && !tmp.is_zero();
        }
    }
    true
}

/// `protocols_verify`.
pub fn verify<L: FpBackend + PrimePrecomp, const N: usize>(
    params: &Params<N>,
    pk: &PublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
) -> bool {
    let Some(key) = PreparedPublicKey::new(params, pk) else {
        return false;
    };
    verify_inner(params, &key, sig, msg).is_some()
}

/// A public key with the work every verification under it repeats done
/// once: `E_pk` normalised and its canonical basis of
/// `E_pk[2^(CHALLENGE_BITS + 2)]` rebuilt from the hint (P25; the
/// counterpart of ECLIPSE's prepared key, so that the two verifiers are
/// compared on equal terms).
pub struct PreparedPublicKey<L: FpBackend> {
    pk: PublicKey<L>,
    curve: EcCurve<L>,
    basis: EcBasis<L>,
}

impl<L: FpBackend + PrimePrecomp> PreparedPublicKey<L> {
    /// Prepare `pk`; `None` on an invalid coefficient or hint.
    pub fn new<const N: usize>(params: &Params<N>, pk: &PublicKey<L>) -> Option<Self> {
        if !EcCurve::<L>::verify_a(&pk.curve.a) {
            return None;
        }
        debug_assert!(
            bool::from(pk.curve.c.ct_is_one()) && !pk.curve.is_a24_computed_and_normalized
        );
        let f_chall = params.challenge_bits + EXTRA_TORSION;
        let mut curve = pk.curve.clone();
        let basis = ec_curve_to_basis_2f_from_hint(&mut curve, f_chall, pk.hint_pk)?;
        Some(Self {
            pk: pk.clone(),
            curve,
            basis,
        })
    }
}

/// `protocols_verify` under a prepared key.
pub fn verify_prepared<L: FpBackend + PrimePrecomp, const N: usize>(
    params: &Params<N>,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
) -> bool {
    verify_inner(params, key, sig, msg).is_some()
}

fn verify_inner<L: FpBackend + PrimePrecomp, const N: usize>(
    params: &Params<N>,
    key: &PreparedPublicKey<L>,
    sig: &Signature<L>,
    msg: &[u8],
) -> Option<()> {
    if !check_canonical_basis_change_matrix(params, sig) {
        return None;
    }
    let mut e_aux = EcCurve::<L>::from_a(&sig.e_aux_a)?;

    // compute_challenge_verify: the 2^(CHALLENGE_BITS + 2)-isogeny with
    // kernel P + [chall_coeff] Q on the canonical basis of E_pk
    let f_chall = params.challenge_bits + EXTRA_TORSION;
    let e_pk = key.curve.clone();
    let bas_ea = &key.basis;
    let kernel = ec_ladder3pt(
        &sig.chall_coeff[..L::ORDER_WORDS],
        &bas_ea.p,
        &bas_ea.q,
        &bas_ea.pmq,
        &e_pk,
    )?;
    let mut e_chall = iso_isogeny_2chain(&EcIsogEven {
        curve: e_pk,
        kernel,
        length: f_chall,
    })?;

    // challenge_and_aux_basis_verify
    let reduced_order = params.response_bits + HD_EXTRA_TORSION;
    let mut b_chall_can =
        ec_curve_to_basis_2f_from_hint(&mut e_chall, reduced_order, sig.hint_chall)?;
    let b_aux_can = ec_curve_to_basis_2f_from_hint(&mut e_aux, reduced_order, sig.hint_aux)?;
    let m = &sig.mat_bchall_can_to_bchall;
    let tmp = b_chall_can.clone();
    let w = L::ORDER_WORDS;
    b_chall_can.p = ec_biscalar_mul_verif(
        &m[0][0][..w],
        &m[1][0][..w],
        reduced_order as usize,
        &tmp,
        &mut e_chall,
    )?;
    b_chall_can.q = ec_biscalar_mul_verif(
        &m[0][1][..w],
        &m[1][1][..w],
        reduced_order as usize,
        &tmp,
        &mut e_chall,
    )?;

    // compute_commitment_curve_verify: E_chall x E_aux -> E_com x E_aux'
    let mut e12 = ThetaCoupleCurve {
        e1: e_chall,
        e2: e_aux,
    };
    let ker = ThetaKernelCouplePoints::from_bases(&b_chall_can, &b_aux_can);
    let out = theta_chain_compute_and_eval(
        params.response_bits as u16,
        &mut e12,
        &ker,
        &[],
        ChainMode::Verify,
    )?;
    let e_com = out.codomain.e1;

    // recompute the challenge and compare
    let chk = hash_to_challenge(params, &key.pk, &e_com, msg);
    (chk == sig.chall_coeff).then_some(())
}
