//! The salted hash to two squares of the dimension-4 variant: `(a1, a2) =
//! H(E_vk, msg, salt)`, accepted only if `q = 2^e - a1^2 - a2^2` is prime.
//! `q` is the degree of the signature isogeny; the verifier embeds it in a
//! chain of `e` steps in dimension 4 with the two squares it has just
//! recomputed.
//!
//! `H` is SHAKE256 with its own domain separator over `(E_vk, msg, salt)`,
//! as [`crate::hsquares`]. Its output is three fields: `n = e/2 - 1` bits
//! for each square, rounded up to bytes, and the tag. With `h1` the low
//! `n - 1` bits of the first field and `h2` the low `n - 2` bits of the
//! second,
//!
//! ```text
//! a1 = 2 h1 + 1        odd,        0 < a1 < 2^(e/2 - 1)
//! a2 = 4 h2 + 2        2 mod 4,    0 < a2 < 2^(e/2 - 1)
//! ```
//!
//! `a2` is forced to `2 mod 4` and not merely even: the first steps of the
//! dimension-4 chain depend on `m = v_2(a2)` (its gluing takes `m + 1`
//! steps and the plain chain `e/2 - m - 1`), so the rule fixes `m = 1` and
//! every signature has the same chain. With `a1` odd and `a2 = 2 mod 4`,
//! `q = 3 mod 8`. The sum `a1^2 + a2^2` is not asked to be prime, and the
//! two squares may share a factor.
//!
//! Membership is decided as in [`crate::hsquares`]: trial division and
//! Miller-Rabin on `q`, with bases from the signer's stream for its
//! screening and derived from the digest for the verdict (`lambda / 2`
//! rounds, `4^-t` per hash query for any `q`). The screening counts are those of the level's `Hsquares`; they
//! were derived for a degree twice as long and are not re-derived here,
//! which changes how often the signer draws a new salt and nothing the
//! verifier accepts.
//!
//! Everything here is variable time in `(a1, a2)` and `q`, which are
//! public.

use crate::hash::{
    bit_length, probable_prime_checked, Degree, Tag, MAX_DEGREE_WORDS, MAX_TAG_BYTES,
};
use crate::hsquares::Bases;
use crate::rng::{Rng, ShakeRng};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

/// Domain separator of `H`.
pub const DS_HASH_TWO_SQUARES: &[u8] = b"ECLIPSE-hs2-v1";
/// Domain separator of the derived Miller-Rabin bases.
pub const DS_DERIVED_BASES_TWO_SQUARES: &[u8] = b"ECLIPSE-mr2-v1";

/// The largest digest: two fields of 20 bytes and a 32-byte tag.
pub const MAX_DIGEST_BYTES: usize = 2 * 20 + 32;

/// The parameters of the hash at a level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoSquaresParams {
    /// `e`, even: `q = 2^e - a1^2 - a2^2`, the length of the chain.
    pub e: u32,
    /// The salt length in bytes.
    pub salt_bytes: usize,
    /// Miller-Rabin rounds on `q` with bases from the caller's stream (the
    /// signer's screening).
    pub mr_rounds: u32,
    /// Miller-Rabin rounds on `q` with bases derived from the digest:
    /// `lambda / 2`.
    pub mr_rounds_derived: u32,
    /// Bytes of the tag carried in the signature: `lambda / 8`.
    pub tag_bytes: usize,
}

impl TwoSquaresParams {
    /// `e / 2`: each square is below `2^(e/2 - 1)`.
    pub const fn half(&self) -> u32 {
        self.e / 2
    }
    /// Limbs holding one square root.
    pub const fn square_words(&self) -> usize {
        (self.half() as usize - 1).div_ceil(64)
    }
    /// Limbs holding `q`.
    pub const fn degree_words(&self) -> usize {
        (self.e as usize).div_ceil(64)
    }
    /// Bytes of one square's field of the digest: `ceil((e/2 - 1) / 8)`.
    pub const fn field_bytes(&self) -> usize {
        (self.half() as usize - 1).div_ceil(8)
    }
    /// Bytes of the digest: two fields and the tag.
    pub const fn digest_bytes(&self) -> usize {
        2 * self.field_bytes() + self.tag_bytes
    }
    /// The round count of a profile.
    pub const fn rounds(&self, bases: Bases) -> u32 {
        match bases {
            Bases::Random => self.mr_rounds,
            Bases::Derived => self.mr_rounds_derived,
        }
    }
}

/// Level I: `e = 194`.
pub const LEVEL1: TwoSquaresParams = TwoSquaresParams {
    e: 194,
    salt_bytes: 32,
    mr_rounds: crate::hsquares::MR_ROUNDS_LEVEL1,
    mr_rounds_derived: crate::hsquares::MR_ROUNDS_DERIVED_LEVEL1,
    tag_bytes: 16,
};
/// Level III: `e = 258`.
pub const LEVEL3: TwoSquaresParams = TwoSquaresParams {
    e: 258,
    salt_bytes: 48,
    mr_rounds: crate::hsquares::MR_ROUNDS_LEVEL3,
    mr_rounds_derived: crate::hsquares::MR_ROUNDS_DERIVED_LEVEL3,
    tag_bytes: 24,
};
/// Level V: `e = 322`.
pub const LEVEL5: TwoSquaresParams = TwoSquaresParams {
    e: 322,
    salt_bytes: 64,
    mr_rounds: crate::hsquares::MR_ROUNDS_LEVEL5,
    mr_rounds_derived: crate::hsquares::MR_ROUNDS_DERIVED_LEVEL5,
    tag_bytes: 32,
};

/// An accepted hash output: the two square roots, `q` and the tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoSquares {
    /// `a1`, odd.
    pub a1: Degree,
    /// `a2`, `2 mod 4`.
    pub a2: Degree,
    /// `q = 2^e - a1^2 - a2^2`.
    pub q: Degree,
    /// The tag.
    pub tag: Tag,
}

/// The low `bits` bits of `field` as limbs.
fn low_bits(field: &[u8], bits: usize) -> Degree {
    let mut x = [0u64; MAX_DEGREE_WORDS];
    for (i, b) in field.iter().enumerate() {
        if 8 * i >= bits {
            break;
        }
        let mut b = *b;
        if bits - 8 * i < 8 {
            b &= (1u8 << (bits - 8 * i)) - 1;
        }
        x[i / 8] |= (b as u64) << (8 * (i % 8));
    }
    x
}

/// `x << k` for `k` below 64, the bits shifted out of the top limb lost
/// (the callers' values have room).
fn shl_small(x: &mut Degree, k: u32) {
    let mut carry = 0u64;
    for w in x.iter_mut() {
        let next = *w >> (64 - k);
        *w = (*w << k) | carry;
        carry = next;
    }
}

/// `H(E_vk, msg, salt)`: the two candidates `(a1, a2)`, the tag and the
/// digest (its `digest_bytes()` bytes in the front of the last value; the
/// derived-base stream absorbs them). `evk` is the encoded public key.
pub fn hash_to_candidates(
    params: &TwoSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
) -> (Degree, Degree, Tag, [u8; MAX_DIGEST_BYTES]) {
    debug_assert_eq!(salt.len(), params.salt_bytes);
    let mut h = Shake256::default();
    h.update(DS_HASH_TWO_SQUARES);
    h.update(evk);
    h.update(msg);
    h.update(salt);
    let fb = params.field_bytes();
    let mut digest = [0u8; MAX_DIGEST_BYTES];
    h.finalize_xof().read(&mut digest[..params.digest_bytes()]);
    let n = params.half() as usize - 1;
    // a1 = 2 h1 + 1, h1 of n - 1 bits
    let mut a1 = low_bits(&digest[..fb], n - 1);
    shl_small(&mut a1, 1);
    a1[0] |= 1;
    // a2 = 4 h2 + 2, h2 of n - 2 bits
    let mut a2 = low_bits(&digest[fb..2 * fb], n - 2);
    shl_small(&mut a2, 2);
    a2[0] |= 2;
    let mut tag = [0u8; MAX_TAG_BYTES];
    tag[..params.tag_bytes].copy_from_slice(&digest[2 * fb..2 * fb + params.tag_bytes]);
    (a1, a2, tag, digest)
}

/// `acc -= x^2`, for `x` of `sw` limbs; the final borrow.
fn sub_square(acc: &mut Degree, x: &[u64]) -> u64 {
    let sw = x.len();
    let mut sq = [0u64; MAX_DEGREE_WORDS];
    for i in 0..sw {
        let mut carry = 0u64;
        for j in 0..sw {
            let p = sq[i + j] as u128 + (x[i] as u128) * (x[j] as u128) + carry as u128;
            sq[i + j] = p as u64;
            carry = (p >> 64) as u64;
        }
        sq[i + sw] = carry;
    }
    let mut borrow = 0u64;
    for (a, s) in acc.iter_mut().zip(sq.iter()) {
        let (t1, b1) = a.overflowing_sub(*s);
        let (t2, b2) = t1.overflowing_sub(borrow);
        *a = t2;
        borrow = (b1 | b2) as u64;
    }
    borrow
}

/// `q = 2^e - a1^2 - a2^2` for `a1, a2 < 2^(e/2 - 1)`. Out of that domain
/// the result is the all-zero degree, which no membership test accepts.
pub fn two_squares_degree(params: &TwoSquaresParams, a1: &[u64], a2: &[u64]) -> Degree {
    let zero = [0u64; MAX_DEGREE_WORDS];
    let sw = params.square_words();
    let fits =
        |x: &[u64]| x.len() >= sw && bit_length(x) < params.half() && 2 * sw < MAX_DEGREE_WORDS;
    if !fits(a1) || !fits(a2) {
        return zero;
    }
    let top = params.e as usize;
    let mut q = zero;
    q[top / 64] = 1u64 << (top % 64);
    let b1 = sub_square(&mut q, &a1[..sw]);
    let b2 = sub_square(&mut q, &a2[..sw]);
    debug_assert_eq!(b1 | b2, 0, "a1^2 + a2^2 < 2^(e-1)");
    q
}

/// The rule on the pair, without the primality of `q`: `a1` odd, `a2 = 2
/// mod 4`, both positive and below `2^(e/2 - 1)`.
pub fn pair_in_range(params: &TwoSquaresParams, a1: &[u64], a2: &[u64]) -> bool {
    let half = params.half();
    let (b1, b2) = (bit_length(a1), bit_length(a2));
    b1 != 0 && b1 < half && b2 != 0 && b2 < half && a1[0] & 1 == 1 && a2[0] & 3 == 2
}

/// Membership of a pair: the rule of [`pair_in_range`] and `q` a probable
/// prime after `rounds` Miller-Rabin rounds with bases from `rng`. `q` as
/// well; `None` on randomness failure.
fn is_member_checked(
    params: &TwoSquaresParams,
    a1: &[u64],
    a2: &[u64],
    rounds: u32,
    rng: &mut impl Rng,
) -> Option<(bool, Degree)> {
    if !pair_in_range(params, a1, a2) {
        return Some((false, [0u64; MAX_DEGREE_WORDS]));
    }
    let q = two_squares_degree(params, a1, a2);
    let ok = probable_prime_checked(&q[..params.degree_words()], rounds, rng)?;
    Some((ok, q))
}

/// The derived-base stream: `SHAKE256(DS || A(E_vk) || digest)`, read by
/// the Miller-Rabin test as [`crate::hsquares::derived_bases`] is.
pub fn derived_bases(coefficient: &[u8], digest: &[u8]) -> ShakeRng {
    ShakeRng::from_parts(&[DS_DERIVED_BASES_TWO_SQUARES, coefficient, digest])
}

/// The verifier's side: `(a1, a2) = H(E_vk, msg, salt)`, with `q` and the
/// tag, if `q` is prime after `params.mr_rounds_derived` Miller-Rabin
/// rounds with the bases derived from `(coefficient, digest)`; else
/// `None`. `coefficient` is the public curve's coefficient as the wire
/// encodes it. Deterministic: every verifier gives the same verdict.
pub fn hash_to_two_squares(
    params: &TwoSquaresParams,
    coefficient: &[u8],
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
) -> Option<TwoSquares> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let (a1, a2, tag, digest) = hash_to_candidates(params, evk, msg, salt);
    let sw = params.square_words();
    let mut stream = derived_bases(coefficient, &digest[..params.digest_bytes()]);
    let (ok, q) = is_member_checked(
        params,
        &a1[..sw],
        &a2[..sw],
        params.mr_rounds_derived,
        &mut stream,
    )?;
    ok.then_some(TwoSquares { a1, a2, q, tag })
}

/// The signer's side: draw salts from `rng` until `H(E_vk, msg, salt)` is
/// accepted, by `params.mr_rounds` screening rounds with bases from the
/// same stream and then the verifier's own derived-base test. Returns the
/// accepted output and the number of candidates tried; the salt is left in
/// `salt`. `None` on randomness failure or a `salt` buffer of another
/// length.
pub fn sample_salt_and_two_squares(
    params: &TwoSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &mut [u8],
    rng: &mut impl Rng,
) -> Option<(TwoSquares, u32)> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let coefficient = &evk[..evk.len().saturating_sub(1)];
    let sw = params.square_words();
    let mut attempts = 0u32;
    loop {
        if !rng.fill(salt) {
            return None;
        }
        attempts += 1;
        let (a1, a2, _tag, _digest) = hash_to_candidates(params, evk, msg, salt);
        let (ok, _q) = is_member_checked(params, &a1[..sw], &a2[..sw], params.mr_rounds, rng)?;
        if !ok {
            continue;
        }
        if let Some(out) = hash_to_two_squares(params, coefficient, evk, msg, salt) {
            return Some((out, attempts));
        }
    }
}
