//! Salted `Hsquares` for ECLIPSE, the strongly unforgeable variant of PRISM (ePrint
//! 2026/443, Section 5, with the salting of Section 6): `s = H(E_vk, msg,
//! salt)` accepted only if `s` is in `Squares_e'`, the odd `0 < s <
//! 2^(e'-1)` with `d = 2^(2e'-1) - s^2` prime. `d` is the degree of the
//! signature isogeny; `e'` is the torsion exponent of
//! ePrint 2026/2312, Section 5 (`e' = a + 1`).
//!
//! `H` is SHAKE256 with its own domain separator over `(E_vk, msg, salt)`,
//! as in [`crate::hash`]; the `e' - 2` output bits `h` give `s = 2 h + 1`
//! (Section 5: iterate `H_{e-2}` as `h -> 2 h + 1`), odd and below
//! `2^(e'-1)` by construction. Footnote 12 is why the exponent is odd:
//! `2^(2e) - s^2 = (2^e - s)(2^e + s)`. With `s` odd, `d = 7 mod 8`. No
//! transmitted counter: the signer draws salts until `s` is in
//! `Squares_e'`, the verifier recomputes `H` once.
//!
//! Membership is decided by trial division and `t` Miller-Rabin rounds on
//! `d` with uniformly random bases, `t` per level ([`MR_ROUNDS_LEVEL1`] and
//! friends). The stakes are higher than in [`crate::hash`]: a composite `d`
//! that passes gives the signature isogeny a factored degree, which is
//! exactly the malleability Section 5 removes. The counts come from
//! re-running the cost model of Cottaar, Galbraith, Maino and Trimoska
//! (ePrint 2026/906, Section 5.1, quantum factoring `CF = k^2`) for one
//! number of `k = 2e' - 1` bits with one smoothness condition
//! (`tools/mr-rounds/squares_tables.sage`, output `squares_tables.out`):
//! the bare thresholds `2^lambda` need `t = 9 / 19 / 28`; `d` is not a
//! uniformly random odd `k`-bit integer (it is `7 mod 8` and of the form
//! `2^(2e'-1) - s^2`) and the Damgård-Landrock-Pomerance bounds are stated
//! for uniform integers, so the counts here are those for a `2^32` larger
//! pseudoprime density, `2^(lambda + 32)`: `t = 18 / 28 / 38`. Details in
//! ePrint 2026/2312, Section 5.
//!
//! The verifier's default profile ([`Bases::Derived`]) takes the bases
//! not from the caller's RNG but from the digest, through a second SHAKE256
//! of a domain string, the public curve's coefficient and the `2n`-bit
//! digest ([`derived_bases`]). Two verifiers then agree on every input,
//! and in the random-oracle model each hash query hands the forger one
//! `(d, bases)` pair, so a composite `d` passes with probability at most
//! `4^-t` per query and `t = lambda / 2` rounds suffice
//! ([`MR_ROUNDS_DERIVED_LEVEL1`] and friends, the `mr_rounds_derived` of
//! the parameters). The signer is unchanged: its membership test draws
//! from its own stream.
//!
//! Everything here is variable time in `s` and `d`, which are public.

use crate::hash::{
    bit_length, probable_prime_checked, Degree, Tag, MAX_DEGREE_WORDS, MAX_TAG_BYTES,
};
use crate::rng::ShakeRng;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

/// Domain separator of `H`.
pub const DS_HASH_SQUARES: &[u8] = b"ECLIPSE-hsq-v1";
/// Domain separator of the derived Miller-Rabin bases ([`derived_bases`]).
pub const DS_DERIVED_BASES: &[u8] = b"ECLIPSE-mrb-v1";

/// Miller-Rabin rounds on `d`, level I (`e' = 193`, `d` of 385 bits).
pub const MR_ROUNDS_LEVEL1: u32 = 18;
/// Miller-Rabin rounds on `d`, level III (`e' = 257`, `d` of 513 bits).
pub const MR_ROUNDS_LEVEL3: u32 = 28;
/// Miller-Rabin rounds on `d`, level V (`e' = 321`, `d` of 641 bits).
pub const MR_ROUNDS_LEVEL5: u32 = 38;
/// Miller-Rabin rounds on `d` for the chain profile (P25: `N_sign = 2^40`,
/// `e' = 169 / 233 / 297`, `d` of 337 / 465 / 593 bits), by the same model
/// and margin as the default (ePrint 2026/2312, Section 5): a
/// shorter `d` is more often a strong pseudoprime, so the rounds go up.
pub const MR_ROUNDS_LEVEL1_CHAIN: u32 = 22;
/// Chain profile, level III.
pub const MR_ROUNDS_LEVEL3_CHAIN: u32 = 32;
/// Chain profile, level V.
pub const MR_ROUNDS_LEVEL5_CHAIN: u32 = 43;
/// Miller-Rabin rounds on `d` with derived bases ([`Bases::Derived`]),
/// level I: `t = lambda / 2`, from the bound `4^-t` per hash query that
/// holds for any `d` once the bases are a function of the digest. The same
/// count serves the chain profile, whose `lambda` is the same.
pub const MR_ROUNDS_DERIVED_LEVEL1: u32 = 64;
/// Derived bases, level III.
pub const MR_ROUNDS_DERIVED_LEVEL3: u32 = 96;
/// Derived bases, level V.
pub const MR_ROUNDS_DERIVED_LEVEL5: u32 = 128;

/// The `Hsquares` parameters of a level (ePrint 2026/2312, Section 5: `e' = a
/// + 1 = lambda + 65`, `k = 2 lambda`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashSquaresParams {
    /// `e'`, the torsion exponent (ECLIPSE: `a + 1`): `s < 2^(e'-1)`, `d = 2^(2e'-1) - s^2`.
    pub ep: u32,
    /// `k / 8`, the salt length.
    pub salt_bytes: usize,
    /// Miller-Rabin rounds `t` on `d` with bases from the caller's RNG
    /// ([`Bases::Random`]).
    pub mr_rounds: u32,
    /// Miller-Rabin rounds on `d` with bases derived from the digest
    /// ([`Bases::Derived`]): `lambda / 2`.
    pub mr_rounds_derived: u32,
    /// Bytes of the BUFF tag carried in the signature (the first `tag_bytes`
    /// of the high half of the `2n`-bit digest, `n = e' - 1`); default
    /// `lambda / 8` (P21 lever 3).
    pub tag_bytes: usize,
}

impl HashSquaresParams {
    /// Bits of `d`: exactly `2 e' - 1` for every member.
    pub const fn degree_bits(&self) -> u32 {
        2 * self.ep - 1
    }
    /// Limbs holding `s` (`e' - 1` bits).
    pub const fn s_words(&self) -> usize {
        (self.ep as usize - 1).div_ceil(64)
    }
    /// Limbs holding `d`.
    pub const fn degree_words(&self) -> usize {
        (2 * self.ep as usize - 1).div_ceil(64)
    }
    /// Bytes squeezed for the `e' - 2` hash bits.
    pub const fn hash_bytes(&self) -> usize {
        (self.ep as usize - 2).div_ceil(8)
    }
    /// Bytes of the tag: the high `n = e' - 1` bits of the digest.
    pub const fn tag_bytes(&self) -> usize {
        if self.tag_bytes < self.digest_half_bytes() {
            self.tag_bytes
        } else {
            self.digest_half_bytes()
        }
    }
    /// The same parameters with another salt length (P21 lever 2).
    pub const fn with_salt_bytes(self, salt_bytes: usize) -> Self {
        Self { salt_bytes, ..self }
    }
    /// The same parameters with another tag width (P21 lever 3).
    pub const fn with_tag_bytes(self, tag_bytes: usize) -> Self {
        Self { tag_bytes, ..self }
    }
    /// The same parameters with another round count for the derived-base
    /// profile (for measurements; the default is the level's).
    pub const fn with_mr_rounds_derived(self, mr_rounds_derived: u32) -> Self {
        Self {
            mr_rounds_derived,
            ..self
        }
    }
    /// The round count of a profile.
    pub const fn rounds(&self, bases: Bases) -> u32 {
        match bases {
            Bases::Random => self.mr_rounds,
            Bases::Derived => self.mr_rounds_derived,
        }
    }
    /// Bytes of the low half of the digest that feeds the candidate.
    pub const fn digest_half_bytes(&self) -> usize {
        (self.ep as usize - 1).div_ceil(8)
    }
}

/// Level I: `lambda = 128`.
pub const LEVEL1: HashSquaresParams = HashSquaresParams {
    ep: 193,
    salt_bytes: 32,
    mr_rounds: MR_ROUNDS_LEVEL1,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL1,
    tag_bytes: 16,
};
/// Level III: `lambda = 192`.
pub const LEVEL3: HashSquaresParams = HashSquaresParams {
    ep: 257,
    salt_bytes: 48,
    mr_rounds: MR_ROUNDS_LEVEL3,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL3,
    tag_bytes: 24,
};
/// Level V: `lambda = 256`.
pub const LEVEL5: HashSquaresParams = HashSquaresParams {
    ep: 321,
    salt_bytes: 64,
    mr_rounds: MR_ROUNDS_LEVEL5,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL5,
    tag_bytes: 32,
};

/// The chain profile, level I (P25): `e' = lambda + 41 = 169`, from the
/// digest term of the salted proof with a per-key signing bound `N_sign =
/// 2^40` in place of `2^64` (PRISM Remark 14 sanctions the smaller `a`);
/// salt and tag as the default. Opt-in; the default is unchanged.
pub const LEVEL1_CHAIN: HashSquaresParams = HashSquaresParams {
    ep: 169,
    salt_bytes: 32,
    mr_rounds: MR_ROUNDS_LEVEL1_CHAIN,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL1,
    tag_bytes: 16,
};
/// The chain profile, level III: `e' = 233`.
pub const LEVEL3_CHAIN: HashSquaresParams = HashSquaresParams {
    ep: 233,
    salt_bytes: 48,
    mr_rounds: MR_ROUNDS_LEVEL3_CHAIN,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL3,
    tag_bytes: 24,
};
/// The chain profile, level V: `e' = 297`.
pub const LEVEL5_CHAIN: HashSquaresParams = HashSquaresParams {
    ep: 297,
    salt_bytes: 64,
    mr_rounds: MR_ROUNDS_LEVEL5_CHAIN,
    mr_rounds_derived: MR_ROUNDS_DERIVED_LEVEL5,
    tag_bytes: 32,
};

/// Where the verifier's Miller-Rabin bases come from. The default is
/// [`Bases::Derived`]: the profile the paper's theorem covers and the
/// one the verifier ships; [`Bases::Random`] is the signer's screening.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Bases {
    /// From the caller's RNG, `mr_rounds` rounds (18 / 28 / 38): the
    /// signer's screening of its candidates from its own stream, and the
    /// random-bases model of the cost analysis (ePrint 2026/2312,
    /// Section 5). Not a shipped verifier profile (two verifiers may
    /// disagree on a composite `d` that is a strong pseudoprime to one's
    /// bases); the verifier offers it only under the `random-bases`
    /// feature.
    Random,
    /// Derived from the digest ([`derived_bases`]), `mr_rounds_derived`
    /// rounds (64 / 96 / 128): deterministic, the same verdict for every
    /// verifier, and `4^-t` per hash query for any `d`. The RNG argument
    /// of the verifier is not read.
    #[default]
    Derived,
}

/// The derived-base stream: `SHAKE256(DS_DERIVED_BASES || A(E_vk) ||
/// digest)`, `A(E_vk)` the public curve's coefficient as the wire encodes
/// it (the encoded key without its hint byte) and `digest` the full
/// `2n`-bit output of `H(E_vk, msg, salt)` ([`hash_to_candidate_digest`]).
/// Both parts have a fixed length at a level, so the concatenation is
/// unambiguous. The Miller-Rabin test reads the bases from this stream as
/// it reads them from an RNG: for each round, `8 * ceil(k / 64)` bytes
/// (`k` the bit length of `d`), little-endian words, the bits above `k`
/// cleared, accepted if `2 <= a <= d - 2` and squeezed again otherwise.
pub fn derived_bases(coefficient: &[u8], digest: &[u8]) -> ShakeRng {
    ShakeRng::from_parts(&[DS_DERIVED_BASES, coefficient, digest])
}

/// `H(E_vk, msg, salt)`: a `2n`-bit digest (`n = e' - 1`), whose low `n`
/// bits give the candidate `s = 2 h + 1` (`h` the low `e' - 2` bits) and
/// whose high `n` bits are the tag carried in the signature. `evk` is the
/// encoded public key.
pub fn hash_to_candidate(
    params: &HashSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
) -> (Degree, Tag) {
    let (s, tag, _digest) = hash_to_candidate_digest(params, evk, msg, salt);
    (s, tag)
}

/// [`hash_to_candidate`] returning the digest as well: its `2 *
/// digest_half_bytes()` bytes are in the front of the third value (the
/// derived-base stream absorbs them).
pub fn hash_to_candidate_digest(
    params: &HashSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
) -> (Degree, Tag, [u8; 2 * MAX_TAG_BYTES]) {
    debug_assert_eq!(salt.len(), params.salt_bytes);
    let mut h = Shake256::default();
    h.update(DS_HASH_SQUARES);
    h.update(evk);
    h.update(msg);
    h.update(salt);
    let half = params.digest_half_bytes();
    let mut digest = [0u8; 2 * MAX_TAG_BYTES];
    h.finalize_xof().read(&mut digest[..2 * half]);
    let mut tag = [0u8; MAX_TAG_BYTES];
    tag[..params.tag_bytes()].copy_from_slice(&digest[half..half + params.tag_bytes()]);
    let nb = params.hash_bytes();
    let mut bytes = [0u8; MAX_DEGREE_WORDS * 8];
    bytes[..nb].copy_from_slice(&digest[..nb]);
    // h: the low e' - 2 bits
    let hbits = params.ep as usize - 2;
    if hbits % 8 != 0 {
        bytes[nb - 1] &= (1u8 << (hbits % 8)) - 1;
    }
    let mut s = [0u64; MAX_DEGREE_WORDS];
    for (i, b) in bytes[..nb].iter().enumerate() {
        s[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    // 2 h + 1
    let mut carry = 1u64;
    for w in s.iter_mut() {
        let next = *w >> 63;
        *w = (*w << 1) | carry;
        carry = next;
    }
    (s, tag, digest)
}

/// `d = 2^(2e'-1) - s^2` for `s < 2^(e'-1)` (`s` given as `params.s_words()`
/// limbs or fewer). Out of that domain (more limbs, or `s >= 2^(e'-1)`) the
/// result is the all-zero degree, which no membership test accepts (P19 B2:
/// the checks are made in release builds too, not only as debug assertions).
pub fn squares_degree(params: &HashSquaresParams, s: &[u64]) -> Degree {
    let sw = s.len();
    if sw > params.s_words() || 2 * sw > MAX_DEGREE_WORDS || bit_length(s) >= params.ep {
        return [0u64; MAX_DEGREE_WORDS];
    }
    // s^2, schoolbook
    let mut sq = [0u64; MAX_DEGREE_WORDS];
    for i in 0..sw {
        let mut carry = 0u64;
        for j in 0..sw {
            let p = sq[i + j] as u128 + (s[i] as u128) * (s[j] as u128) + carry as u128;
            sq[i + j] = p as u64;
            carry = (p >> 64) as u64;
        }
        sq[i + sw] = carry;
    }
    // 2^(2e'-1) - s^2
    let top = 2 * params.ep as usize - 1;
    let mut d = [0u64; MAX_DEGREE_WORDS];
    d[top / 64] = 1u64 << (top % 64);
    let mut borrow = 0u64;
    for i in 0..MAX_DEGREE_WORDS {
        let (t1, b1) = d[i].overflowing_sub(sq[i]);
        let (t2, b2) = t1.overflowing_sub(borrow);
        d[i] = t2;
        borrow = (b1 | b2) as u64;
    }
    debug_assert_eq!(borrow, 0, "s^2 < 2^(2e'-1)");
    d
}

/// `s` is in `Squares_e'`: odd, `0 < s < 2^(e'-1)`, and `d = 2^(2e'-1) -
/// s^2` a probable prime after `params.mr_rounds` Miller-Rabin rounds with
/// bases from `rng`. `false` also on randomness failure.
pub fn is_in_squares(s: &[u64], params: &HashSquaresParams, rng: &mut impl Rng) -> bool {
    is_in_squares_checked(s, params, params.mr_rounds, rng).is_some_and(|(ok, _)| ok)
}

/// [`is_in_squares`] with the round count given: `rounds` Miller-Rabin
/// rounds with bases from `rng`, which for the derived-base profile is the
/// stream of [`derived_bases`].
pub fn is_in_squares_with(
    s: &[u64],
    params: &HashSquaresParams,
    rounds: u32,
    rng: &mut impl Rng,
) -> bool {
    is_in_squares_checked(s, params, rounds, rng).is_some_and(|(ok, _)| ok)
}

/// [`is_in_squares`] returning `d` as well, with randomness failure as
/// `None`.
fn is_in_squares_checked(
    s: &[u64],
    params: &HashSquaresParams,
    rounds: u32,
    rng: &mut impl Rng,
) -> Option<(bool, Degree)> {
    let bits = bit_length(s);
    if bits == 0 || bits >= params.ep || s[0] & 1 == 0 || s.len() > MAX_DEGREE_WORDS / 2 {
        return Some((false, [0u64; MAX_DEGREE_WORDS]));
    }
    let sw = params.s_words().min(s.len());
    let d = squares_degree(params, &s[..sw]);
    let ok = probable_prime_checked(&d[..params.degree_words()], rounds, rng)?;
    Some((ok, d))
}

/// The verifier's side: `s = H(E_vk, msg, salt)`, `d` and the tag if `s`
/// is in `Squares_e'`, else `None`. The caller compares the tag with the
/// signature's before anything else. Bases from `rng`, `params.mr_rounds`
/// rounds ([`Bases::Random`]).
pub fn hash_to_squares(
    params: &HashSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
    rng: &mut impl Rng,
) -> Option<(Degree, Degree, Tag)> {
    hash_to_squares_with(params, &[], evk, msg, salt, Bases::Random, rng)
}

/// [`hash_to_squares`] under either profile: with [`Bases::Derived`] the
/// bases come from [`derived_bases`]`(coefficient, digest)` and `rng` is
/// not read; `coefficient` is the public curve's coefficient as the wire
/// encodes it (unused under [`Bases::Random`]).
pub fn hash_to_squares_with(
    params: &HashSquaresParams,
    coefficient: &[u8],
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
    bases: Bases,
    rng: &mut impl Rng,
) -> Option<(Degree, Degree, Tag)> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let (s, tag, digest) = hash_to_candidate_digest(params, evk, msg, salt);
    let sw = params.s_words();
    let (ok, d) = match bases {
        Bases::Random => is_in_squares_checked(&s[..sw], params, params.mr_rounds, rng)?,
        Bases::Derived => {
            let mut stream = derived_bases(coefficient, &digest[..2 * params.digest_half_bytes()]);
            is_in_squares_checked(&s[..sw], params, params.mr_rounds_derived, &mut stream)?
        }
    };
    ok.then_some((s, d, tag))
}

/// The signer's side: draw salts from `rng` until `H(E_vk, msg, salt)` is
/// in `Squares_e'`: `params.mr_rounds` screening rounds with bases from
/// the same stream, then, on the candidate they accept, the verifier's own
/// derived-base test ([`hash_to_squares_with`] under [`Bases::Derived`]:
/// `params.mr_rounds_derived` rounds, bases from the digest, nothing read
/// from the stream), the candidate rejected and a fresh salt drawn if that
/// test fails. Returns `(s, d, tag, candidates tried)`; the accepted salt
/// is left in `salt`. `None` on randomness failure or a `salt` buffer of
/// another length than `params.salt_bytes`. `evk` is the encoded public
/// key, whose coefficient (the key without its hint byte) seeds the
/// derived bases as in the verifier.
pub fn sample_salt_and_squares(
    params: &HashSquaresParams,
    evk: &[u8],
    msg: &[u8],
    salt: &mut [u8],
    rng: &mut impl Rng,
) -> Option<(Degree, Degree, Tag, u32)> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let coefficient = &evk[..evk.len().saturating_sub(1)];
    let mut attempts = 0u32;
    loop {
        if !rng.fill(salt) {
            return None;
        }
        attempts += 1;
        let (s, tag) = hash_to_candidate(params, evk, msg, salt);
        let (ok, d) = is_in_squares_checked(&s[..params.s_words()], params, params.mr_rounds, rng)?;
        if !ok {
            continue;
        }
        // the verifier's derived-base test on the screened candidate (B')
        if hash_to_squares_with(params, coefficient, evk, msg, salt, Bases::Derived, rng).is_some()
        {
            return Some((s, d, tag, attempts));
        }
    }
}

use crate::rng::Rng;
