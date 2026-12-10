//! Salted hash-to-prime (PRISM, ePrint 2026/443, Section 3.1 and Figure 8):
//! `q = H(E_vk, msg, salt)` accepted only if `q` is in `Primes_a`, the set
//! of primes with exactly `a` bits, `2^(a-1) < q < 2^a`.
//!
//! `H` is SHAKE256 with a domain separator over `(E_vk, msg, salt)` in that
//! order (`E_vk` and the salt have fixed lengths per level, the message is
//! in the middle, so the concatenation is unambiguous). Following the
//! paper's construction the `a - 2` output bits `h` give the candidate
//! `2^(a-1) + 2 h + 1`: exactly `a` bits and odd by construction, so the
//! rejection loop only spends primality tests. There is no transmitted
//! counter (Remark 6): the signer draws salts until the candidate is prime,
//! the verifier recomputes `H` once. No "increment to the next prime"
//! (Remark 5).
//!
//! Membership in `Primes_a` is decided by trial division and then `t`
//! Miller-Rabin rounds with uniformly random bases, `t` a security
//! parameter per level ([`MR_ROUNDS_LEVEL1`] and friends): Cottaar,
//! Galbraith, Maino and Trimoska, "An analysis of a weakened version of
//! PRISM" (ePrint 2026/906, IACR CiC 3(2)), Section 5.1 and Table 4
//! (quantum-factoring cost model): a composite `q` surviving `t` rounds
//! with `q` and `2^a - q` both smooth lets a forger compute the degree
//! `q (2^a - q)` isogeny as a smooth chain without the endomorphism ring,
//! and the salt makes rerandomising the hash free. Fixed bases are ruled
//! out by the same analysis. PRISM_v2's 20 rounds at every level are below
//! the recommendation and are not copied.
//!
//! Deterministic signing (Remark 8): the salt and all later signing
//! randomness come from `SHAKE256(sk || msg)` ([`signing_rng_deterministic`]),
//! the RFC 6979 pattern; a randomized mode ([`signing_rng_randomized`])
//! seeds the same stream from fresh entropy. The verifier accepts any salt,
//! so the mode is the signer's choice.
//!
//! Everything here is variable time in `q`, which is public.

// the limb loops index several arrays at once; iterators would obscure them
#![allow(clippy::needless_range_loop)]

use crate::rng::{Rng, ShakeRng};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

/// Limbs of a candidate prime: enough for ECLIPSE's `2 e' - 1 =
/// 641`-bit degrees ([`crate::hsquares`]) with a limb to spare, so the
/// membership tests can also be asked about slightly longer inputs.
pub const MAX_DEGREE_WORDS: usize = 11;

/// A candidate or accepted prime, little-endian limbs.
pub type Degree = [u64; MAX_DEGREE_WORDS];

/// Wire-format version: 3 since P21 (three transmitted coefficients, the
/// fourth recovered by pairing, `lambda`-bit tag); 2 was the BUFF message
/// binding (P19 D1) with four coefficients and an `n`-bit tag, 1 had no
/// tag (domain separators `-v1`). Only the current version is accepted.
pub const WIRE_FORMAT_VERSION: u8 = 3;

/// Domain separator of `H` (v2: the digest is `2n` bits, the low `n` bits
/// give the candidate and the high `n` bits the tag carried in the
/// signature, the BUFF message binding of SQIsign's spec 8.4.1).
pub const DS_HASH_TO_PRIME: &[u8] = b"PRISM-h2p-v2";

/// Largest tag of any level (`n / 8` bytes, `n = a`).
pub const MAX_TAG_BYTES: usize = 40;

/// The high `n` bits of the `2n`-bit digest, carried in the signature and
/// recomputed by the verifier: with them a signature binds its message
/// with `n` bits of collision resistance (message-bound signatures), where
/// the prime alone gives `a / 2` (paper Remark 13).
pub type Tag = [u8; MAX_TAG_BYTES];
/// Domain separator of the deterministic signing stream.
pub const DS_SIGNING_DETERMINISTIC: &[u8] = b"ECLIPSE-det-v1";
/// Domain separator of the randomized signing stream.
pub const DS_SIGNING_RANDOMIZED: &[u8] = b"ECLIPSE-rnd-v1";

/// Miller-Rabin rounds, level I (`a = 192`): ePrint 2026/906 Table 4.
pub const MR_ROUNDS_LEVEL1: u32 = 22;
/// Miller-Rabin rounds, level III (`a = 256`): ePrint 2026/906 Table 4.
pub const MR_ROUNDS_LEVEL3: u32 = 39;
/// Miller-Rabin rounds, level V (`a = 320`): ePrint 2026/906 Table 4.
pub const MR_ROUNDS_LEVEL5: u32 = 55;

/// The hash-to-prime parameters of a level (paper Section 6.1: `n = a =
/// lambda + 64` for `N_sign = 2^64`, `k = 2 lambda`; independent of `p`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashToPrimeParams {
    /// `a`, the exact bit length of the prime (and `n`, the hash length).
    pub a: u32,
    /// `k / 8`, the salt length.
    pub salt_bytes: usize,
    /// Miller-Rabin rounds `t`.
    pub mr_rounds: u32,
    /// Bytes of the BUFF tag carried in the signature: the first `tag_bytes`
    /// of the high half of the `2n`-bit digest, at most `ceil(n/8)`. Default
    /// `lambda / 8` (P21 lever 3: message-bound signatures at `(n + 8
    /// tag_bytes) / 2 >= lambda` bits, the SQIsign spec 8.4.1 argument).
    pub tag_bytes: usize,
}

impl HashToPrimeParams {
    /// Limbs holding an `a`-bit value.
    pub const fn words(&self) -> usize {
        (self.a as usize).div_ceil(64)
    }
    /// Bytes squeezed for the `a - 2` hash bits.
    pub const fn hash_bytes(&self) -> usize {
        (self.a as usize - 2).div_ceil(8)
    }
    /// Bytes of the tag carried in the signature (`tag_bytes`, at most the
    /// high half of the digest).
    pub const fn tag_bytes(&self) -> usize {
        if self.tag_bytes < self.digest_half_bytes() {
            self.tag_bytes
        } else {
            self.digest_half_bytes()
        }
    }
    /// Bytes of the low half of the digest that feeds the candidate.
    pub const fn digest_half_bytes(&self) -> usize {
        (self.a as usize).div_ceil(8)
    }
    /// The same parameters with another salt length (P21 lever 2; the
    /// Theorem 2 bound with the measured density is 25 / 33 / 41 bytes).
    pub const fn with_salt_bytes(self, salt_bytes: usize) -> Self {
        Self { salt_bytes, ..self }
    }
    /// The same parameters with another tag width (P21 lever 3; `n / 8` =
    /// 24 / 32 / 40 bytes gives `n`-bit message binding).
    pub const fn with_tag_bytes(self, tag_bytes: usize) -> Self {
        Self { tag_bytes, ..self }
    }
}

/// Level I: `lambda = 128`.
pub const LEVEL1: HashToPrimeParams = HashToPrimeParams {
    a: 192,
    salt_bytes: 32,
    mr_rounds: MR_ROUNDS_LEVEL1,
    tag_bytes: 16,
};
/// Level III: `lambda = 192`.
pub const LEVEL3: HashToPrimeParams = HashToPrimeParams {
    a: 256,
    salt_bytes: 48,
    mr_rounds: MR_ROUNDS_LEVEL3,
    tag_bytes: 24,
};
/// Level V: `lambda = 256`.
pub const LEVEL5: HashToPrimeParams = HashToPrimeParams {
    a: 320,
    salt_bytes: 64,
    mr_rounds: MR_ROUNDS_LEVEL5,
    tag_bytes: 32,
};

/// Largest salt of any level.
pub const MAX_SALT_BYTES: usize = 64;

/// `H(E_vk, msg, salt)`: a `2n`-bit digest (`n = a`), whose low `n` bits
/// give the candidate `2^(a-1) + 2 h + 1` (`h` the low `a - 2` bits) and
/// whose high `n` bits are the tag. `evk` is the encoded public key.
pub fn hash_to_candidate(
    params: &HashToPrimeParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
) -> (Degree, Tag) {
    debug_assert_eq!(salt.len(), params.salt_bytes);
    let mut h = Shake256::default();
    h.update(DS_HASH_TO_PRIME);
    h.update(evk);
    h.update(msg);
    h.update(salt);
    let half = params.digest_half_bytes();
    let mut digest = [0u8; 2 * MAX_TAG_BYTES];
    h.finalize_xof().read(&mut digest[..2 * half]);
    let mut tag = [0u8; MAX_TAG_BYTES];
    tag[..params.tag_bytes()].copy_from_slice(&digest[half..half + params.tag_bytes()]);
    // h: the low a - 2 bits of the low half
    let nb = params.hash_bytes();
    let mut bytes = [0u8; MAX_DEGREE_WORDS * 8];
    bytes[..nb].copy_from_slice(&digest[..nb]);
    let hbits = params.a as usize - 2;
    if hbits % 8 != 0 {
        bytes[nb - 1] &= (1u8 << (hbits % 8)) - 1;
    }
    let mut q = [0u64; MAX_DEGREE_WORDS];
    for (i, b) in bytes[..nb].iter().enumerate() {
        q[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    // 2 h + 1
    let mut carry = 1u64;
    for w in q.iter_mut() {
        let next = *w >> 63;
        *w = (*w << 1) | carry;
        carry = next;
    }
    // + 2^(a - 1)
    let top = params.a as usize - 1;
    q[top / 64] |= 1u64 << (top % 64);
    (q, tag)
}

/// Bit length of `x`.
pub fn bit_length(x: &[u64]) -> u32 {
    for i in (0..x.len()).rev() {
        if x[i] != 0 {
            return 64 * i as u32 + 64 - x[i].leading_zeros();
        }
    }
    0
}

/// `x` is in `Primes_a`: exactly `a` bits and a probable prime after
/// `params.mr_rounds` Miller-Rabin rounds with bases drawn from `rng`.
/// `false` also on randomness failure.
pub fn is_in_primes_a(x: &[u64], params: &HashToPrimeParams, rng: &mut impl Rng) -> bool {
    bit_length(x) == params.a && probable_prime(x, params.mr_rounds, rng)
}

/// The verifier's side of Figure 8: `q = H(E_vk, msg, salt)` with its tag
/// if `q` is in `Primes_a`, else `None`. The caller compares the tag with
/// the signature's before anything else.
pub fn hash_to_prime(
    params: &HashToPrimeParams,
    evk: &[u8],
    msg: &[u8],
    salt: &[u8],
    rng: &mut impl Rng,
) -> Option<(Degree, Tag)> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let (q, tag) = hash_to_candidate(params, evk, msg, salt);
    is_in_primes_a(&q[..params.words()], params, rng).then_some((q, tag))
}

/// The signer's side of Figure 8: draw salts from `rng` until
/// `H(E_vk, msg, salt)` is in `Primes_a` (Miller-Rabin bases come from
/// the same stream). Returns the prime, its tag and the number of
/// candidates tried; the accepted salt is left in `salt`. `None` on
/// randomness failure or a `salt` buffer of another length than
/// `params.salt_bytes`.
pub fn sample_salt_and_prime(
    params: &HashToPrimeParams,
    evk: &[u8],
    msg: &[u8],
    salt: &mut [u8],
    rng: &mut impl Rng,
) -> Option<(Degree, Tag, u32)> {
    if salt.len() != params.salt_bytes {
        return None;
    }
    let mut attempts = 0u32;
    loop {
        if !rng.fill(salt) {
            return None;
        }
        attempts += 1;
        let (q, tag) = hash_to_candidate(params, evk, msg, salt);
        if !probable_prime_checked(&q[..params.words()], params.mr_rounds, rng)? {
            continue;
        }
        return Some((q, tag, attempts));
    }
}

/// Constant-time comparison of a signature's tag with the recomputed one
/// over the level's `tag_bytes`.
pub fn tag_matches(params_tag_bytes: usize, a: &Tag, b: &Tag) -> bool {
    let mut acc = 0u8;
    for i in 0..params_tag_bytes {
        acc |= a[i] ^ b[i];
    }
    bool::from(subtle::Choice::from((acc == 0) as u8))
}

/// Deterministic signing stream: `SHAKE256(ds || sk || msg)`, so a
/// (secret key, message) pair always gives the same salt and the same
/// later randomness. `sk` is the encoded secret key (fixed length).
pub fn signing_rng_deterministic(sk: &[u8], msg: &[u8]) -> ShakeRng {
    ShakeRng::from_parts(&[DS_SIGNING_DETERMINISTIC, sk, msg])
}

/// Randomized signing stream: 48 bytes of `entropy` expanded by SHAKE256.
/// `None` on entropy failure.
pub fn signing_rng_randomized(entropy: &mut impl Rng) -> Option<ShakeRng> {
    let mut seed = [0u8; 48];
    entropy
        .fill(&mut seed)
        .then(|| ShakeRng::from_parts(&[DS_SIGNING_RANDOMIZED, &seed]))
}

/// Trial division then `rounds` Miller-Rabin rounds with uniform random
/// bases in `[2, n - 2]`. `n` is `x.len()` limbs, at most
/// [`MAX_DEGREE_WORDS`]; `false` on randomness failure.
pub fn probable_prime(x: &[u64], rounds: u32, rng: &mut impl Rng) -> bool {
    probable_prime_checked(x, rounds, rng).unwrap_or(false)
}

/// [`probable_prime`], with randomness failure as `None`.
pub(crate) fn probable_prime_checked(x: &[u64], rounds: u32, rng: &mut impl Rng) -> Option<bool> {
    let nw = x.len();
    if !(1..=MAX_DEGREE_WORDS).contains(&nw) {
        // out of the fixed-precision domain: not a member (P19 B2)
        return Some(false);
    }
    let bits = bit_length(x);
    if bits <= 64 {
        return Some(small_is_prime(x[0]));
    }
    if x[0] & 1 == 0 {
        return Some(false);
    }
    // trial division by the odd numbers below 2^10 (composite divisors
    // are redundant but harmless)
    let mut d = 3u64;
    while d < 1024 {
        if mod_small(x, d) == 0 {
            return Some(false);
        }
        d += 2;
    }
    let m = Mont::new(x);
    // n - 1 = 2^s d
    let mut nm1 = [0u64; MAX_DEGREE_WORDS];
    nm1[..nw].copy_from_slice(x);
    nm1[0] -= 1; // x is odd, no borrow
    let s = trailing_zeros(&nm1[..nw]);
    let mut dd = nm1;
    shr(&mut dd[..nw], s);
    let dbits = bit_length(&dd[..nw]);
    let minus_one = m.sub_mod(&[0u64; MAX_DEGREE_WORDS], &m.one);
    for _ in 0..rounds {
        let base = m.random_base(&nm1, rng)?;
        let mut y = m.pow(&m.to_mont(&base), &dd, dbits);
        if m.eq(&y, &m.one) || m.eq(&y, &minus_one) {
            continue;
        }
        let mut witness = true;
        for _ in 1..s {
            y = m.mul(&y, &y);
            if m.eq(&y, &minus_one) {
                witness = false;
                break;
            }
            if m.eq(&y, &m.one) {
                return Some(false);
            }
        }
        if witness {
            return Some(false);
        }
    }
    Some(true)
}

fn small_is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n < 4 {
        return true;
    }
    if n % 2 == 0 {
        return false;
    }
    let mut d = 3u64;
    while d.saturating_mul(d) <= n {
        if n % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

fn mod_small(x: &[u64], d: u64) -> u64 {
    let mut r = 0u128;
    for w in x.iter().rev() {
        r = ((r << 64) | *w as u128) % d as u128;
    }
    r as u64
}

fn trailing_zeros(x: &[u64]) -> u32 {
    let mut t = 0u32;
    for w in x {
        if *w == 0 {
            t += 64;
        } else {
            return t + w.trailing_zeros();
        }
    }
    t
}

fn shr(x: &mut [u64], s: u32) {
    let words = (s / 64) as usize;
    let bits = s % 64;
    let n = x.len();
    for i in 0..n {
        let src = i + words;
        let lo = if src < n { x[src] } else { 0 };
        let hi = if src + 1 < n { x[src + 1] } else { 0 };
        x[i] = if bits == 0 {
            lo
        } else {
            (lo >> bits) | (hi << (64 - bits))
        };
    }
}

/// Montgomery arithmetic modulo an odd `n` of `nw` limbs.
///
/// The multiplication is CIOS; on x86-64 with BMI2 and ADX, for 6 to 11
/// words and a modulus below `2^(64 nw - 2)` (every degree of both chain
/// profiles: `2e' - 1 = 1` or `17 mod 64`), it runs the generated assembly
/// kernel of `mont_asm`; otherwise the portable routine, monomorphised on
/// the word count so that its loops unroll (P26 item 7).
struct Mont {
    n: [u64; MAX_DEGREE_WORDS],
    nw: usize,
    /// `-n^-1 mod 2^64`
    ninv: u64,
    /// `R mod n`, `R = 2^(64 nw)`
    one: [u64; MAX_DEGREE_WORDS],
    /// `R^2 mod n`
    r2: [u64; MAX_DEGREE_WORDS],
    /// `n` followed by `ninv`, the assembly kernel's operand.
    #[cfg(target_arch = "x86_64")]
    nn: [u64; MAX_DEGREE_WORDS + 1],
    /// Whether the assembly kernel applies (CPU, word count, bound).
    #[cfg(target_arch = "x86_64")]
    asm: bool,
}

impl Mont {
    fn new(x: &[u64]) -> Self {
        let nw = x.len();
        let mut n = [0u64; MAX_DEGREE_WORDS];
        n[..nw].copy_from_slice(x);
        // Newton iteration for n^-1 mod 2^64
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(n[0].wrapping_mul(inv)));
        }
        let ninv = inv.wrapping_neg();
        #[cfg(target_arch = "x86_64")]
        let nn = {
            let mut nn = [0u64; MAX_DEGREE_WORDS + 1];
            nn[..nw].copy_from_slice(x);
            nn[nw] = ninv;
            nn
        };
        let mut m = Self {
            n,
            nw,
            ninv,
            one: [0; MAX_DEGREE_WORDS],
            r2: [0; MAX_DEGREE_WORDS],
            #[cfg(target_arch = "x86_64")]
            nn,
            #[cfg(target_arch = "x86_64")]
            asm: (6..=11).contains(&nw)
                && bit_length(x) + 2 <= 64 * nw as u32
                && crate::fp::dispatch::asm_available(),
        };
        // R mod n and R^2 mod n by doubling 1
        let mut r = [0u64; MAX_DEGREE_WORDS];
        r[0] = 1;
        for _ in 0..64 * nw {
            r = m.dbl_mod(&r);
        }
        m.one = r;
        for _ in 0..64 * nw {
            r = m.dbl_mod(&r);
        }
        m.r2 = r;
        m
    }

    fn geq(&self, a: &[u64; MAX_DEGREE_WORDS], b: &[u64; MAX_DEGREE_WORDS]) -> bool {
        for i in (0..self.nw).rev() {
            if a[i] != b[i] {
                return a[i] > b[i];
            }
        }
        true
    }

    fn eq(&self, a: &[u64; MAX_DEGREE_WORDS], b: &[u64; MAX_DEGREE_WORDS]) -> bool {
        a[..self.nw] == b[..self.nw]
    }

    /// `a - b mod n` for `a, b < n`.
    fn sub_mod(
        &self,
        a: &[u64; MAX_DEGREE_WORDS],
        b: &[u64; MAX_DEGREE_WORDS],
    ) -> [u64; MAX_DEGREE_WORDS] {
        let mut c = [0u64; MAX_DEGREE_WORDS];
        let mut borrow = 0u64;
        for i in 0..self.nw {
            let (d1, b1) = a[i].overflowing_sub(b[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            c[i] = d2;
            borrow = (b1 | b2) as u64;
        }
        if borrow != 0 {
            let mut carry = 0u64;
            for i in 0..self.nw {
                let (s1, c1) = c[i].overflowing_add(self.n[i]);
                let (s2, c2) = s1.overflowing_add(carry);
                c[i] = s2;
                carry = (c1 | c2) as u64;
            }
        }
        c
    }

    /// `2 a mod n` for `a < n`.
    fn dbl_mod(&self, a: &[u64; MAX_DEGREE_WORDS]) -> [u64; MAX_DEGREE_WORDS] {
        let mut c = [0u64; MAX_DEGREE_WORDS];
        let mut carry = 0u64;
        for i in 0..self.nw {
            c[i] = (a[i] << 1) | carry;
            carry = a[i] >> 63;
        }
        if carry != 0 || self.geq(&c, &self.n) {
            let mut borrow = 0u64;
            for i in 0..self.nw {
                let (d1, b1) = c[i].overflowing_sub(self.n[i]);
                let (d2, b2) = d1.overflowing_sub(borrow);
                c[i] = d2;
                borrow = (b1 | b2) as u64;
            }
        }
        c
    }

    /// Montgomery product `a b R^-1 mod n` (CIOS), for `a, b < n`.
    fn mul(
        &self,
        a: &[u64; MAX_DEGREE_WORDS],
        b: &[u64; MAX_DEGREE_WORDS],
    ) -> [u64; MAX_DEGREE_WORDS] {
        #[cfg(target_arch = "x86_64")]
        if self.asm {
            let mut c = [0u64; MAX_DEGREE_WORDS];
            if crate::mont_asm::mont_mul_var(self.nw, &mut c, a, b, &self.nn) {
                // below 2n, and 2n fits the words (n < 2^(64 nw - 2))
                self.reduce_once(&mut c, 0);
                return c;
            }
        }
        match self.nw {
            1 => self.cios::<1>(a, b),
            2 => self.cios::<2>(a, b),
            3 => self.cios::<3>(a, b),
            4 => self.cios::<4>(a, b),
            5 => self.cios::<5>(a, b),
            6 => self.cios::<6>(a, b),
            7 => self.cios::<7>(a, b),
            8 => self.cios::<8>(a, b),
            9 => self.cios::<9>(a, b),
            10 => self.cios::<10>(a, b),
            _ => self.cios::<MAX_DEGREE_WORDS>(a, b),
        }
    }

    /// The portable CIOS, the word count a constant so that the loops
    /// unroll. `t` is `NW + 2` words: the product before the shift can
    /// reach `2^(64 NW + 65)` for a general modulus.
    #[inline]
    fn cios<const NW: usize>(
        &self,
        a: &[u64; MAX_DEGREE_WORDS],
        b: &[u64; MAX_DEGREE_WORDS],
    ) -> [u64; MAX_DEGREE_WORDS] {
        debug_assert_eq!(NW, self.nw);
        let mut t = [0u64; MAX_DEGREE_WORDS + 2];
        for i in 0..NW {
            let mut carry = 0u64;
            for j in 0..NW {
                let p = t[j] as u128 + (a[j] as u128) * (b[i] as u128) + carry as u128;
                t[j] = p as u64;
                carry = (p >> 64) as u64;
            }
            let (s, c) = t[NW].overflowing_add(carry);
            t[NW] = s;
            t[NW + 1] = c as u64;
            let m = t[0].wrapping_mul(self.ninv);
            let p = t[0] as u128 + (m as u128) * (self.n[0] as u128);
            carry = (p >> 64) as u64;
            for j in 1..NW {
                let p = t[j] as u128 + (m as u128) * (self.n[j] as u128) + carry as u128;
                t[j - 1] = p as u64;
                carry = (p >> 64) as u64;
            }
            let (s, c) = t[NW].overflowing_add(carry);
            t[NW - 1] = s;
            t[NW] = t[NW + 1] + c as u64;
            t[NW + 1] = 0;
        }
        let mut c = [0u64; MAX_DEGREE_WORDS];
        c[..NW].copy_from_slice(&t[..NW]);
        self.reduce_once(&mut c, t[NW]);
        c
    }

    /// `c <- c - n` when `c + top 2^(64 nw) >= n`, for `c + top R < 2n`.
    #[inline]
    fn reduce_once(&self, c: &mut [u64; MAX_DEGREE_WORDS], top: u64) {
        if top != 0 || self.geq(c, &self.n) {
            let mut borrow = 0u64;
            for i in 0..self.nw {
                let (d1, b1) = c[i].overflowing_sub(self.n[i]);
                let (d2, b2) = d1.overflowing_sub(borrow);
                c[i] = d2;
                borrow = (b1 | b2) as u64;
            }
        }
    }

    fn to_mont(&self, a: &[u64; MAX_DEGREE_WORDS]) -> [u64; MAX_DEGREE_WORDS] {
        self.mul(a, &self.r2)
    }

    /// `b^e` in Montgomery form, `e` of `ebits` bits: fixed 4-bit windows
    /// from the top, the table `b^0..b^15` built with 14 products (P26 item
    /// 7; the exponent is public, the branches on its digits are not a
    /// leak, see SECURITY.md, signing step S2).
    fn pow(
        &self,
        b: &[u64; MAX_DEGREE_WORDS],
        e: &[u64; MAX_DEGREE_WORDS],
        ebits: u32,
    ) -> [u64; MAX_DEGREE_WORDS] {
        const W: u32 = 4;
        let mut table = [self.one; 1 << W];
        table[1] = *b;
        for k in 2..(1usize << W) {
            table[k] = self.mul(&table[k - 1], b);
        }
        let windows = ebits.div_ceil(W);
        let mut acc = self.one;
        for w in (0..windows).rev() {
            for _ in 0..W {
                acc = self.mul(&acc, &acc);
            }
            let lo = w * W;
            let mut digit = 0usize;
            for i in (lo..lo + W).rev() {
                if i < ebits {
                    digit = (digit << 1) | ((e[(i / 64) as usize] >> (i % 64)) & 1) as usize;
                } else {
                    digit <<= 1;
                }
            }
            if digit != 0 {
                acc = self.mul(&acc, &table[digit]);
            }
        }
        acc
    }

    /// Uniform base in `[2, n - 2]` by rejection (`n > 2^64`, so at least
    /// half of the draws of `bit_length(n)` bits land in range). The mask
    /// follows the bit length of `n`, not the slice length: with leading
    /// zero words in the slice the old top-word mask left the draw unmasked
    /// and the loop spun (found by the `hash_to_prime` fuzz target, P17).
    fn random_base(
        &self,
        nm1: &[u64; MAX_DEGREE_WORDS],
        rng: &mut impl Rng,
    ) -> Option<[u64; MAX_DEGREE_WORDS]> {
        let bits = bit_length(&self.n[..self.nw]);
        let nw = self.nw;
        let mut bytes = [0u8; MAX_DEGREE_WORDS * 8];
        loop {
            if !rng.fill(&mut bytes[..8 * nw]) {
                return None;
            }
            let mut a = [0u64; MAX_DEGREE_WORDS];
            for i in 0..nw {
                a[i] = u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"));
            }
            // keep `bits` bits: clear the words above the top word of `n`
            // (the slice may carry leading zero words) and mask that word
            let top = ((bits - 1) / 64) as usize;
            for w in a.iter_mut().take(nw).skip(top + 1) {
                *w = 0;
            }
            if bits % 64 != 0 {
                a[top] &= (1u64 << (bits % 64)) - 1;
            }
            // 2 <= a <= n - 2  <=>  a >= 2 and a < n - 1
            let small = a[1..nw].iter().all(|&w| w == 0) && a[0] < 2;
            if small || self.geq(&a, nm1) {
                continue;
            }
            return Some(a);
        }
    }
}
