//! Public slice-taking functions on inputs of the wrong length (P19 B2):
//! every wire decoder rejects, every hash entry point rejects a salt of
//! another length, the membership tests reject out-of-domain limb counts
//! instead of indexing out of bounds, and the constructors that cannot
//! return an error panic with a message (documented).

use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_verify::fp::{Fp, Fp2};
use eclipse_verify::hash::{
    hash_to_prime, is_in_primes_a, probable_prime, sample_salt_and_prime, LEVEL1 as H2P,
};
use eclipse_verify::hsquares::{
    hash_to_squares, is_in_squares, sample_salt_and_squares, squares_degree, LEVEL1 as HSQ,
};
use eclipse_verify::params::P324_3;

type L = P324_3;
const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;

fn rng() -> ShakeRng {
    ShakeRng::new(b"api-bounds", b"test")
}

#[test]
fn hash_entry_points_reject_wrong_salt_length() {
    let mut r = rng();
    for bad in [0usize, 1, H2P.salt_bytes - 1, H2P.salt_bytes + 1, 64] {
        let salt = vec![7u8; bad];
        assert!(
            hash_to_prime(&H2P, b"evk", b"msg", &salt, &mut r).is_none(),
            "h2p salt {bad}"
        );
        let mut buf = vec![0u8; bad];
        assert!(sample_salt_and_prime(&H2P, b"evk", b"msg", &mut buf, &mut r).is_none());
    }
    for bad in [0usize, 1, HSQ.salt_bytes - 1, HSQ.salt_bytes + 1, 64] {
        let salt = vec![7u8; bad];
        assert!(
            hash_to_squares(&HSQ, b"evk", b"msg", &salt, &mut r).is_none(),
            "hsq salt {bad}"
        );
        let mut buf = vec![0u8; bad];
        assert!(sample_salt_and_squares(&HSQ, b"evk", b"msg", &mut buf, &mut r).is_none());
    }
    // the right length still works
    let mut buf = vec![0u8; H2P.salt_bytes];
    assert!(sample_salt_and_prime(&H2P, b"evk", b"msg", &mut buf, &mut r).is_some());
}

#[test]
fn membership_tests_reject_out_of_domain_limb_counts() {
    let mut r = rng();
    assert!(!probable_prime(&[], 4, &mut r));
    assert!(!probable_prime(&[1u64; 12], 4, &mut r));
    assert!(!is_in_primes_a(&[], &H2P, &mut r));
    assert!(!is_in_primes_a(&[u64::MAX; 12], &H2P, &mut r));
    assert!(!is_in_squares(&[], &HSQ, &mut r));
    assert!(!is_in_squares(&[3u64; 6], &HSQ, &mut r));
    assert!(
        !is_in_squares(&[u64::MAX; 4], &HSQ, &mut r),
        "s >= 2^(e'-1)"
    );
    // squares_degree out of domain: the zero degree
    assert_eq!(squares_degree(&HSQ, &[1u64; 6]), [0u64; 11]);
    assert_eq!(squares_degree(&HSQ, &[u64::MAX; 4]), [0u64; 11]);
    assert_ne!(squares_degree(&HSQ, &[3u64]), [0u64; 11]);
}

#[test]
fn field_decoders_reject_wrong_lengths() {
    assert!(Fp::<L>::decode(&[]).is_none());
    assert!(Fp::<L>::decode(&[0u8; 40]).is_none());
    assert!(Fp::<L>::decode(&[0u8; 42]).is_none());
    assert!(Fp::<L>::decode(&[0u8; 41]).is_some());
    assert!(Fp2::<L>::decode(&[0u8; 81]).is_none());
    assert!(Fp2::<L>::decode(&[0u8; 83]).is_none());
    assert!(Fp2::<L>::decode(&[0u8; 82]).is_some());
    // decode_reduce takes any length
    let _ = Fp::<L>::decode_reduce(&[]);
    let _ = Fp::<L>::decode_reduce(&[0xffu8; 200]);
}

#[test]
fn wire_decoders_reject_wrong_lengths() {
    use eclipse_verify::eclipse::encode as suf;
    use eclipse_verify::salt_prism::encode as salt;
    let sp = eclipse_rs::salt_prism::level1();
    let up = eclipse_rs::eclipse::level1();
    let upk = eclipse_rs::eclipse::keygen::<L, N>(&up, &mut rng())
        .unwrap()
        .pk;
    for n in [0usize, 1, 82, 84, 214, 238, 240, 300] {
        let b = vec![0u8; n];
        assert!(salt::public_key_from_bytes::<L>(&b).is_none() || n == 83);
        assert!(suf::public_key_from_bytes::<L>(&up.params, &b).is_none() || n == 83);
        assert!(salt::signature_from_bytes::<L>(&sp.params, &b).is_none());
        assert!(suf::signature_from_bytes::<L>(&up.params, &upk, &b).is_none());
        assert!(eclipse_rs::salt_prism::SecretKey::<L, N>::from_bytes_with(&sp, &b).is_none());
        assert!(eclipse_rs::eclipse::secret_key_from_bytes::<L, N>(&up, &b).is_none());
    }
}

#[test]
#[should_panic(expected = "Ibz::from_le_bytes")]
fn ibz_from_le_bytes_too_long_panics() {
    let _ = Ibz::<N>::from_le_bytes(&[1u8; 8 * N]);
}

#[test]
#[should_panic(expected = "Ibz::from_bits")]
fn ibz_from_digits_too_long_panics() {
    let _ = Ibz::<N>::from_digits(&[1u64; N]);
}

#[test]
#[should_panic(expected = "Fp::from_limbs")]
fn fp_from_limbs_wrong_count_panics() {
    let _ = Fp::<L>::from_limbs(&[0u64; 3]);
}

#[test]
fn ibz_constructors_in_domain() {
    let x = Ibz::<N>::from_le_bytes(&[0xffu8; 8 * (N - 1)]);
    assert_eq!(x.bitsize(), 64 * (N as i32 - 1));
    let y = Ibz::<N>::from_digits(&[u64::MAX; N - 1]);
    assert_eq!(y.bitsize(), 64 * (N as i32 - 1));
    // a short source is zero-extended, a long one truncated to bitlen
    let z = Ibz::<N>::from_bits(&[u64::MAX; 4], 65);
    assert_eq!(z.bitsize(), 65);
}
