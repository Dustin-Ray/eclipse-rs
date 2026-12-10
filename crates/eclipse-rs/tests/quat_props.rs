//! Algebraic properties of the quaternion layer that hold independently of
//! the reference: membership, norms, the norm equations of Qlapoty.

mod quat_common;

use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_rs::quat::integers::generate_random_prime;
use eclipse_rs::quat::lll::applications::reduce_basis;
use eclipse_rs::quat::qlapoty::qlapoty;
use eclipse_rs::quat::{QuatAlg, QuatAlgElem, QuatIdeal, Vec4};

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"prp")
}

fn check<const N: usize>(alg: &QuatAlg<N>, label: &str) {
    let mut r = rng(label);
    // O0 contains 1, i, (i+j)/2, (1+k)/2 and their products
    let gens = [
        QuatAlgElem::<N>::set(1, 1, 0, 0, 0),
        QuatAlgElem::set(1, 0, 1, 0, 0),
        QuatAlgElem::set(2, 0, 1, 1, 0),
        QuatAlgElem::set(2, 1, 0, 0, 1),
    ];
    for a in &gens {
        for b in &gens {
            let prod = a.mul(b, alg);
            assert!(
                alg.o0.contains(&prod).0,
                "O0 is closed under multiplication"
            );
        }
    }
    assert!(
        !alg.o0.contains(&QuatAlgElem::set(2, 1, 0, 0, 0)).0,
        "1/2 is not in O0"
    );
    // norm is multiplicative
    let a = QuatAlgElem::<N>::set(3, 5, -7, 2, 1);
    let b = QuatAlgElem::<N>::set(1, -4, 3, 1, -6);
    let (na, da) = a.norm(alg);
    let (nb, db) = b.norm(alg);
    let (nab, dab) = a.mul(&b, alg).norm(alg);
    assert_eq!(na.mul(&nb).mul(&dab), nab.mul(&da).mul(&db));
    // conj(a) a = n(a)
    let (n, d) = a.norm(alg);
    let aa = a.conj().mul(&a, alg);
    assert!(aa.equals(&QuatAlgElem::scalar(&n, &d)));

    for it in 0..2 {
        let bits = alg.p_bits as u32 + 30 + 50 * it;
        let norm = generate_random_prime::<N>(false, bits, alg.primality_num_iter, &mut r).unwrap();
        let ideal = QuatIdeal::random_given_prime_norm(&norm, alg, &mut r).unwrap();
        let lat = ideal.to_lattice();
        assert!(lat.basis.is_hnf());
        let gen = ideal.odd_inert_gen();
        assert!(lat.contains(&gen).0, "the generator lies in the ideal");
        let (gn, gd) = gen.norm(alg);
        assert!(
            gd.is_one() && gn.modulo(&ideal.norm).is_zero(),
            "generator norm divisible by the ideal norm"
        );
        assert!(lat.inclusion(&alg.o0), "ideal inside O0");
        // reduced basis spans the same lattice and its vectors have norm about sqrt(p) N
        let red = reduce_basis(&ideal, alg);
        assert!(red.inclusion(&lat), "reduced vectors lie in the ideal");
        let (det_red, _) = red.basis.inv_with_det_as_denom();
        let (det_lat, _) = lat.basis.inv_with_det_as_denom();
        assert!(
            det_red.abs() == det_lat.abs() && red.denom == lat.denom,
            "reduction preserves the lattice"
        );
        for c in 0..4 {
            let v = QuatAlgElem {
                denom: red.denom,
                coord: Vec4([
                    red.basis.0[0][c],
                    red.basis.0[1][c],
                    red.basis.0[2][c],
                    red.basis.0[3][c],
                ]),
            };
            let (n, d) = v.norm(alg);
            assert!(d.is_one());
            let (q, rem) = n.div(&ideal.norm);
            assert!(rem.is_zero(), "norms in the ideal are multiples of N");
            assert!(q.bitsize() <= alg.p_bits + 4, "reduced vectors are short");
        }
        // shortest equivalent ideal has small norm
        let (g, equiv, red_ideal) = ideal.shortest_equivalent(alg, &mut r);
        assert!(
            red_ideal.norm.bitsize() <= alg.p_bits / 2 + 8,
            "shortest equivalent norm about sqrt(p)"
        );
        let (en, ed) = equiv.norm(alg);
        assert!(
            ed.is_one() && en == ideal.norm.mul(&red_ideal.norm),
            "equiv has norm N * n(red)"
        );
        let (gn, gd) = g.norm(alg);
        assert!(gd.is_one() && gn.modulo(&red_ideal.norm).is_zero());
        assert!(red_ideal.to_lattice().contains(&g).0);
        // Qlapoty: beta1 in the ideal, norm d1 N, theta of norm d1 (2^e - d1)
        let (beta1, d1, theta) = qlapoty(&ideal, alg, &mut r).expect("qlapoty");
        assert!(lat.contains(&beta1).0, "beta1 in the ideal");
        let (bn, bd) = beta1.norm(alg);
        assert!(bd.is_one() && bn == d1.mul(&ideal.norm));
        assert!(d1.is_odd());
        let two_e = Ibz::<N>::one().mul_2exp(alg.qlapoty_used_power_of_two);
        let d2 = two_e.sub(&d1);
        let (tn, td) = theta.norm(alg);
        assert!(td.is_one() && tn == d1.mul(&d2), "theta has norm d1 d2");
        assert!(alg.o0.contains(&theta).0, "theta is an endomorphism");
        // small equivalent coprime ideal of prime norm
        let (g2, eq) = ideal
            .small_equivalent_coprime(Some(&Ibz::zero()), alg, &mut r)
            .unwrap();
        assert!(eq.norm.probab_prime(alg.primality_num_iter, &mut r));
        let (gn2, gd2) = g2.norm(alg);
        assert!(gd2.is_one() && gn2 == ideal.norm.mul(&eq.norm));
    }
}

#[test]
fn level1() {
    check(&eclipse_rs::quat::params::level1(), "level1");
}

#[test]
fn level3() {
    check(&eclipse_rs::quat::params::level3(), "level3");
}

#[test]
fn level5() {
    check(&eclipse_rs::quat::params::level5(), "level5");
}

/// A byte source that replays fixed bytes and fails once they are spent.
struct Replay {
    bytes: Vec<u8>,
    pos: usize,
}

impl eclipse_rs::mp::Rng for Replay {
    fn fill(&mut self, out: &mut [u8]) -> bool {
        if self.pos + out.len() > self.bytes.len() {
            return false;
        }
        out.copy_from_slice(&self.bytes[self.pos..self.pos + out.len()]);
        self.pos += out.len();
        true
    }
}

/// The rejection draw is exactly uniform: for `d` of `k` bits, every
/// `k`-bit pattern below `d` is returned as itself and every pattern at
/// or above `d` is rejected (the stream then runs dry), so each value in
/// `[0, d - 1]` comes from exactly one pattern of a uniform stream.
#[test]
fn rejection_draw_is_exactly_uniform() {
    const N: usize = 8;
    for d in [3u64, 5, 7, 11, 13, 127, 131, 251, 257, 1021, 65537] {
        let k = 64 - (d - 1).leading_zeros();
        let numbytes = k.div_ceil(8) as usize;
        let dm1 = Ibz::<N>::set(d as i64 - 1, 32);
        let mut seen = vec![false; d as usize];
        for pattern in 0..(1u64 << k) {
            let mut r = Replay {
                bytes: pattern.to_le_bytes()[..numbytes].to_vec(),
                pos: 0,
            };
            let out = Ibz::<N>::rand_interval_exact(&Ibz::zero(), &dm1, &mut r);
            if pattern < d {
                let v = out.expect("accepted");
                assert_eq!(v.get() as u64, pattern, "d = {d}: the pattern is the value");
                assert!(!seen[pattern as usize], "d = {d}: {pattern} twice");
                seen[pattern as usize] = true;
            } else {
                assert!(out.is_none(), "d = {d}: pattern {pattern} must be rejected");
            }
            assert_eq!(r.pos, numbytes, "d = {d}: one draw of k bits");
        }
        assert!(
            seen.iter().all(|&s| s),
            "d = {d}: every value produced once"
        );
    }
}

/// A first draw at or above `d` is rejected and the next accepted; the
/// value returned is the second pattern, with no reduction of the first.
#[test]
fn rejection_draw_skips_a_pattern_at_or_above_d() {
    const N: usize = 8;
    let d = 11u64;
    let dm1 = Ibz::<N>::set(d as i64 - 1, 32);
    for (first, second) in [(11u8, 4u8), (15, 0), (12, 10), (13, 7)] {
        let mut r = Replay {
            bytes: vec![first, second],
            pos: 0,
        };
        let v = Ibz::<N>::rand_interval_exact(&Ibz::zero(), &dm1, &mut r).expect("second draw");
        assert_eq!(v.get() as u64, second as u64);
        assert_eq!(r.pos, 2, "two draws");
    }
    // the offset form: [a, b] with a > 0 adds a to the accepted pattern
    let a = Ibz::<N>::set(100, 32);
    let b = Ibz::<N>::set(110, 32);
    let mut r = Replay {
        bytes: vec![13, 6],
        pos: 0,
    };
    let v = Ibz::<N>::rand_interval_exact(&a, &b, &mut r).expect("second draw");
    assert_eq!(v.get(), 106);
}

/// At the level I degree size (2e' - 1 = 385 bits), a draw from a fixed
/// stream lies in [0, d - 1], and the exact sampler returns an ideal of
/// norm d inside O0 whose generator has norm divisible by d.
#[test]
fn exact_sampler_at_level1_degree_size() {
    let alg = eclipse_rs::quat::params::level1();
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    let mut r = rng("exact level1");
    // an odd 385-bit prime, as the hashed degree is (the generator's
    // argument is the exponent: a prime in [2^384, 2^385])
    let d = generate_random_prime::<N>(false, 384, alg.primality_num_iter, &mut r).unwrap();
    assert_eq!(d.bitsize(), 385);
    let dm1 = d.sub(&Ibz::one());
    for _ in 0..16 {
        let x = Ibz::<N>::rand_interval_exact(&Ibz::zero(), &dm1, &mut r).unwrap();
        assert!(x >= Ibz::zero() && x <= dm1, "x in [0, d - 1]");
    }
    let ideal = QuatIdeal::random_given_prime_norm_exact(&d, &alg, &mut r).unwrap();
    assert!(ideal.norm == d);
    let lat = ideal.to_lattice();
    assert!(lat.inclusion(&alg.o0), "ideal inside O0");
    let gen = ideal.odd_inert_gen();
    assert!(lat.contains(&gen).0, "the generator lies in the ideal");
    let (gn, gd) = gen.norm(&alg);
    assert!(gd.is_one() && gn.modulo(&d).is_zero());
}
