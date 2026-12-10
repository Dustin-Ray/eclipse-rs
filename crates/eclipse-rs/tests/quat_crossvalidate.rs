//! Value-for-value comparison of the quaternion layer with the SQIsign
//! round-3 reference, on the vectors of `tools/c-validate/gen_quat_vectors.c`.

mod quat_common;

use eclipse_rs::mp::Ibz;
use eclipse_rs::quat::integers::cornacchia_prime;
use eclipse_rs::quat::lll::dim4::dual_reduce_ideal;
use eclipse_rs::quat::lll::lehmer::dim2_short_basis;
use eclipse_rs::quat::protocol::response_element;
use eclipse_rs::quat::qlapoty::qlapoty;
use eclipse_rs::quat::stdorder::represent_integer;
use eclipse_rs::quat::{Mat2x2, QuatAlg, QuatIdeal};
use quat_common::*;

fn run<const N: usize>(alg: &QuatAlg<N>, degree_norm_bits: u32, vectors: &str) {
    let mut count = 0usize;
    for line in vectors.lines() {
        let Some((lhs, rhs)) = line.split_once(" => ") else {
            continue;
        };
        let mut inp = Toks::new(lhs);
        let mut out = Toks::new(rhs);
        let op = inp.str();
        count += 1;
        let eq = |got: String, want: String, what: &str| {
            assert!(
                got == want,
                "{op} {what}: line `{}...`\n got {got}\nwant {want}",
                &line[..line.len().min(200)]
            );
        };
        match op {
            "ALGMUL" => {
                let (a, b) = (inp.elem::<N>(), inp.elem::<N>());
                eq(
                    fmt_elem(&a.mul(&b, alg)),
                    fmt_elem(&out.elem::<N>()),
                    "product",
                );
            }
            "ALGADD" => {
                let (a, b) = (inp.elem::<N>(), inp.elem::<N>());
                eq(fmt_elem(&a.add(&b)), fmt_elem(&out.elem::<N>()), "sum");
            }
            "NORM" => {
                let a = inp.elem::<N>();
                let (n, d) = a.norm(alg);
                eq(fmt_ibz(&n), fmt_ibz(&out.ibz::<N>()), "num");
                eq(fmt_ibz(&d), fmt_ibz(&out.ibz::<N>()), "den");
            }
            "NORMALIZE" => {
                let mut a = inp.elem::<N>();
                a.normalize();
                eq(fmt_elem(&a), fmt_elem(&out.elem::<N>()), "normalised");
            }
            "MODO0" => {
                let a = inp.elem::<N>();
                let m = inp.ibz::<N>();
                eq(
                    fmt_elem(&a.mod_o0(&m, alg)),
                    fmt_elem(&out.elem::<N>()),
                    "reduced",
                );
            }
            "O0BASIS" => {
                let a = inp.elem::<N>();
                let v = a.to_o0_basis();
                for c in v.0.iter() {
                    eq(fmt_ibz(c), fmt_ibz(&out.ibz::<N>()), "coord");
                }
            }
            "PRIMITIVE" => {
                let a = inp.elem::<N>();
                let (v, content) = a.make_primitive(&alg.o0);
                for c in v.0.iter() {
                    eq(fmt_ibz(c), fmt_ibz(&out.ibz::<N>()), "coord");
                }
                eq(fmt_ibz(&content), fmt_ibz(&out.ibz::<N>()), "content");
            }
            "RANDPRIME" => {
                let n = inp.ibz::<N>();
                let mut rng = default_domain(inp.str());
                // the harness drew the prime from the same domain first
                // the reference's generator returns bitsize + 1 bits for a request of bitsize
                let p = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false,
                    n.bitsize() as u32 - 1,
                    alg.primality_num_iter,
                    &mut rng,
                )
                .unwrap();
                assert_eq!(p, n, "prime generation diverged: {line}");
                let ok = out.int();
                let ideal = QuatIdeal::random_given_prime_norm(&n, alg, &mut rng);
                assert_eq!(ideal.is_some() as i64, ok);
                eq(
                    fmt_ideal(&ideal.unwrap()),
                    fmt_ideal(&out.ideal::<N>()),
                    "ideal",
                );
            }
            "TOLATTICE" => {
                let i = inp.ideal::<N>();
                eq(
                    fmt_lattice(&i.to_lattice()),
                    fmt_lattice(&out.lattice::<N>()),
                    "lattice",
                );
            }
            "ODDGEN" => {
                let i = inp.ideal::<N>();
                eq(
                    fmt_elem(&i.odd_inert_gen()),
                    fmt_elem(&out.elem::<N>()),
                    "gen",
                );
            }
            "INTERSECT" => {
                let (a, b) = (inp.ideal::<N>(), inp.ideal::<N>());
                eq(
                    fmt_ideal(&QuatIdeal::intersect_o0(&a, &b, None)),
                    fmt_ideal(&out.ideal::<N>()),
                    "ideal",
                );
            }
            "MULO0" => {
                let (a, b) = (inp.ideal::<N>(), inp.ideal::<N>());
                eq(
                    fmt_lattice(&QuatIdeal::mul_o0(&a, &b)),
                    fmt_lattice(&out.lattice::<N>()),
                    "lattice",
                );
            }
            "PRODGRAM" => {
                let l = inp.lattice::<N>();
                eq(
                    fmt_mat4(&eclipse_rs::quat::ideal::product_gram_matrix(&l, alg)),
                    fmt_mat4(&out.mat4::<N>()),
                    "gram",
                );
            }
            "LATGRAM" => {
                let l = inp.lattice::<N>();
                eq(fmt_mat4(&l.gram(alg)), fmt_mat4(&out.mat4::<N>()), "gram");
            }
            "CREATEODD" => {
                let g = inp.elem::<N>();
                let n = inp.ibz::<N>();
                let (i, split) = QuatIdeal::create_o0_odd(&g, &n, alg);
                eq(fmt_ideal(&i), fmt_ideal(&out.ideal::<N>()), "ideal");
                eq(fmt_elem(&split), fmt_elem(&out.elem::<N>()), "split");
            }
            "CREATEINERT" => {
                let g = inp.elem::<N>();
                let n = inp.ibz::<N>();
                let (i, ok) = QuatIdeal::create_o0_inert(&g, &n, alg);
                assert_eq!(ok as i64, out.int(), "{line}");
                eq(fmt_ideal(&i), fmt_ideal(&out.ideal::<N>()), "ideal");
            }
            "REDUCE" => {
                let i = inp.ideal::<N>();
                eq(
                    fmt_lattice(&eclipse_rs::quat::lll::applications::reduce_basis(&i, alg)),
                    fmt_lattice(&out.lattice::<N>()),
                    "reduced",
                );
            }
            "SHORTEST" => {
                let i = inp.ideal::<N>();
                let mut rng = default_domain(inp.str());
                let (gen, equiv, red) = i.shortest_equivalent(alg, &mut rng);
                eq(fmt_elem(&gen), fmt_elem(&out.elem::<N>()), "gen");
                eq(fmt_elem(&equiv), fmt_elem(&out.elem::<N>()), "equiv");
                eq(fmt_ideal(&red), fmt_ideal(&out.ideal::<N>()), "red");
            }
            "SMALLEQUIV" => {
                let i = inp.ideal::<N>();
                let mut rng = default_domain(inp.str());
                let r = i.small_equivalent_coprime(Some(&Ibz::zero()), alg, &mut rng);
                assert_eq!(r.is_some() as i64, out.int(), "{line}");
                let (gen, equiv) = r.unwrap();
                eq(fmt_elem(&gen), fmt_elem(&out.elem::<N>()), "gen");
                eq(fmt_ideal(&equiv), fmt_ideal(&out.ideal::<N>()), "equiv");
            }
            "DUALREDUCE" => {
                let l = inp.lattice::<N>();
                let (red, gd, ainv) = dual_reduce_ideal(&l, alg);
                eq(
                    fmt_lattice(&red),
                    fmt_lattice(&out.lattice::<N>()),
                    "reduced",
                );
                for g in gd.iter() {
                    eq(fmt_ibz(g), fmt_ibz(&out.ibz::<N>()), "gram diag");
                }
                eq(fmt_mat4(&ainv), fmt_mat4(&out.mat4::<N>()), "Ainv");
            }
            "BOX" => {
                let l = inp.lattice::<N>();
                let rad = inp.ibz::<N>();
                let r = eclipse_rs::quat::lll::applications::bound_parallelogram(&l, &rad, alg);
                let ok = out.int();
                assert_eq!(r.is_some() as i64, ok, "{}", &line[..120]);
                if let Some((bx, u)) = r {
                    for b in bx.0.iter() {
                        eq(fmt_ibz(b), fmt_ibz(&out.ibz::<N>()), "box");
                    }
                    eq(fmt_mat4(&u), fmt_mat4(&out.mat4::<N>()), "U");
                }
            }
            "SAMPLEBALL" => {
                let l = inp.lattice::<N>();
                let radius = inp.ibz::<N>();
                let mut rng = default_domain(inp.str());
                let r = l.sample_from_ball(&radius, alg, &mut rng);
                let ok = out.int();
                assert_eq!(r.is_some() as i64, ok, "{}", &line[..120]);
                if let Some((e, n)) = r {
                    eq(fmt_elem(&e), fmt_elem(&out.elem::<N>()), "elem");
                    eq(fmt_ibz(&n), fmt_ibz(&out.ibz::<N>()), "norm");
                }
            }
            "RANDARB" => {
                let n = inp.ibz::<N>();
                let shift = inp.elem::<N>();
                let mut rng = default_domain(inp.str());
                // the harness drew two primes from the same domain first
                let pb = (alg.p_bits / 2 + 10) as u32;
                let _ = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false,
                    pb,
                    alg.primality_num_iter,
                    &mut rng,
                );
                let _ = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false,
                    pb,
                    alg.primality_num_iter,
                    &mut rng,
                );
                let r = QuatIdeal::random_given_arbitrary_odd_norm(&n, &shift, alg, &mut rng);
                assert_eq!(r.is_some() as i64, out.int(), "{line}");
                let (i, split) = r.unwrap();
                eq(fmt_ideal(&i), fmt_ideal(&out.ideal::<N>()), "ideal");
                eq(fmt_elem(&split), fmt_elem(&out.elem::<N>()), "split");
            }
            "QLAPOTY" => {
                let i = inp.ideal::<N>();
                let mut rng = default_domain(inp.str());
                let r = qlapoty(&i, alg, &mut rng);
                assert_eq!(r.is_some() as i64, out.int(), "{line}");
                let (beta1, d1, theta) = r.unwrap();
                eq(fmt_elem(&beta1), fmt_elem(&out.elem::<N>()), "beta1");
                eq(fmt_ibz(&d1), fmt_ibz(&out.ibz::<N>()), "d1");
                eq(fmt_elem(&theta), fmt_elem(&out.elem::<N>()), "theta");
            }
            "REPRESENT" => {
                let n = inp.ibz::<N>();
                let mut rng = default_domain(inp.str());
                let _ = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false,
                    n.bitsize() as u32 - 1,
                    alg.primality_num_iter,
                    &mut rng,
                );
                let r = represent_integer(&n, alg, &mut rng);
                assert_eq!(r.is_some() as i64, out.int(), "{line}");
                eq(fmt_elem(&r.unwrap()), fmt_elem(&out.elem::<N>()), "gamma");
            }
            "CORNACCHIA" => {
                let p = inp.ibz::<N>();
                let r = cornacchia_prime(&p);
                assert_eq!(r.is_some() as i64, out.int(), "{line}");
                let (x, y) = r.unwrap();
                eq(fmt_ibz(&x), fmt_ibz(&out.ibz::<N>()), "x");
                eq(fmt_ibz(&y), fmt_ibz(&out.ibz::<N>()), "y");
            }
            "DIM2SHORT" => {
                let mut m = Mat2x2::<N>::zero();
                for entry in m.0.iter_mut().flatten() {
                    *entry = inp.ibz();
                }
                let det_bits = inp.int() as i32;
                let r = dim2_short_basis(&m, det_bits);
                for entry in r.0.iter().flatten() {
                    eq(fmt_ibz(entry), fmt_ibz(&out.ibz::<N>()), "entry");
                }
            }
            "RESPONSE" => {
                let sk = inp.ideal::<N>();
                let chall = inp.ideal::<N>();
                let commit = inp.ideal::<N>();
                let e = inp.int() as u32;
                let deg_bits = inp.int() as u32;
                let mut rng = default_domain(inp.str());
                // The harness draws QUAT_degree_norm_bits-bit primes (SEC_DEGREE and
                // COM_DEGREE have exactly that size; generate_random_prime yields
                // bits+1-bit primes).
                assert_eq!(deg_bits, degree_norm_bits - 1, "degree bits");
                // reproduce the harness's draws, as in keygen.c: the secret ideal is
                // the small prime-norm equivalent of a random degree-norm ideal
                let it = alg.primality_num_iter;
                let n1 = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false, deg_bits, it, &mut rng,
                )
                .unwrap();
                let i1 = QuatIdeal::random_given_prime_norm(&n1, alg, &mut rng).unwrap();
                let (_, sk1) = i1
                    .small_equivalent_coprime(Some(&Ibz::zero()), alg, &mut rng)
                    .unwrap();
                assert_eq!(
                    fmt_ideal(&sk1),
                    fmt_ideal(&sk),
                    "sk ideal draw diverged: {}",
                    &line[..80]
                );
                // as in sign.c: the commitment ideal is the small odd-norm equivalent
                let n2 = eclipse_rs::quat::integers::generate_random_prime::<N>(
                    false, deg_bits, it, &mut rng,
                )
                .unwrap();
                let i2 = QuatIdeal::random_given_prime_norm(&n2, alg, &mut rng).unwrap();
                let (_, j) = i2
                    .small_equivalent_coprime(Some(&Ibz::two()), alg, &mut rng)
                    .unwrap();
                assert_eq!(
                    fmt_ideal(&j),
                    fmt_ideal(&commit),
                    "commit ideal draw diverged"
                );
                let chall_bits = chall.norm.bitsize() as u32 - 1;
                let two_n = Ibz::<N>::one().mul_2exp(chall_bits);
                // as the reference protocol test: a generator of norm odd * 2^f from the
                // even-norm RepresentInteger, then the ideal of norm 2^f it generates
                let pbits = alg.p.bitsize() as u32;
                let k;
                loop {
                    let two_b = Ibz::<N>::two().mul_2exp(pbits + 48 - chall_bits - 1);
                    let neg = two_b.neg();
                    let mut tmp = Ibz::rand_interval(&neg, &two_b, &mut rng).unwrap();
                    tmp = tmp.add(&tmp).add(&Ibz::one()).abs().mul(&two_n);
                    let Some(g) = represent_integer_even(&tmp, alg, &mut rng) else {
                        continue;
                    };
                    if let Some(kk) = QuatIdeal::create_o0_pow_two(&g, &two_n, alg) {
                        k = kk;
                        break;
                    }
                }
                assert_eq!(
                    fmt_ideal(&k),
                    fmt_ideal(&chall),
                    "challenge ideal draw diverged"
                );
                let r = response_element(&sk, &k, None, &commit, e, alg, &mut rng);
                let (l, a, d, b) = r.unwrap();
                eq(
                    fmt_ideal(&l),
                    fmt_ideal(&out.ideal::<N>()),
                    "sk_chall_ideal",
                );
                eq(fmt_elem(&a), fmt_elem(&out.elem::<N>()), "resp_quat");
                eq(fmt_ibz(&d), fmt_ibz(&out.ibz::<N>()), "norm");
                eq(fmt_elem(&b), fmt_elem(&out.elem::<N>()), "sk_chall_quat");
            }
            other => panic!("unknown record {other}"),
        }
    }
    assert!(count > 50, "too few records");
}

macro_rules! quat_tests {
    ($modname:ident, $level:ident, $file:literal) => {
        mod $modname {
            use super::*;
            #[test]
            fn crossvalidate() {
                let alg = eclipse_rs::quat::params::$level();
                let deg = eclipse_verify::params::sqisign_v3::$modname::DEGREE_NORM_BITS;
                run(&alg, deg, include_str!($file));
            }
        }
    };
}

quat_tests!(p324_3, level1, "vectors/quat_p324_3.txt");
quat_tests!(p500_27, level3, "vectors/quat_p500_27.txt");
quat_tests!(p664_17, level5, "vectors/quat_p664_17.txt");
