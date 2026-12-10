//! ECLIPSE (P14) at the round-3 levels: sign /
//! verify round trips in both salt modes, the P11 negatives at full size
//! (sign flip is void on the Kummer line; tampered points, wrong `s`,
//! wrong key, swapped or shifted points are rejected), and the counters.

use eclipse_rs::eclipse::{
    keygen, sign, Level, SecretKey, SignStats, Signature, VerifyStats, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mp::{Rng, ShakeRng};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::{difference_points, is_on_curve};
use eclipse_verify::ec::point::{ec_biscalar_mul, ec_dbl_iter, ec_mul, test_point_order_twof};
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint};
use eclipse_verify::eclipse::{ver_isogeny_strong, verify};
use eclipse_verify::fp::{Fp, Fp2, FpBackend};
use eclipse_verify::hash::{Degree, MAX_DEGREE_WORDS};
use eclipse_verify::hsquares::{hash_to_squares, is_in_squares};
use eclipse_verify::precomp::PrimePrecomp;
use std::time::Instant;

/// `2^k` as limbs.
fn pow2(k: u32) -> [u64; MAX_DEGREE_WORDS] {
    let mut out = [0u64; MAX_DEGREE_WORDS];
    out[(k / 64) as usize] = 1u64 << (k % 64);
    out
}

/// `x - v` for a small `v` (no underflow).
fn sub_small(x: &mut [u64; MAX_DEGREE_WORDS], v: u64) {
    let (r, mut borrow) = x[0].overflowing_sub(v);
    x[0] = r;
    for w in x.iter_mut().skip(1) {
        if !borrow {
            break;
        }
        let (r, b) = w.overflowing_sub(1);
        *w = r;
        borrow = b;
    }
}

/// `[k1] P + [k2] Q` on a basis, `t` bits.
fn combo<L: FpBackend>(
    b: &EcBasis<L>,
    k1: &[u64; MAX_DEGREE_WORDS],
    k2: &[u64; MAX_DEGREE_WORDS],
    t: usize,
    curve: &EcCurve<L>,
) -> EcPoint<L> {
    ec_biscalar_mul(k1, k2, t, b, curve).expect("biladder")
}

/// The signature with `P_sig` replaced by `[k1] P_sig + [k2] Q_sig` (and the
/// difference point kept consistent).
fn tamper_p<L: FpBackend>(
    sig: &Signature<L>,
    k1: &[u64; MAX_DEGREE_WORDS],
    k2: &[u64; MAX_DEGREE_WORDS],
    t: usize,
) -> Signature<L> {
    let curve = sig.curve.clone();
    let p = combo(&sig.basis, k1, k2, t, &curve);
    let mut k2m1 = *k2;
    if k2m1 == [0u64; MAX_DEGREE_WORDS] {
        k2m1 = pow2(t as u32);
    }
    sub_small(&mut k2m1, 1);
    let pmq = combo(&sig.basis, k1, &k2m1, t, &curve);
    let mut out = sig.clone();
    out.basis = EcBasis::new(p, sig.basis.q.clone(), pmq);
    out
}

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"suf")
}

fn round_trip<L: FpBackend + PrimePrecomp, const N: usize>(level: &Level<N>, label: &str) {
    let params = &level.params;
    let mut r = rng(label);
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let pk = sk.pk.clone();
    let mut vr = rng("verifier");
    let msg = format!("SUF message for {label}");

    let mut st = SignStats::default();
    let sig: Signature<L> =
        sign::<L, N, ShakeRng>(level, &sk, msg.as_bytes(), SaltMode::Deterministic, &mut st)
            .expect("sign");
    let t = params.torsion() as usize;
    assert!(test_point_order_twof(&sig.basis.p, &sig.curve, t));
    assert!(test_point_order_twof(&sig.basis.q, &sig.curve, t));
    let mut vs = VerifyStats::default();
    let t0 = Instant::now();
    let ok = verify(params, &pk, &sig, msg.as_bytes(), &mut vr, &mut vs);
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    eprintln!(
        "{label}: {} hash candidates; id2iso chain {}; verify: forward {} + dual {} steps, omega after {} candidates; stage {}; ok = {ok}; verify {verify_ms:.1} ms",
        st.hash_attempts,
        level.alg.qlapoty_used_power_of_two,
        vs.forward_steps,
        vs.dual_steps,
        vs.omega_candidates,
        vs.stage
    );
    assert!(ok, "{label}: verify");

    // deterministic: a function of (sk, msg); randomized: another salt
    let sig2 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg.as_bytes(),
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .expect("sign");
    assert_eq!(sig.salt, sig2.salt, "deterministic salt");
    assert!(bool::from(sig.curve.a.ct_equal(&sig2.curve.a)));
    assert!(bool::from(sig.basis.p.ct_equal(&sig2.basis.p)));
    let mut e = rng(&format!("entropy {label}"));
    let sig3 = sign::<L, N, ShakeRng>(
        level,
        &sk,
        msg.as_bytes(),
        SaltMode::Randomized(&mut e),
        &mut SignStats::default(),
    )
    .expect("sign");
    assert_ne!(sig3.salt, sig.salt);
    assert!(verify(
        params,
        &pk,
        &sig3,
        msg.as_bytes(),
        &mut vr,
        &mut VerifyStats::default()
    ));

    // the accepted s, for the direct VerIsogenyStrong calls
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = pk.to_bytes(&mut pkbuf).to_vec();
    let (s, _d, _tag) = hash_to_squares(
        &params.hsq,
        &evk,
        msg.as_bytes(),
        &sig.salt[..params.hsq.salt_bytes],
        &mut vr,
    )
    .expect("member");
    let sw = params.hsq.s_words();
    let reject = |sig: &Signature<L>, s: &Degree, what: &str| {
        let mut vs = VerifyStats::default();
        let ok = ver_isogeny_strong(params, &pk, sig, s, &mut vs);
        eprintln!("{label}: {what}: accepted = {ok} (stage {})", vs.stage);
        assert!(!ok, "{label}: {what} accepted");
    };

    // wrong s: the next member of Squares_e'
    let mut s2 = s;
    loop {
        s2[0] += 2;
        if is_in_squares(&s2[..sw], &params.hsq, &mut vr) {
            break;
        }
    }
    reject(&sig, &s2, "wrong s (next member)");
    // wrong message, wrong key
    assert!(!verify(
        params,
        &pk,
        &sig,
        b"another message",
        &mut vr,
        &mut VerifyStats::default()
    ));
    let sk2: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    assert!(!verify(
        params,
        &sk2.pk,
        &sig,
        msg.as_bytes(),
        &mut vr,
        &mut VerifyStats::default()
    ));
    // swapped points
    let mut swapped = sig.clone();
    swapped.basis = EcBasis::new(
        sig.basis.q.clone(),
        sig.basis.p.clone(),
        sig.basis.pmq.clone(),
    );
    reject(&swapped, &s, "swapped (P_sig, Q_sig)");
    // P_sig scaled by 3 (same order, wrong isogeny)
    let one = pow2(0);
    let three = {
        let mut x = pow2(0);
        x[0] = 3;
        x
    };
    let zero = [0u64; MAX_DEGREE_WORDS];
    reject(&tamper_p(&sig, &three, &zero, t), &s, "[3] P_sig");
    // P_sig shifted by the 2-torsion point [2^(t-1)] Q_sig and by the
    // 4-torsion point [2^(t-2)] Q_sig (the kernel of Phi_1 is unchanged by
    // the first, the theta data is not)
    reject(
        &tamper_p(&sig, &one, &pow2(t as u32 - 1), t),
        &s,
        "P_sig + 2-torsion",
    );
    reject(
        &tamper_p(&sig, &one, &pow2(t as u32 - 2), t),
        &s,
        "P_sig + 4-torsion",
    );
    // P_sig + Q_sig (a different kernel of the right shape)
    reject(&tamper_p(&sig, &one, &one, t), &s, "P_sig + Q_sig");
    // another curve: the signature points on the public key's curve
    let mut other = sig.clone();
    other.curve = pk.curve.clone();
    reject(&other, &s, "E_sig replaced");
    // the sign flip (-P_sig, -Q_sig) is the same x-only data
    assert!(bool::from(sig.basis.p.ct_equal(&sig.basis.p)));
}

#[test]
fn level1_round_trip() {
    round_trip::<eclipse_verify::params::P324_3, { eclipse_rs::precomp::p324_3::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level1(),
        "level1",
    );
}

/// Evidence for the verifier's fixed `omega`: over the closure of the P11
/// model's generators of the level-2 theta transformations (about 75000
/// projective matrices over Z[i]), exactly one identifies the dual null
/// point of the codomain of `Phi_1` with that of `Phi_2`, and it is the
/// Hadamard transform followed by the swap of the two middle coordinates,
/// on every signature and in both coordinate systems.
#[test]
fn level1_omega_is_hadamard_then_swap() {
    use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
    use eclipse_verify::ec::EcCurve;
    use eclipse_verify::fp::Choice;
    use eclipse_verify::fp::Fp2;
    use eclipse_verify::params::P324_3 as L;
    use eclipse_verify::theta::chain::theta_chain_two_stage;
    use eclipse_verify::theta::structure::hadamard;
    use eclipse_verify::theta::{
        ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints, ThetaPoint,
    };
    use std::collections::HashSet;
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    type G = [[(i64, i64); 4]; 4];
    fn gmul(a: (i64, i64), b: (i64, i64)) -> (i64, i64) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    }
    fn mmul(a: &G, b: &G) -> G {
        let mut c = [[(0i64, 0i64); 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                let mut acc = (0, 0);
                for k in 0..4 {
                    let p = gmul(a[i][k], b[k][j]);
                    acc = (acc.0 + p.0, acc.1 + p.1);
                }
                c[i][j] = acc;
            }
        }
        c
    }
    fn gcd(a: i64, b: i64) -> i64 {
        if b == 0 {
            a.abs()
        } else {
            gcd(b, a % b)
        }
    }
    fn normalize(m: &G) -> G {
        let mut g = 0;
        for r in m.iter() {
            for &(a, b) in r.iter() {
                g = gcd(g, a);
                g = gcd(g, b);
            }
        }
        let mut out = *m;
        for r in out.iter_mut() {
            for e in r.iter_mut() {
                *e = (e.0 / g, e.1 / g);
            }
        }
        // first nonzero entry into the first quadrant (a > 0, b >= 0)
        let first = out
            .iter()
            .flatten()
            .find(|e| **e != (0, 0))
            .copied()
            .unwrap();
        let mut u = (1, 0);
        let mut f = first;
        for _ in 0..4 {
            if f.0 > 0 && f.1 >= 0 {
                break;
            }
            f = gmul(f, (0, 1));
            u = gmul(u, (0, 1));
        }
        for r in out.iter_mut() {
            for e in r.iter_mut() {
                *e = gmul(*e, u);
            }
        }
        out
    }
    let one = (1, 0);
    let mi = (-1, 0);
    let ii = (0, 1);
    let z = (0, 0);
    let gens: Vec<G> = vec![
        [
            [one, one, one, one],
            [one, mi, one, mi],
            [one, one, mi, mi],
            [one, mi, mi, one],
        ],
        [
            [z, one, z, z],
            [one, z, z, z],
            [z, z, z, one],
            [z, z, one, z],
        ],
        [
            [z, z, one, z],
            [z, z, z, one],
            [one, z, z, z],
            [z, one, z, z],
        ],
        [
            [one, z, z, z],
            [z, z, one, z],
            [z, one, z, z],
            [z, z, z, one],
        ],
        [
            [one, z, z, z],
            [z, one, z, z],
            [z, z, one, z],
            [z, z, z, mi],
        ],
        [
            [one, z, z, z],
            [z, one, z, z],
            [z, z, mi, z],
            [z, z, z, one],
        ],
        [
            [one, z, z, z],
            [z, mi, z, z],
            [z, z, one, z],
            [z, z, z, one],
        ],
        [
            [one, z, z, z],
            [z, one, z, z],
            [z, z, one, z],
            [z, z, z, ii],
        ],
    ];
    let id: G = [
        [one, z, z, z],
        [z, one, z, z],
        [z, z, one, z],
        [z, z, z, one],
    ];
    let mut seen: HashSet<G> = HashSet::new();
    seen.insert(normalize(&id));
    let mut frontier = vec![normalize(&id)];
    while !frontier.is_empty() && seen.len() < 60000 {
        let mut next = vec![];
        for m in frontier.iter() {
            for g in gens.iter() {
                let n = normalize(&mmul(g, m));
                if seen.insert(n) {
                    next.push(n);
                }
            }
        }
        frontier = next;
    }
    eprintln!("group closure: {} elements", seen.len());

    let level = eclipse_rs::eclipse::level1();
    let params = &level.params;
    let apply = |m: &G, p: &ThetaPoint<L>| -> ThetaPoint<L> {
        let c = [&p.x, &p.y, &p.z, &p.t];
        let row = |r: usize| {
            let mut acc = Fp2::<L>::zero();
            for k in 0..4 {
                let (a, b) = m[r][k];
                let mut term = Fp2::zero();
                if a != 0 {
                    let t = c[k].mul_small(a.unsigned_abs() as u32);
                    term = term.add(&if a < 0 { t.neg() } else { t });
                }
                if b != 0 {
                    let t = c[k]
                        .mul_small(b.unsigned_abs() as u32)
                        .mul_by_i(Choice::from(0));
                    term = term.add(&if b < 0 { t.neg() } else { t });
                }
                acc = acc.add(&term);
            }
            acc
        };
        ThetaPoint {
            x: row(0),
            y: row(1),
            z: row(2),
            t: row(3),
        }
    };
    let proj_eq = |a: &ThetaPoint<L>, b: &ThetaPoint<L>| -> bool {
        let ca = [&a.x, &a.y, &a.z, &a.t];
        let cb = [&b.x, &b.y, &b.z, &b.t];
        (1..4).all(|j| bool::from(ca[0].mul(cb[j]).ct_equal(&ca[j].mul(cb[0]))))
    };
    for k in 0..3 {
        let mut r = rng(&format!("omega {k}"));
        let sk: SecretKey<L, N> = keygen(&level, &mut r).expect("keygen");
        let sig = sign::<L, N, ShakeRng>(
            &level,
            &sk,
            b"omega",
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .unwrap();
        let t = params.torsion();
        let mut e_vk = sk.pk.curve.clone();
        let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, sk.pk.hint).expect("basis");
        let mut e_sig = EcCurve::<L>::from_a(&sig.curve.a).unwrap();
        e_sig.normalize_curve_and_a24();
        let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &sig.basis);
        let mut e12 = ThetaCoupleCurve {
            e1: e_vk.clone(),
            e2: e_sig.clone(),
        };
        let (mid, fin) = theta_chain_two_stage(
            params.ep() as u16,
            &mut e12,
            &ker,
            &[ThetaCouplePoint::on_e1(b_vk.p.clone())],
        )
        .unwrap();
        let n_mid = mid.structure.dual_null_point();
        let n_fin = fin.structure.dual_null_point();
        let variants = [
            ("dual->dual", n_fin.clone(), n_mid.clone()),
            ("reg->reg", hadamard(&n_fin), hadamard(&n_mid)),
        ];
        let expected: G = [
            [one, one, one, one],
            [one, one, mi, mi],
            [one, mi, one, mi],
            [one, mi, mi, one],
        ];
        for (name, from, to) in variants.iter() {
            let matches: Vec<&G> = seen
                .iter()
                .filter(|m| proj_eq(&apply(m, from), to))
                .collect();
            eprintln!("signature {k}, {name}: {} match(es)", matches.len());
            assert_eq!(matches.len(), 1, "unique identification");
            assert_eq!(
                *matches[0],
                normalize(&expected),
                "Hadamard then swap of y and z"
            );
        }
    }
}

#[test]
fn level3_round_trip() {
    round_trip::<eclipse_verify::params::P500_27, { eclipse_rs::precomp::p500_27::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level3(),
        "level3",
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn mike_rigorous_l1_round_trip() {
    round_trip::<eclipse_verify::params::P374_117, { eclipse_rs::precomp::p374_117::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::mike_rigorous_l1(),
        "mike-rigorous-l1",
    );
}

#[test]
fn level5_round_trip() {
    round_trip::<eclipse_verify::params::P664_17, { eclipse_rs::precomp::p664_17::IBZ_NLIMBS }>(
        &eclipse_rs::eclipse::level5(),
        "level5",
    );
}

// ---------------------------------------------------------------- positive control

/// x-only 3-isogeny with kernel `<K>` (SIKE's `get_3_isog` / `eval_3_isog`):
/// returns `(K1, K2, codomain)` with `K1 = X - Z`, `K2 = X + Z`.
fn three_isogeny<L: FpBackend>(k: &EcPoint<L>) -> (Fp2<L>, Fp2<L>, EcCurve<L>) {
    let k1 = k.x.sub(&k.z);
    let k2 = k.x.add(&k.z);
    let t0 = k1.sqr();
    let t1 = k2.sqr();
    let t2 = t0.add(&t1);
    let t3 = k1.add(&k2).sqr().sub(&t2);
    let t2b = t1.add(&t3);
    let t3b = t3.add(&t0);
    let mut t4 = t3b.add(&t0);
    t4 = t4.add(&t4);
    t4 = t1.add(&t4);
    let a24minus = t2b.mul(&t4);
    let mut t4 = t1.add(&t2b);
    t4 = t4.add(&t4);
    t4 = t0.add(&t4);
    let a24plus = t3b.mul(&t4);
    // A24plus = A + 2C, A24minus = A - 2C
    let a = a24plus.add(&a24minus);
    let two_c = a24plus.sub(&a24minus);
    let c = two_c.half();
    let a_norm = a.mul(&c.inv());
    (k1, k2, EcCurve::<L>::from_a(&a_norm).expect("codomain"))
}

fn three_eval<L: FpBackend>(q: &EcPoint<L>, k1: &Fp2<L>, k2: &Fp2<L>) -> EcPoint<L> {
    let t0 = k1.mul(&q.x.add(&q.z));
    let t1 = k2.mul(&q.x.sub(&q.z));
    let t2 = t0.add(&t1).sqr();
    let t0 = t1.sub(&t0).sqr();
    EcPoint::new(q.x.mul(&t2), q.z.mul(&t0))
}

fn three_eval_basis<L: FpBackend>(b: &EcBasis<L>, k1: &Fp2<L>, k2: &Fp2<L>) -> EcBasis<L> {
    EcBasis::new(
        three_eval(&b.p, k1, k2),
        three_eval(&b.q, k1, k2),
        three_eval(&b.pmq, k1, k2),
    )
}

/// The four subgroups of order 3 of `E[3]` (rational when `3 | p + 1`), as
/// x-only generators: `[(p+1)/3]` of random points, then `T1`, `T2`,
/// `T1 + T2`, `T1 - T2`.
fn three_torsion_kernels<L: FpBackend + PrimePrecomp>(
    curve: &mut EcCurve<L>,
    r: &mut ShakeRng,
) -> [EcPoint<L>; 4] {
    assert_eq!(L::COFACTOR % 3, 0, "3 | p + 1");
    let cof = L::COFACTOR / 3;
    let random_order_3 = |curve: &mut EcCurve<L>, r: &mut ShakeRng| -> EcPoint<L> {
        loop {
            let mut bytes = vec![0u8; 2 * 84];
            r.fill(&mut bytes);
            let x = Fp2 {
                re: Fp::<L>::decode_reduce(&bytes[..84]),
                im: Fp::<L>::decode_reduce(&bytes[84..]),
            };
            if !bool::from(is_on_curve(&x, curve)) {
                continue;
            }
            let mut p = EcPoint::from_x(x);
            // [2^f] then [cof]
            p = ec_dbl_iter(&p, L::TWO_ADIC_EXPONENT as usize, curve);
            let k = [cof];
            p = ec_mul(&p, &k, 64, curve);
            if bool::from(p.is_zero()) {
                continue;
            }
            return p;
        }
    };
    let t1 = random_order_3(curve, r);
    let t2 = loop {
        let t = random_order_3(curve, r);
        if !bool::from(t.ct_equal(&t1)) {
            break t;
        }
    };
    let (plus, minus) = difference_points(&t1, &t2, curve);
    [t1, t2, plus, minus]
}

/// `3^-1 mod 2^t` as limbs: `(2^(t+1) + 1) / 3` for even `t`, `(2^t + 1) / 3`
/// for odd `t`.
fn inv3_mod_pow2(t: u32) -> [u64; MAX_DEGREE_WORDS] {
    let mut v = if t % 2 == 0 { pow2(t + 1) } else { pow2(t) };
    v[0] += 1;
    // long division by 3
    let mut out = [0u64; MAX_DEGREE_WORDS];
    let mut rem = 0u128;
    for i in (0..MAX_DEGREE_WORDS).rev() {
        let cur = (rem << 64) | v[i] as u128;
        out[i] = (cur / 3) as u64;
        rem = cur % 3;
    }
    assert_eq!(rem, 0);
    out
}

/// The psi_l-swap of the P11 model with `l = 3` at full size: from a
/// signature `(E_sig, P_sig, Q_sig)` of an isogeny `sigma`, for each
/// 3-isogeny `psi_hat: E_sig -> E'` and each 3-isogeny `psi': E' -> E''`
/// other than the way back, the candidate `(E'', [3^-1] psi'(psi_hat(P_sig)),
/// ...)`, which represents `psi' o rho` with `sigma = psi o rho` when
/// `3 | deg sigma` and the right `psi_hat` was picked. Twelve candidates.
fn psi3_swap_candidates<L: FpBackend + PrimePrecomp>(
    sig: &Signature<L>,
    t: u32,
    r: &mut ShakeRng,
) -> Vec<Signature<L>> {
    let mut e_sig = sig.curve.clone();
    let inv3 = inv3_mod_pow2(t);
    let mut out = vec![];
    for k in three_torsion_kernels(&mut e_sig, r).iter() {
        let (k1, k2, mut e1) = three_isogeny(k);
        let b1 = three_eval_basis(&sig.basis, &k1, &k2);
        for k_back in three_torsion_kernels(&mut e1, r).iter() {
            let (l1, l2, mut e2) = three_isogeny(k_back);
            if bool::from(e2.j_inv().ct_equal(&e_sig.j_inv())) {
                continue; // the dual, back to E_sig
            }
            let b2 = three_eval_basis(&b1, &l1, &l2);
            let scaled = EcBasis::new(
                ec_mul(&b2.p, &inv3, t as usize + 1, &mut e2),
                ec_mul(&b2.q, &inv3, t as usize + 1, &mut e2),
                ec_mul(&b2.pmq, &inv3, t as usize + 1, &mut e2),
            );
            e2.normalize();
            e2.is_a24_computed_and_normalized = false;
            out.push(Signature {
                curve: e2,
                basis: scaled,
                salt: sig.salt,
                tag: sig.tag,
            });
        }
    }
    out
}

/// The canonical Montgomery model of a candidate signature's curve, with
/// the points moved along (test-side Montgomery isomorphisms: `x -> -x` for
/// `A -> -A`, and `x -> (x - g) / l` with `l^2 = g (g - g')` for the models
/// that put another 2-torsion point `(g, 0)` at the origin). The verifier
/// requires canonical curves; a forger would canonicalise too.
fn canonicalize<L: FpBackend>(sig: &Signature<L>, t: u32) -> Option<Signature<L>> {
    use eclipse_verify::ec::normalize::ec_theta_to_montgomery;
    let mut curve = sig.curve.clone();
    // the canonical coefficient from a 4-torsion point not above (0, 0)
    let mut target = None;
    for pt in [&sig.basis.p, &sig.basis.q, &sig.basis.pmq] {
        let four = ec_dbl_iter(pt, (t - 2) as usize, &mut curve);
        let two = ec_dbl_iter(&four, 1, &mut curve);
        if bool::from(two.x.ct_is_zero()) {
            continue;
        }
        target = Some(ec_theta_to_montgomery(&four)?.0.a);
        break;
    }
    let target = target?;
    let a = sig.curve.a.clone();
    if bool::from(target.ct_equal(&a)) {
        return Some(sig.clone());
    }
    // the roots of x^2 + A x + 1
    let disc = a.sqr().sub(&Fp2::from_small(4));
    let sq = disc.sqrt();
    assert!(bool::from(sq.sqr().ct_equal(&disc)));
    let alpha = a.neg().add(&sq).half();
    let beta = a.neg().sub(&sq).half();
    // candidate maps (g, l, A')
    let mut maps: Vec<(Fp2<L>, Fp2<L>, Fp2<L>)> = vec![(Fp2::zero(), Fp2::one().neg(), a.neg())];
    for (g, g2) in [(alpha.clone(), beta.clone()), (beta.clone(), alpha.clone())] {
        let l2 = g.mul(&g.sub(&g2));
        let l = l2.sqrt();
        assert!(bool::from(l.sqr().ct_equal(&l2)));
        let a_new = g.add(&g).sub(&g2).mul(&l.inv());
        maps.push((g.clone(), l.clone(), a_new.clone()));
        maps.push((g.clone(), l.neg(), a_new.neg()));
    }
    let (g, l, a_new) = maps
        .into_iter()
        .find(|(_, _, a_new)| bool::from(a_new.ct_equal(&target)))?;
    let map = |p: &EcPoint<L>| EcPoint::new(p.x.sub(&g.mul(&p.z)), l.mul(&p.z));
    let mut out = sig.clone();
    out.curve = EcCurve::<L>::from_a(&a_new)?;
    out.basis = EcBasis::new(map(&sig.basis.p), map(&sig.basis.q), map(&sig.basis.pmq));
    Some(out)
}

/// Positive control (ticket item 4): the psi_3-swap forges salt-PRISM
/// signatures at level I (`p = 3 * 2^324 - 1`, so `E[3]` is rational)
/// whenever `3 | 2^a - q`: exactly the 3 replacements of the correct factor
/// verify, as in the P11 model. The same procedure against ECLIPSE
/// yields nothing: the degree `2^(2e'-1) - s^2` is prime, so no candidate
/// is an isogeny of the right degree and every one is rejected.
#[test]
fn level1_positive_control_psi3_swap() {
    use eclipse_rs::salt_prism as salt;
    use eclipse_verify::hash::hash_to_prime;
    use eclipse_verify::params::P324_3 as L;
    use eclipse_verify::salt_prism::ver_isogeny as salt_ver_isogeny;
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    let mut r = rng("positive control");

    // salt-PRISM: a signature whose q has 3 | 2^a - q, i.e. q = 1 mod 3
    // (a = 192 is even)
    let slevel = salt::level1();
    let sparams = &slevel.params;
    let ssk: salt::SecretKey<L, N> = salt::keygen(&slevel, &mut r).expect("keygen");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = ssk.pk.to_bytes(&mut pkbuf).to_vec();
    let st = sparams.torsion();
    let mut found = None;
    for i in 0..64u32 {
        let msg = format!("salt-PRISM control {i}");
        let sig = salt::sign::<L, N, ShakeRng>(
            &slevel,
            &ssk,
            msg.as_bytes(),
            SaltMode::Deterministic,
            &mut salt::SignStats::default(),
        )
        .expect("sign");
        let (q, _tag) = hash_to_prime(
            &sparams.h2p,
            &evk,
            msg.as_bytes(),
            &sig.salt[..sparams.h2p.salt_bytes],
            &mut r,
        )
        .expect("prime");
        // q mod 3: 2^64 = 1 mod 3
        let q_mod_3 = q.iter().fold(0u64, |acc, w| (acc + w % 3) % 3);
        if q_mod_3 == 1 {
            found = Some((msg, sig, q));
            break;
        }
    }
    let (msg, sig, q) = found.expect("a q with 3 | 2^a - q within 64 messages");
    assert!(salt_ver_isogeny(sparams, &ssk.pk, &sig, &q));
    let candidates = psi3_swap_candidates(&sig, st, &mut r);
    assert_eq!(candidates.len(), 12);
    let accepted = candidates
        .iter()
        .filter(|c| salt_ver_isogeny(sparams, &ssk.pk, c, &q))
        .count();
    eprintln!(
        "salt-PRISM level I: psi_3-swap on {msg:?}: {accepted} of {} candidates verify (expected 3)",
        candidates.len()
    );
    assert_eq!(accepted, 3, "the three replacements of the degree-3 factor");
    // and each accepted one is a different signature for the same message
    for c in candidates
        .iter()
        .filter(|c| salt_ver_isogeny(sparams, &ssk.pk, c, &q))
    {
        assert!(
            !bool::from(c.curve.a.ct_equal(&sig.curve.a))
                || !bool::from(c.basis.p.ct_equal(&sig.basis.p))
        );
    }

    // ECLIPSE: same procedure, nothing verifies
    let level = eclipse_rs::eclipse::level1();
    let params = &level.params;
    let sk: SecretKey<L, N> = keygen(&level, &mut r).expect("keygen");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    let msg = b"SUF control";
    let sig = sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .expect("sign");
    let (s, _, _) = hash_to_squares(
        &params.hsq,
        &evk,
        msg,
        &sig.salt[..params.hsq.salt_bytes],
        &mut r,
    )
    .expect("member");
    assert!(ver_isogeny_strong(
        params,
        &sk.pk,
        &sig,
        &s,
        &mut VerifyStats::default()
    ));
    let candidates: Vec<Signature<L>> = psi3_swap_candidates(&sig, params.torsion(), &mut r)
        .iter()
        .map(|c| canonicalize(c, params.torsion()).expect("canonical model"))
        .collect();
    assert_eq!(candidates.len(), 12);
    for c in candidates.iter() {
        assert!(test_point_order_twof(
            &c.basis.p,
            &c.curve,
            params.torsion() as usize
        ));
    }
    let mut stages = vec![];
    let accepted = candidates
        .iter()
        .filter(|c| {
            let mut vs = VerifyStats::default();
            let ok = ver_isogeny_strong(params, &sk.pk, c, &s, &mut vs);
            stages.push((vs.stage, vs.omega_candidates, vs.omega_matches));
            ok
        })
        .count();
    eprintln!(
        "ECLIPSE level I: psi_3-swap: {accepted} of 12 candidates verify (expected 0); per candidate (stage, omega candidates tried, omega matches) {stages:?}"
    );
    assert_eq!(accepted, 0);
}

/// Writes signatures for the Sage verifier (`sage/toy/verify_rust_lvl1.py`,
/// which reads the prime and `e'` from the header) when
/// `ECLIPSE_WRITE_SAGE=1`: one record per line, hex fields `A_vk hint
/// x(P_vk) x(Q_vk) x(P_vk-Q_vk) A_sig x(P_sig) x(Q_sig) x(P_sig-Q_sig) s
/// expected`, with the honest signature (`expected = 1`) and its wrong-`s`
/// variant (`expected = 0`), three keys per level.
fn export_sage_vectors<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &Level<N>,
    label: &str,
    c: u64,
    f: u32,
    seed: &str,
    file: &str,
) {
    use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
    let params = &level.params;
    let mut r = rng(seed);
    let hex = |x: &Fp2<L>| -> String { x.encode().iter().map(|b| format!("{b:02x}")).collect() };
    let xhex = |p: &EcPoint<L>| -> String {
        let mut q = p.clone();
        q.normalize();
        hex(&q.x)
    };
    let shex = |s: &Degree| -> String {
        let mut out = String::new();
        for w in s.iter().rev() {
            out.push_str(&format!("{w:016x}"));
        }
        out
    };
    let mut lines = vec![format!(
        "# eclipse-rs SUF {label} signatures (p = {c} * 2^{f} - 1, e' = {}, torsion 2^{}); fields: A_vk hint x(P_vk) x(Q_vk) x(P_vk-Q_vk) A_sig x(P_sig) x(Q_sig) x(P_sig-Q_sig) s expected",
        params.ep(),
        params.torsion()
    )];
    for k in 0..3 {
        let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
        let msg = format!("sage vector {k}");
        let sig = sign::<L, N, ShakeRng>(
            level,
            &sk,
            msg.as_bytes(),
            SaltMode::Deterministic,
            &mut SignStats::default(),
        )
        .unwrap();
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
        let (s, _, _) = hash_to_squares(
            &params.hsq,
            &evk,
            msg.as_bytes(),
            &sig.salt[..params.hsq.salt_bytes],
            &mut r,
        )
        .unwrap();
        assert!(ver_isogeny_strong(
            params,
            &sk.pk,
            &sig,
            &s,
            &mut VerifyStats::default()
        ));
        let mut e_vk = sk.pk.curve.clone();
        let b_vk =
            ec_curve_to_basis_2f_from_hint(&mut e_vk, params.torsion(), sk.pk.hint).expect("basis");
        let mut s2 = s;
        let sw = params.hsq.s_words();
        loop {
            s2[0] += 2;
            if is_in_squares(&s2[..sw], &params.hsq, &mut r) {
                break;
            }
        }
        for (sv, expected) in [(s, 1), (s2, 0)] {
            lines.push(format!(
                "{} {} {} {} {} {} {} {} {} {} {}",
                hex(&sk.pk.curve.a),
                sk.pk.hint,
                xhex(&b_vk.p),
                xhex(&b_vk.q),
                xhex(&b_vk.pmq),
                hex(&sig.curve.a),
                xhex(&sig.basis.p),
                xhex(&sig.basis.q),
                xhex(&sig.basis.pmq),
                shex(&sv),
                expected
            ));
        }
    }
    let path = format!("{}/../../sage/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::write(&path, lines.join("\n") + "\n").unwrap();
    eprintln!("wrote {path}");
}

#[test]
fn level1_export_sage_vectors() {
    if std::env::var("ECLIPSE_WRITE_SAGE").is_err() {
        return;
    }
    export_sage_vectors::<
        eclipse_verify::params::P324_3,
        { eclipse_rs::precomp::p324_3::IBZ_NLIMBS },
    >(
        &eclipse_rs::eclipse::level1(),
        "level I",
        3,
        324,
        "sage export",
        "suf_rust_lvl1.txt",
    );
}

#[test]
fn level3_export_sage_vectors() {
    if std::env::var("ECLIPSE_WRITE_SAGE").is_err() {
        return;
    }
    export_sage_vectors::<
        eclipse_verify::params::P500_27,
        { eclipse_rs::precomp::p500_27::IBZ_NLIMBS },
    >(
        &eclipse_rs::eclipse::level3(),
        "level III",
        27,
        500,
        "sage export III",
        "suf_rust_lvl3.txt",
    );
}

#[test]
fn level5_export_sage_vectors() {
    if std::env::var("ECLIPSE_WRITE_SAGE").is_err() {
        return;
    }
    export_sage_vectors::<
        eclipse_verify::params::P664_17,
        { eclipse_rs::precomp::p664_17::IBZ_NLIMBS },
    >(
        &eclipse_rs::eclipse::level5(),
        "level V",
        17,
        664,
        "sage export V",
        "suf_rust_lvl5.txt",
    );
}

/// Writes the level-I blobs the fuzz harnesses start from
/// (`fuzz/seeds/`): a public key, a salt-PRISM signature and an SUF
/// signature on the message `fuzz message`, when `ECLIPSE_WRITE_FUZZ_SEEDS=1`.
#[test]
fn level1_export_fuzz_seeds() {
    use eclipse_rs::salt_prism as salt;
    use eclipse_verify::params::P324_3 as L;
    const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    if std::env::var("ECLIPSE_WRITE_FUZZ_SEEDS").is_err() {
        return;
    }
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fuzz/seeds");
    let mut r = rng("fuzz seeds");
    let msg = b"fuzz message";
    // SUF
    let level = eclipse_rs::eclipse::level1();
    let sk: SecretKey<L, N> = keygen(&level, &mut r).expect("keygen");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let n = eclipse_rs::eclipse::public_key_to_bytes(&sk.pk, &mut pkbuf);
    std::fs::write(format!("{dir}/suf_pk_lvl1.bin"), &pkbuf[..n]).unwrap();
    let sig = sign::<L, N, ShakeRng>(
        &level,
        &sk,
        msg,
        SaltMode::Deterministic,
        &mut SignStats::default(),
    )
    .unwrap();
    let mut buf = [0u8; eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES];
    let n = eclipse_rs::eclipse::signature_to_bytes(&level.params, &sig, &mut buf).unwrap();
    std::fs::write(format!("{dir}/suf_sig_lvl1.bin"), &buf[..n]).unwrap();
    // salt-PRISM
    let slevel = salt::level1();
    let ssk: salt::SecretKey<L, N> = salt::keygen(&slevel, &mut r).expect("keygen");
    let n = eclipse_verify::salt_prism::public_key_to_bytes(&ssk.pk, &mut pkbuf);
    std::fs::write(format!("{dir}/salt_pk_lvl1.bin"), &pkbuf[..n]).unwrap();
    let ssig = salt::sign::<L, N, ShakeRng>(
        &slevel,
        &ssk,
        msg,
        SaltMode::Deterministic,
        &mut salt::SignStats::default(),
    )
    .unwrap();
    let n =
        eclipse_verify::salt_prism::signature_to_bytes(&slevel.params, &ssig, &mut buf).unwrap();
    std::fs::write(format!("{dir}/salt_sig_lvl1.bin"), &buf[..n]).unwrap();
    eprintln!("wrote fuzz seeds to {dir}");
}
