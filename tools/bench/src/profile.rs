//! Phase profile of signing and verification (P19 A1/A2): the signing
//! pipeline of `eclipse_rs::salt_prism::sign` and `eclipse_rs::eclipse::sign` is
//! replayed phase by phase with the public building blocks, on the same
//! deterministic signing stream the real signer uses, so the phase
//! cycles add up to the real `sign` (measured separately, last row).
//! Verification is split into decoding (with its own sub-phases), the
//! hash membership test and the isogeny check.

use crate::{rdtsc, rng, Sample};
use eclipse_rs::id2iso::{
    endomorphism_application_even_basis, ideal_to_isogeny_qlapoty, matrix_application_even_basis,
    Id2IsoStats,
};
use eclipse_rs::mp::{Ibz, ShakeRng};
use eclipse_rs::quat::{QuatAlgElem, QuatIdeal};
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::{ec_curve_to_basis_2f_from_hint, ec_curve_to_basis_2f_to_hint};
use eclipse_verify::ec::pairing::weil;
use eclipse_verify::ec::point::{ec_dbl_iter, ec_dbl_iter_basis, ec_mul, test_basis_order_twof};
use eclipse_verify::ec::EcCurve;
use eclipse_verify::ec::MAX_ORDER_WORDS;
use eclipse_verify::fp::FpBackend;
use eclipse_verify::hash::signing_rng_deterministic;
use eclipse_verify::precomp::PrimePrecomp;
use eclipse_verify::salt_prism::encode::inv_mod_2exp;
use eclipse_verify::theta::chain::theta_chain_compute_and_eval;
use eclipse_verify::theta::{
    ChainMode, ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints,
};
use std::collections::BTreeMap;

/// Ordered phase samples.
pub struct Phases {
    order: Vec<String>,
    samples: BTreeMap<String, Sample>,
}

impl Phases {
    fn new() -> Self {
        Self {
            order: vec![],
            samples: BTreeMap::new(),
        }
    }
    fn time<T>(&mut self, name: &str, f: impl FnOnce() -> T) -> T {
        if !self.samples.contains_key(name) {
            self.order.push(name.to_string());
            self.samples.insert(name.to_string(), Sample::new());
        }
        let c0 = rdtsc();
        let out = f();
        let c1 = rdtsc();
        self.samples.get_mut(name).unwrap().cycles.push(c1 - c0);
        out
    }
    fn rows(&mut self, prefix: &str, out: &mut Vec<String>) {
        // `ECLIPSE_BENCH_DUMP=<path>`: append every raw sample as
        // `scheme,phase,run,cycles` (the paper's figure scripts read it).
        if let Ok(path) = std::env::var("ECLIPSE_BENCH_DUMP") {
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&path)
                .expect("ECLIPSE_BENCH_DUMP path");
            for name in &self.order {
                for (i, c) in self.samples[name].cycles.iter().enumerate() {
                    writeln!(f, "{prefix},{name},{i},{c}").expect("dump write");
                }
            }
        }
        for name in &self.order {
            let s = self.samples.get_mut(name).unwrap();
            s.cycles.sort_unstable();
            let n = s.cycles.len();
            let med = s.cycles[n / 2] as f64 / 1e6;
            let mean = s.cycles.iter().sum::<u64>() as f64 / n as f64 / 1e6;
            let min = s.cycles[0] as f64 / 1e6;
            let max = s.cycles[n - 1] as f64 / 1e6;
            out.push(format!(
                "| {prefix} | {name} | {n} | {med:.2} | {mean:.2} | {min:.2} | {max:.2} |"
            ));
        }
    }
}

pub fn header() -> Vec<String> {
    vec![
        "| scheme | phase | runs | median Mcycles | mean Mcycles | min | max |".to_string(),
        "|---|---|---|---|---|---|---|".to_string(),
    ]
}

/// salt-PRISM: signing phases, then verification phases.
pub fn profile_salt<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &eclipse_rs::salt_prism::Level<N>,
    name: &str,
    runs: usize,
    out: &mut Vec<String>,
) {
    use eclipse_rs::salt_prism::{
        keygen, sign, SecretKey, SignStats, MAX_PUBLICKEY_BYTES, MAX_SECRETKEY_BYTES,
    };
    use eclipse_verify::hash::{hash_to_prime, sample_salt_and_prime, MAX_SALT_BYTES};
    use eclipse_verify::salt_prism::encode::{coefficient_bytes, fp2_bytes, MAX_SIGNATURE_BYTES};
    use eclipse_verify::salt_prism::{
        signature_from_bytes, signature_to_bytes, ver_isogeny, verify, Signature, EXTRA_TORSION,
    };
    let (params, alg, act) = (&level.params, &level.alg, &level.act);
    let a = params.a();
    let t = params.torsion();
    let f = L::TWO_ADIC_EXPONENT;
    let words = params.h2p.words();
    let mut r = rng(name);
    let mut ph = Phases::new();
    let mut vr = rng("verifier");
    let mut vph = Phases::new();
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    for i in 0..runs {
        let msg = format!("{name} profile {i}");
        let msg = msg.as_bytes();
        // ---- signing, phase by phase on the signing stream
        let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
        let mut srng: ShakeRng = ph.time("sign: signing stream (SHAKE of sk || msg)", || {
            signing_rng_deterministic(sk.to_bytes_with(params, level.fp_bytes, &mut skbuf), msg)
        });
        let mut salt = [0u8; MAX_SALT_BYTES];
        let sb = params.h2p.salt_bytes;
        let (q, tag, _att) = ph.time("sign: hash-to-prime loop (salt draws, MR on q)", || {
            sample_salt_and_prime(&params.h2p, &evk, msg, &mut salt[..sb], &mut srng).unwrap()
        });
        let (n, q_int) = ph.time("sign: N = q (2^a - q), gcd with n(I_sk)", || {
            let mut q_int = Ibz::<N>::from_digits(&q[..words]);
            q_int.set_bound(a as i32 + 1);
            let two_a = Ibz::<N>::one().mul_2exp(a);
            let mut n = q_int.mul(&two_a.sub(&q_int));
            n.set_bound(2 * a as i32);
            assert!(n.gcd(&sk.secret_ideal.norm).is_one());
            (n, q_int)
        });
        let one = QuatAlgElem::<N>::set(1, 1, 0, 0, 0);
        let (ichall, split) = ph.time("sign: RandomIdealGivenNorm (arbitrary odd norm N)", || {
            QuatIdeal::random_given_arbitrary_odd_norm(&n, &one, alg, &mut srng).unwrap()
        });
        let inter = ph.time("sign: intersect_o0 (I_chall ∩ I_sk)", || {
            QuatIdeal::intersect_o0(&ichall, &sk.secret_ideal, Some(&split))
        });
        let mut st = Id2IsoStats::default();
        let o = ph.time(
            "sign: IdealToIsogeny (Qlapoty + (2^f,2^f)-chain + basis images)",
            || ideal_to_isogeny_qlapoty::<L, N>(&inter, alg, act, &mut srng, &mut st).unwrap(),
        );
        let mut e_sig = o.codomain;
        let mut basis = o.basis;
        ph.time("sign: split-part endomorphism on the basis images", || {
            endomorphism_application_even_basis(&mut basis, &e_sig, &split, f, true, alg, act)
                .unwrap()
        });
        let (curve, basis) = ph.time(
            "sign: q^-1 M_sk, matrix application, reduction to 2^(a+2)",
            || {
                let two_t = Ibz::<N>::one().mul_2exp(t);
                let t_inv = q_int.invmod(&two_t).unwrap();
                let mut mat = sk.msk;
                for row in mat.0.iter_mut() {
                    for x in row.iter_mut() {
                        *x = x.mul(&t_inv).modulo(&two_t);
                    }
                }
                matrix_application_even_basis(&mut basis, &e_sig, &mut mat, f, true).unwrap();
                let b = ec_dbl_iter_basis(&basis, (f - t) as usize, &mut e_sig);
                e_sig.normalize();
                e_sig.is_a24_computed_and_normalized = false;
                (e_sig, b)
            },
        );
        let sig = Signature {
            curve,
            basis,
            salt,
            tag,
        };
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let sn = ph.time(
            "sign: encode (hint, 2-adic dlog of the points, matrix normalisation)",
            || signature_to_bytes(params, &sig, &mut buf).unwrap(),
        );
        // the real signer, for reconciliation
        let sig2 = ph.time("sign: total, eclipse_rs::salt_prism::sign", || {
            sign::<L, N, ShakeRng>(
                level,
                &sk,
                msg,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .unwrap()
        });
        let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
        let sn2 = signature_to_bytes(params, &sig2, &mut buf2).unwrap();
        assert_eq!(&buf[..sn], &buf2[..sn2], "replayed pipeline matches sign");

        // ---- verification
        let bytes = &buf[..sn];
        let pk = sk.pk.clone();
        // decoder sub-phases (what signature_from_bytes does internally)
        {
            let fp = fp2_bytes::<L>();
            let a_fp2 = eclipse_verify::fp::Fp2::<L>::decode(&bytes[..fp]).unwrap();
            let mut curve = EcCurve::<L>::from_a(&a_fp2).unwrap();
            let (_, canonical_hint) = vph.time(
                "decode: canonical hint recomputation (TorsionBasisToHint)",
                || ec_curve_to_basis_2f_to_hint(&mut curve.clone(), f, t).expect("basis"),
            );
            assert_eq!(canonical_hint, bytes[fp]);
            let b = vph.time("decode: basis from hint + order test", || {
                let b =
                    ec_curve_to_basis_2f_from_hint(&mut curve, t, canonical_hint).expect("basis");
                assert!(test_basis_order_twof(&b, &curve, t as usize));
                b
            });
            let _ = (b, coefficient_bytes(params));
        }
        let dec = vph.time(
            "decode: total, signature_from_bytes (incl. 3 biscalar mults + order test)",
            || signature_from_bytes::<L>(params, bytes).unwrap(),
        );
        let (q_v, _tag) = vph.time(
            "verify: hash-to-prime membership (22/39/55 MR rounds on q)",
            || hash_to_prime(&params.h2p, &evk, msg, &dec.salt[..sb], &mut vr).unwrap(),
        );
        // VerIsogeny sub-phases (what ver_isogeny does internally)
        {
            let mut e_vk = pk.curve.clone();
            let mut e_sig = EcCurve::<L>::from_a(&dec.curve.a).unwrap();
            let b_vk = vph.time("verisogeny: E_vk basis from hint + 2 order tests", || {
                let b = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint).expect("basis");
                assert!(test_basis_order_twof(&b, &e_vk, t as usize));
                assert!(test_basis_order_twof(&dec.basis, &e_sig, t as usize));
                b
            });
            let (p4, q4, pmq4) = (
                ec_dbl_iter(&b_vk.p, EXTRA_TORSION as usize, &mut e_vk),
                ec_dbl_iter(&b_vk.q, EXTRA_TORSION as usize, &mut e_vk),
                ec_dbl_iter(&b_vk.pmq, EXTRA_TORSION as usize, &mut e_vk),
            );
            let push = [
                ThetaCouplePoint::on_e1(p4.clone()),
                ThetaCouplePoint::on_e1(q4.clone()),
                ThetaCouplePoint::on_e1(pmq4.clone()),
            ];
            e_sig.normalize_curve_and_a24();
            let mut e12 = ThetaCoupleCurve {
                e1: e_vk.clone(),
                e2: e_sig,
            };
            let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &dec.basis);
            let o = vph.time("verisogeny: (2^a,2^a)-chain with 3 pushed points", || {
                theta_chain_compute_and_eval(a as u16, &mut e12, &ker, &push, ChainMode::Verify)
                    .unwrap()
            });
            let mut e1 = o.codomain.e1;
            let img = |i: usize| o.images[i].as_ref().map(|c| c.p1.clone()).unwrap();
            let (p1, q1, pmq1) = (img(0), img(1), img(2));
            vph.time("verisogeny: 2 Weil pairings at 2^a + degree check", || {
                let _e_vk = weil(a, &p4, &q4, &pmq4, &mut e_vk);
                let _e_p = weil(a, &p1, &q1, &pmq1, &mut e1);
            });
        }
        let ok = vph.time("verisogeny: total, ver_isogeny", || {
            ver_isogeny(params, &pk, &dec, &q_v)
        });
        assert!(ok);
        let ok = vph.time("verify: total, decode + verify", || {
            let d = signature_from_bytes::<L>(params, bytes).unwrap();
            verify(params, &pk, &d, msg, &mut vr)
        });
        assert!(ok);
    }
    ph.rows(name, out);
    vph.rows(name, out);
}

/// ECLIPSE: signing phases, then verification phases.
pub fn profile_suf<L: FpBackend + PrimePrecomp, const N: usize>(
    level: &eclipse_rs::eclipse::Level<N>,
    name: &str,
    runs: usize,
    out: &mut Vec<String>,
) {
    use eclipse_rs::eclipse::{
        keygen, sign, SecretKey, SignStats, MAX_PUBLICKEY_BYTES, MAX_SECRETKEY_BYTES,
    };
    use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
    use eclipse_verify::eclipse::{
        signature_from_bytes, signature_to_bytes, ver_isogeny_strong, verify, Signature,
        VerifyStats,
    };
    use eclipse_verify::hash::MAX_SALT_BYTES;
    use eclipse_verify::hsquares::{hash_to_squares, sample_salt_and_squares, squares_degree};
    use eclipse_verify::salt_prism::encode::fp2_bytes;
    let (params, alg, act) = (&level.params, &level.alg, &level.act);
    let ep = params.ep();
    let t = params.torsion();
    let f = L::TWO_ADIC_EXPONENT;
    let sw = params.hsq.s_words();
    let dw = params.hsq.degree_words();
    let mut r = rng(name);
    let mut ph = Phases::new();
    let mut vr = rng("verifier");
    let mut vph = Phases::new();
    let sk: SecretKey<L, N> = keygen(level, &mut r).expect("keygen");
    let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
    let evk = sk.pk.to_bytes(&mut pkbuf).to_vec();
    for i in 0..runs {
        let msg = format!("{name} profile {i}");
        let msg = msg.as_bytes();
        let mut skbuf = [0u8; MAX_SECRETKEY_BYTES];
        let mut srng: ShakeRng = ph.time("sign: signing stream (SHAKE of sk || msg)", || {
            signing_rng_deterministic(sk.to_bytes_torsion(t, level.fp_bytes, &mut skbuf), msg)
        });
        let mut salt = [0u8; MAX_SALT_BYTES];
        let sb = params.hsq.salt_bytes;
        let (s, _d, tag, _att) = ph.time("sign: Hsquares loop (salt draws, MR on d)", || {
            sample_salt_and_squares(&params.hsq, &evk, msg, &mut salt[..sb], &mut srng).unwrap()
        });
        let d_int = ph.time("sign: d = 2^(2e'-1) - s^2, gcd with n(I_sk)", || {
            let d = squares_degree(&params.hsq, &s[..sw]);
            let mut d_int = Ibz::<N>::from_digits(&d[..dw]);
            d_int.set_bound(2 * ep as i32); // the signer's public bound (squares_degree_int)
            assert!(d_int.gcd(&sk.secret_ideal.norm).is_one());
            d_int
        });
        let ichall = ph.time("sign: RandomIdealGivenNorm (prime norm d)", || {
            QuatIdeal::random_given_prime_norm_exact(&d_int, alg, &mut srng).unwrap()
        });
        let inter = ph.time("sign: intersect_o0 (I_chall ∩ I_sk)", || {
            QuatIdeal::intersect_o0(&ichall, &sk.secret_ideal, None)
        });
        let mut st = Id2IsoStats::default();
        let o = ph.time(
            "sign: IdealToIsogeny (Qlapoty + (2^f,2^f)-chain + basis images)",
            || ideal_to_isogeny_qlapoty::<L, N>(&inter, alg, act, &mut srng, &mut st).unwrap(),
        );
        let mut e_sig = o.codomain;
        let mut basis = o.basis;
        let (curve, basis) = ph.time(
            "sign: s^-1 M_sk, matrix application, reduction to 2^(e'+2)",
            || {
                let two_t = Ibz::<N>::one().mul_2exp(t);
                let mut s_int = Ibz::<N>::from_digits(&s[..sw]);
                s_int.set_bound(ep as i32);
                let t_inv = s_int.invmod(&two_t).unwrap();
                let mut mat = sk.msk;
                for row in mat.0.iter_mut() {
                    for x in row.iter_mut() {
                        *x = x.mul(&t_inv).modulo(&two_t);
                    }
                }
                matrix_application_even_basis(&mut basis, &e_sig, &mut mat, f, true).unwrap();
                let b = ec_dbl_iter_basis(&basis, (f - t) as usize, &mut e_sig);
                e_sig.normalize();
                e_sig.is_a24_computed_and_normalized = false;
                (e_sig, b)
            },
        );
        let sig = Signature {
            curve,
            basis,
            salt,
            tag,
        };
        let mut buf = [0u8; MAX_SIGNATURE_BYTES];
        let sn = ph.time(
            "sign: encode (hint, 2-adic dlog of the points, matrix normalisation)",
            || signature_to_bytes(params, &sig, &mut buf).unwrap(),
        );
        let sig2 = ph.time("sign: total, eclipse_rs::eclipse::sign", || {
            sign::<L, N, ShakeRng>(
                level,
                &sk,
                msg,
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .unwrap()
        });
        let mut buf2 = [0u8; MAX_SIGNATURE_BYTES];
        let sn2 = signature_to_bytes(params, &sig2, &mut buf2).unwrap();
        assert_eq!(&buf[..sn], &buf2[..sn2], "replayed pipeline matches sign");

        // ---- verification
        let bytes = &buf[..sn];
        let pk = sk.pk.clone();
        {
            let fp = fp2_bytes::<L>();
            let a_fp2 = eclipse_verify::fp::Fp2::<L>::decode(&bytes[..fp]).unwrap();
            let mut curve = EcCurve::<L>::from_a(&a_fp2).unwrap();
            let (_, canonical_hint) = vph.time(
                "decode: canonical hint recomputation (TorsionBasisToHint)",
                || ec_curve_to_basis_2f_to_hint(&mut curve.clone(), f, t).expect("basis"),
            );
            assert_eq!(canonical_hint, bytes[fp]);
            let b = vph.time("decode: basis from hint + order test", || {
                let b =
                    ec_curve_to_basis_2f_from_hint(&mut curve, t, canonical_hint).expect("basis");
                assert!(test_basis_order_twof(&b, &curve, t as usize));
                b
            });
            // P21 lever 1: the fourth coefficient's determinant, by parts (P25)
            vph.time(
                "decode: determinant, total (E_vk basis + order test, 2 Weil pairings, 2 inversions, F_p^2 2-adic dlog)",
                || {
                    eclipse_verify::eclipse::encode::determinant_mod_2t(params, &pk, &mut curve, &b)
                        .unwrap()
                },
            );
            {
                use eclipse_verify::ec::pairing::{fp2_dlog_2e, weil};
                let mut e_vk = pk.curve.clone();
                let b_vk = vph.time(
                    "decode: determinant, E_vk basis from hint + order test",
                    || {
                        let b =
                            ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint).expect("basis");
                        assert!(test_basis_order_twof(&b, &e_vk, t as usize));
                        b
                    },
                );
                let z_vk = vph.time(
                    "decode: determinant, Weil pairing of the E_vk basis at 2^(e'+2)",
                    || weil(t, &b_vk.p, &b_vk.q, &b_vk.pmq, &mut e_vk),
                );
                let z_sig = vph.time(
                    "decode: determinant, Weil pairing of the E_sig hint basis at 2^(e'+2)",
                    || weil(t, &b.p, &b.q, &b.pmq, &mut curve),
                );
                vph.time("decode: determinant, F_p^2 2-adic dlog, the pre-P25 recursive routine (the fixed-base one is inside the total above)", || {
                    let mut det = [0u64; eclipse_verify::ec::MAX_ORDER_WORDS];
                    fp2_dlog_2e(&mut det[..L::ORDER_WORDS], &z_vk, &z_sig, t).unwrap();
                });
            }
            // the three points of the signature basis from the coefficients
            {
                use eclipse_verify::ec::point::ec_biscalar_mul_verif;
                let w = L::ORDER_WORDS;
                let mut m = [[0u64; eclipse_verify::ec::MAX_ORDER_WORDS]; 3];
                for (row, slot) in m.iter_mut().zip(0..3) {
                    // the three transmitted coefficients, as the decoder reads them
                    let cb = eclipse_verify::eclipse::encode::coefficient_bytes(params);
                    let start = fp + 1 + slot * cb;
                    for (k, chunk) in bytes[start..start + cb].chunks(8).enumerate() {
                        let mut buf = [0u8; 8];
                        buf[..chunk.len()].copy_from_slice(chunk);
                        row[k] = u64::from_le_bytes(buf);
                    }
                }
                let mut e_sig = curve.clone();
                vph.time(
                    "decode: 3 biscalar ladders (variable time, e'+2 bits) on the hint basis",
                    || {
                        for i in 0..3 {
                            let j = (i + 1) % 3;
                            ec_biscalar_mul_verif(
                                &m[i][..w],
                                &m[j][..w],
                                t as usize,
                                &b,
                                &mut e_sig,
                            )
                            .unwrap();
                        }
                    },
                );
                vph.time(
                    "decode: order test of the decoded basis (3 x (e'+2) doublings)",
                    || {
                        assert!(test_basis_order_twof(&b, &e_sig, t as usize));
                    },
                );
            }
        }
        let dec = vph.time(
            "decode: total, signature_from_bytes (incl. determinant, 3 biscalar mults + order test)",
            || signature_from_bytes::<L>(params, &pk, bytes).unwrap(),
        );
        let (s_v, _d, _tag) = vph.time(
            "verify: Hsquares membership (18/28/38 MR rounds on d)",
            || hash_to_squares(&params.hsq, &evk, msg, &dec.salt[..sb], &mut vr).unwrap(),
        );
        {
            use eclipse_verify::hsquares::{hash_to_squares_with, Bases};
            use eclipse_verify::rng::NoRng;
            let s_d = vph.time(
                "verify: Hsquares membership, derived bases (64/96/128 MR rounds on d, no RNG)",
                || {
                    hash_to_squares_with(
                        &params.hsq,
                        &evk[..evk.len() - 1],
                        &evk,
                        msg,
                        &dec.salt[..sb],
                        Bases::Derived,
                        &mut NoRng,
                    )
                    .unwrap()
                },
            );
            assert_eq!(s_d.0, s_v);
        }
        // VerIsogenyStrong sub-phases (what ver_isogeny_strong does
        // internally since P24: the forward chain records its surfaces, the
        // return trip is the dual evaluated through them)
        {
            use eclipse_verify::eclipse::{is_canonical, proj_equal, OMEGA};
            use eclipse_verify::theta::chain::{
                theta_chain_two_stage_recorded, ChainStage, DualCache,
            };
            use eclipse_verify::theta::ThetaPoint;
            let mut e_vk = pk.curve.clone();
            let mut e_sig = EcCurve::<L>::from_a(&dec.curve.a).unwrap();
            let b_vk = vph.time(
                "verisogenystrong: E_vk basis from hint + 2 order tests + 2 canonical checks",
                || {
                    let b = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, pk.hint).expect("basis");
                    assert!(test_basis_order_twof(&b, &e_vk, t as usize));
                    assert!(test_basis_order_twof(&dec.basis, &e_sig, t as usize));
                    assert!(is_canonical(&mut e_vk, &b, t));
                    assert!(is_canonical(&mut e_sig, &dec.basis, t));
                    b
                },
            );
            let push = vph.time(
                "verisogenystrong: scalar checks, 3 ladders by s^-1 mod 2^t (e'+2 bits) on the pushed points",
                || {
                    let mut s_scalar = [0u64; MAX_ORDER_WORDS];
                    s_scalar[..sw].copy_from_slice(&s_v[..sw]);
                    let u = inv_mod_2exp(&s_scalar, t).expect("s odd");
                    let tw = (t as usize).div_ceil(64);
                    [
                        ThetaCouplePoint::on_e1(ec_mul(&b_vk.p, &u[..tw], t as usize, &mut e_vk)),
                        ThetaCouplePoint::on_e1(ec_mul(&b_vk.q, &u[..tw], t as usize, &mut e_vk)),
                        ThetaCouplePoint::on_e1(ec_mul(&b_vk.pmq, &u[..tw], t as usize, &mut e_vk)),
                    ]
                },
            );
            let mut e12 = ThetaCoupleCurve {
                e1: e_vk.clone(),
                e2: e_sig.clone(),
            };
            let ker = ThetaKernelCouplePoints::from_bases(&b_vk, &dec.basis);
            let mut cache = DualCache::<L>::new();
            let (mid, fin): (ChainStage<L>, ChainStage<L>) = vph.time(
                "verisogenystrong: Phi_1, (2^e',2^e')-chain (gluing + e'-1 steps), 3 pushed points, e'-2 null points recorded",
                || {
                    theta_chain_two_stage_recorded(ep as u16, &mut e12, &ker, &push, &mut cache)
                        .unwrap()
                },
            );
            let n_mid = mid.structure.dual_null_point();
            let mut moved: [ThetaPoint<L>; 3] = vph.time(
                "verisogenystrong: omega, null-point check + 3 point moves",
                || {
                    let n_fin = fin.structure.dual_null_point();
                    assert!(proj_equal(&OMEGA.apply(&n_fin), &n_mid));
                    core::array::from_fn(|i| OMEGA.apply(&fin.points[i]))
                },
            );
            vph.time(
                "verisogenystrong: Phi_2_hat by pull-back, e'-2 dual steps on 3 points through the recorded null points",
                || {
                    assert!(cache.all_nonzero());
                    cache.pull_back(&mut moved);
                },
            );
            vph.time(
                "verisogenystrong: dual gluing + 3 comparisons with the bases in the adapted coordinates",
                || {
                    let vk_pts = [&b_vk.p, &b_vk.q, &b_vk.pmq];
                    let sig_pts = [&dec.basis.p, &dec.basis.q, &dec.basis.pmq];
                    for i in 0..3 {
                        let expected = ThetaCouplePoint::new(vk_pts[i].clone(), sig_pts[i].clone());
                        assert!(cache.gluing_dual_equals(&moved[i], &expected));
                    }
                },
            );
        }
        let ok = vph.time(
            "verisogenystrong: total, ver_isogeny_strong (forward chain, pull-back, scalar checks)",
            || ver_isogeny_strong(params, &pk, &dec, &s_v, &mut VerifyStats::default()),
        );
        assert!(ok);
        {
            use eclipse_verify::eclipse::{ver_isogeny_strong_with, Dual};
            let ok = vph.time(
                "verisogenystrong: total, second chain (forward chain, second chain + splitting, scalar checks)",
                || {
                    ver_isogeny_strong_with(
                        params,
                        &pk,
                        &dec,
                        &s_v,
                        Dual::SecondChain,
                        &mut VerifyStats::default(),
                    )
                },
            );
            assert!(ok);
        }
        let ok = vph.time("verify: total, decode + verify", || {
            let d = signature_from_bytes::<L>(params, &pk, bytes).unwrap();
            verify(params, &pk, &d, msg, &mut vr, &mut VerifyStats::default())
        });
        assert!(ok);
    }
    ph.rows(name, out);
    vph.rows(name, out);
}
