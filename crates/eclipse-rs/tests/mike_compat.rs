//! One key in both roles, against MIKE as released (`vendor/mike_rs`, the
//! shared level-I set; ePrint 2026/2312, Section 10). Two MIKE key pairs
//! from the vendored crate, checked against mike_py's record of the same
//! keys (`vectors/mike_<prime>.txt`, written by
//! `sage/mike_compat/mike_record.py`): the walk recomputed here lands on
//! the published curve under MIKE's canonical rule; the re-encoding gives
//! the ECLIPSE public key and the reverse encoding gives MIKE's bytes back;
//! the derivation from each MIKE secret publishes that key, passes `VerKey`
//! and is a function of the secret alone; ten messages per key signed under
//! it verify with the unmodified verifier and fifty negatives per key are
//! rejected; mike_rs's shared secret agrees both ways and with mike_py's.
//! `PRISM_WRITE_MIKE_SAGE=1` writes the signatures for the Sage oracle
//! (`sage/toy/verify_rust_lvl1.py`) to
//! `sage/vectors/mike_rust_<prime>.txt`. The shared set by default, MIKE's
//! rigorous set with `--features mike-compat-rigorous`.
#![cfg(feature = "mike-compat")]

use eclipse_rs::eclipse::{
    public_key_from_bytes, sign, signature_from_bytes, signature_to_bytes, ver_key, PublicKey,
    SecretKey, SignStats, VerifyStats, MAX_PUBLICKEY_BYTES,
};
use eclipse_rs::mike::{kernel_coordinates, onto_e0, secret_key_from_mike, walk_codomain, MikeSet};
use eclipse_rs::mp::ShakeRng;
use eclipse_rs::salt_prism::SaltMode;
use eclipse_verify::ec::basis::ec_curve_to_basis_2f_from_hint;
use eclipse_verify::ec::point::{
    ec_biscalar_mul, ec_dbl_iter, ec_dbl_iter_basis, test_point_order_twof,
};
use eclipse_verify::ec::{EcBasis, EcCurve, EcPoint, MAX_ORDER_WORDS};
use eclipse_verify::eclipse::encode::MAX_SIGNATURE_BYTES;
use eclipse_verify::eclipse::verify;
use eclipse_verify::fp::Fp2;
use eclipse_verify::hsquares::hash_to_squares;
use eclipse_verify::mike::mike_canonical;
use eclipse_verify::params::Prime;
use sha3::{Digest, Sha3_256};
use std::collections::HashMap;

/// The set under test: the shared set by default, MIKE's rigorous set with
/// the feature `mike-compat-rigorous` (which builds the vendored mike_rs for
/// it, so `MIKE_I` is that set).
#[cfg(not(feature = "mike-compat-rigorous"))]
mod set {
    pub use eclipse_verify::params::P324_3 as L;
    pub use mike_rs::mike::MIKE_P324_3 as MIKE;
    pub const N: usize = eclipse_rs::precomp::p324_3::IBZ_NLIMBS;
    pub const NAME: &str = "p324_3";
    pub const FP_BYTES: usize = 41;
    pub use eclipse_rs::eclipse::level1 as level;
}
#[cfg(feature = "mike-compat-rigorous")]
mod set {
    pub use eclipse_verify::params::P374_117 as L;
    pub use mike_rs::mike::MIKE_I as MIKE;
    pub const N: usize = eclipse_rs::precomp::p374_117::IBZ_NLIMBS;
    pub const NAME: &str = "p374_117";
    pub const FP_BYTES: usize = 48;
    pub use eclipse_rs::eclipse::mike_rigorous_l1 as level;
}
use set::{level, FP_BYTES, L, MIKE, N, NAME};

/// The seed of a party's MIKE key pair (48 bytes for mike_rs's DRBG), the
/// one `mike_record.py` uses.
fn seed(label: &[u8]) -> Vec<u8> {
    let mut s = Sha3_256::digest([b"eclipse-rs mike_compat ".as_slice(), label].concat()).to_vec();
    s.extend_from_slice(&Sha3_256::digest(label)[..16]);
    s
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn rng(label: &str) -> ShakeRng {
    ShakeRng::new(label.as_bytes(), b"mike")
}

fn fp2(b: &[u8]) -> Fp2<L> {
    Fp2::<L>::decode(b).expect("field element")
}

fn fp2_hex(a: &Fp2<L>) -> String {
    hex(&a.encode())
}

fn x_hex(p: &EcPoint<L>) -> String {
    fp2_hex(&p.x.mul(&p.z.inv()))
}

fn words_hex(s: &[u64]) -> String {
    s.iter().rev().map(|w| format!("{w:016x}")).collect()
}

/// Whether the projective point has the affine abscissa `x`.
fn x_matches(p: &EcPoint<L>, x: &[u8]) -> bool {
    let x = fp2(x);
    !bool::from(p.z.ct_is_zero()) && bool::from(p.x.ct_equal(&x.mul(&p.z)))
}

/// One MIKE key pair of the record.
struct Party {
    name: String,
    /// The MIKE secret, little-endian.
    s: Vec<u8>,
    /// MIKE's encoding of the public key.
    pk: Vec<u8>,
    /// `x(K)`, `K = P_0 + [s] Q_0` on MIKE's model of `E_0`, and `x([4] K)`.
    xk: Vec<u8>,
    x4k: Vec<u8>,
    /// `same` or `conjugate`: the published curve against the walk's codomain.
    published: String,
}

/// The record `mike_record.py` writes.
struct Record {
    e: u32,
    e0_a: Vec<u8>,
    xp0: Vec<u8>,
    xq0: Vec<u8>,
    xpq0: Vec<u8>,
    parties: Vec<Party>,
    shared_secret: Vec<u8>,
}

fn record() -> Record {
    let path = format!(
        "{}/tests/vectors/mike_{NAME}.txt",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("the record");
    let mut kv: HashMap<&str, &str> = HashMap::new();
    let mut e = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix('#') {
            if let Some(i) = rest.find("e = ") {
                let digits: String = rest[i + 4..]
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                e = digits.parse().ok();
            }
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let (k, v) = line.split_once(' ').expect("key value");
        kv.insert(k, v);
    }
    let get = |k: &str| unhex(kv.get(k).unwrap_or_else(|| panic!("record key {k}")));
    let parties = ["alice", "bob"]
        .iter()
        .map(|name| Party {
            name: name.to_string(),
            s: get(&format!("{name}_s")),
            pk: get(&format!("{name}_pk")),
            xk: get(&format!("{name}_xk")),
            x4k: get(&format!("{name}_x4k")),
            published: kv[format!("{name}_published").as_str()].to_string(),
        })
        .collect();
    Record {
        e: e.expect("the record's header names e"),
        e0_a: get("e0_a"),
        xp0: get("e0_xp0"),
        xq0: get("e0_xq0"),
        xpq0: get("e0_xp0mq0"),
        parties,
        shared_secret: get("shared_secret"),
    }
}

/// `K = P + [s] Q` and `[4] K` on `curve` by the three-point ladder.
fn kernel_point(s: &[u8], curve: &mut EcCurve<L>, basis: &EcBasis<L>) -> (EcPoint<L>, EcPoint<L>) {
    curve.normalize_curve_and_a24();
    let mut m = [0u64; MAX_ORDER_WORDS];
    for (i, b) in s.iter().enumerate() {
        m[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    let k = eclipse_verify::ec::point::ec_ladder3pt(
        &m[..L::ORDER_WORDS],
        &basis.p,
        &basis.q,
        &basis.pmq,
        curve,
    )
    .expect("ladder");
    let k4 = ec_dbl_iter(&k, 2, curve);
    (k, k4)
}

/// mike_rs at the shared set reproduces mike_py's keys and shared secret
/// byte for byte, and the shared secret agrees both ways.
#[test]
fn mike_rs_reproduces_mike_py() {
    let rec = record();
    let mut keys = vec![];
    for party in &rec.parties {
        let (pk, sk) = MIKE
            .keygen_seeded(&seed(party.name.as_bytes()))
            .expect("mike keygen");
        assert_eq!(
            &sk.encode()[..],
            &party.s[..],
            "{}: mike_rs's secret is mike_py's",
            party.name
        );
        assert_eq!(
            &pk.encode()[..],
            &party.pk[..],
            "{}: mike_rs's public key is mike_py's",
            party.name
        );
        keys.push((pk, sk));
    }
    let ss_ab = keys[0].1.shared_secret(&keys[1].0).expect("shared secret");
    let ss_ba = keys[1].1.shared_secret(&keys[0].0).expect("shared secret");
    assert_eq!(ss_ab, ss_ba, "shared secrets agree both ways");
    assert_eq!(
        &ss_ab[..],
        &rec.shared_secret[..],
        "shared secret is mike_py's"
    );
    println!(
        "mike_rs == mike_py at {NAME}: 2 key pairs, shared secret {} bytes",
        ss_ab.len()
    );
}

/// The table's constants are mike_py's; the published curve is the walk's
/// codomain or its conjugate as MIKE's rule says; the two encodings are
/// inverse to each other on MIKE keys; non-canonical input is rejected.
#[test]
fn re_encoding_is_mike_canonical_rule() {
    let level = level();
    let rec = record();
    let set: &MikeSet = MikeSet::for_prime::<L>().expect("the shared set");
    assert_eq!(rec.e, set.e);
    let (e0m, bm) = set.e0::<L>().expect("E_0 on this prime");
    assert!(
        bool::from(e0m.a.ct_equal(&fp2(&rec.e0_a))),
        "E_0 of the table is mike_py's"
    );
    // the table's basis (mike_rs's published one) is the record's (mike_py's
    // derived one) up to the lift of each point to order 2^(e+2): at e = f - 2
    // nothing multiplies the lift's ambiguity away, and the two can differ by
    // a two-torsion translate (the kernels <[4] K> and the keys agree)
    let same_basis =
        x_matches(&bm.p, &rec.xp0) && x_matches(&bm.q, &rec.xq0) && x_matches(&bm.pmq, &rec.xpq0);
    {
        let mut c = e0m.clone();
        for (pt, want) in [(&bm.p, &rec.xp0), (&bm.q, &rec.xq0), (&bm.pmq, &rec.xpq0)] {
            let four = ec_dbl_iter(pt, 2, &mut c);
            let want4 = ec_dbl_iter(&EcPoint::from_x(fp2(want)), 2, &mut c);
            assert!(
                bool::from(four.x.mul(&want4.z).ct_equal(&want4.x.mul(&four.z))),
                "[4] of the table's basis is [4] of mike_py's"
            );
        }
    }
    println!(
        "{NAME}: the table's basis (mike_rs) {} mike_py's",
        if same_basis {
            "equals"
        } else {
            "is a two-torsion translate of"
        }
    );
    for party in &rec.parties {
        // the kernel on MIKE's model, as the record has it
        let mut c = e0m.clone();
        let (k, k4) = kernel_point(&party.s, &mut c, &bm);
        if same_basis {
            assert!(x_matches(&k, &party.xk), "{}: x(K)", party.name);
        }
        assert!(x_matches(&k4, &party.x4k), "{}: x([4] K)", party.name);
        assert!(test_point_order_twof(&k, &c, (rec.e + 2) as usize));
        // the walk's codomain and MIKE's canonical rule give the published bytes
        let codomain = walk_codomain::<L>(set, &party.s).expect("walk");
        let (published, conjugate) = mike_canonical::<L>(&codomain.a).expect("rule");
        assert_eq!(
            &published.encode()[..],
            &party.pk[..],
            "{}: MIKE's canonical coefficient",
            party.name
        );
        assert_eq!(
            conjugate,
            party.published == "conjugate",
            "{}: codomain or conjugate",
            party.name
        );
        // re-encoding and back
        let vk = PublicKey::<L>::from_mike_bytes(&party.pk).expect("re-encoding");
        let mut out = [0u8; 2 * FP_BYTES];
        assert_eq!(vk.to_mike_bytes(&mut out).expect("encoding"), &party.pk[..]);
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let pkb = vk.to_bytes(&mut pkbuf).to_vec();
        assert!(public_key_from_bytes::<L>(&level.params, &pkb).is_some());
        assert_ne!(
            &pkb[..2 * FP_BYTES],
            &party.pk[..],
            "{}: the two canonical coefficients differ",
            party.name
        );
        let mut raw = party.pk.clone();
        raw.push(vk.hint);
        assert!(
            public_key_from_bytes::<L>(&level.params, &raw).is_none(),
            "MIKE's bytes are not ECLIPSE's"
        );
        // non-canonical MIKE encodings are rejected: the negated coefficient,
        // the conjugate, a wrong length
        let a = fp2(&party.pk);
        for bad in [
            a.neg().encode().to_vec(),
            a.conjugate().encode().to_vec(),
            party.pk[..2 * FP_BYTES - 1].to_vec(),
        ] {
            assert!(PublicKey::<L>::from_mike_bytes(&bad).is_none());
        }
        println!(
            "{}: published curve = walk codomain's {}; MIKE pk {} bytes, ECLIPSE pk {} bytes (hint {})",
            party.name,
            party.published,
            party.pk.len(),
            pkb.len(),
            vk.hint
        );
    }
}

struct Derived {
    name: String,
    sk: SecretKey<L, N>,
    pk: PublicKey<L>,
    pkb: Vec<u8>,
}

/// The derivation, then signatures, negatives and the oracle's vectors.
#[test]
fn mike_keys_sign_and_verify() {
    let level = level();
    let params = &level.params;
    let t = params.torsion();
    let f = L::TWO_ADIC_EXPONENT;
    let rec = record();
    let set: &MikeSet = MikeSet::for_prime::<L>().expect("the shared set");
    let (e0m, bm) = set.e0::<L>().expect("E_0 on this prime");
    let mut keys: Vec<Derived> = vec![];
    for (idx, party) in rec.parties.iter().enumerate() {
        // the kernel's coordinates on E_0's basis give [4] K back
        let basis0 = onto_e0(&e0m, &bm, rec.e).expect("MIKE's E_0 is E_0");
        let mut e0 = eclipse_rs::id2iso::e0_curve::<L>();
        let (_, k40) = kernel_point(&party.s, &mut e0, &basis0);
        let coords: eclipse_rs::quat::Vec2<N> =
            kernel_coordinates::<L, N>(&basis0, &party.s, rec.e).expect("discrete logarithms");
        let mut c1 = [0u64; MAX_ORDER_WORDS];
        let mut c2 = [0u64; MAX_ORDER_WORDS];
        coords.0[0].to_digits(&mut c1);
        coords.0[1].to_digits(&mut c2);
        let be = ec_dbl_iter_basis(
            &eclipse_rs::id2iso::e0_basis_even::<L>(),
            (f - rec.e) as usize,
            &mut e0,
        );
        let g = ec_biscalar_mul(&c1, &c2, rec.e as usize, &be, &e0).expect("biladder");
        assert!(
            bool::from(g.x.mul(&k40.z).ct_equal(&k40.x.mul(&g.z))),
            "{}: [c1] P0 + [c2] Q0 is [4] K",
            party.name
        );

        // the derivation publishes the re-encoded key, passes VerKey, is a
        // function of s, and another secret gives another key
        let vk = PublicKey::<L>::from_mike_bytes(&party.pk).expect("re-encoding");
        let (sk, conjugate) =
            secret_key_from_mike::<L, N>(&level, set, &party.s).expect("derivation");
        assert_eq!(conjugate, party.published == "conjugate");
        let sk2: SecretKey<L, N> = SecretKey::from_mike_secret(&party.s).expect("derivation");
        let mut b1 = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
        let mut b2 = [0u8; eclipse_rs::salt_prism::MAX_SECRETKEY_BYTES];
        assert_eq!(
            sk.to_bytes_torsion(t, level.fp_bytes, &mut b1),
            sk2.to_bytes_torsion(t, level.fp_bytes, &mut b2),
            "{}: deterministic in s",
            party.name
        );
        let mut pkbuf = [0u8; MAX_PUBLICKEY_BYTES];
        let pkb = sk.pk.to_bytes(&mut pkbuf).to_vec();
        let mut pkbuf2 = [0u8; MAX_PUBLICKEY_BYTES];
        assert_eq!(
            pkb,
            vk.to_bytes(&mut pkbuf2),
            "{}: the derived key's public key is the re-encoding",
            party.name
        );
        assert!(
            ver_key(&level, &sk.pk, &sk, &mut rng("verkey")),
            "{}: VerKey",
            party.name
        );
        let other = &rec.parties[1 - idx].s;
        let other_sk: SecretKey<L, N> = SecretKey::from_mike_secret(other).expect("derivation");
        let mut pkbuf3 = [0u8; MAX_PUBLICKEY_BYTES];
        assert_ne!(
            pkb,
            other_sk.pk.to_bytes(&mut pkbuf3),
            "another secret, another key"
        );
        assert!(
            SecretKey::<L, N>::from_mike_secret(&party.s[..set.secret_bytes - 1]).is_none(),
            "a short secret"
        );
        let mut high = party.s.clone();
        let spare = (8 * set.secret_bytes) as u32 - rec.e;
        high[set.secret_bytes - 1] |= 0xffu8 << (8 - spare);
        assert!(
            SecretKey::<L, N>::from_mike_secret(&high).is_none(),
            "a secret of more than e bits"
        );
        println!(
            "{}: derived; published curve = walk codomain's {}; reduced ideal norm {} bits; ECLIPSE sk {} bytes",
            party.name,
            party.published,
            sk.secret_ideal.norm.bitsize(),
            sk.to_bytes_torsion(t, level.fp_bytes, &mut b1).len()
        );
        let pk = public_key_from_bytes::<L>(params, &pkb).expect("the re-encoded key decodes");
        keys.push(Derived {
            name: party.name.clone(),
            sk,
            pk,
            pkb,
        });
    }

    // ten signatures per key through the unmodified verifier; fifty
    // negatives per key: another message, the other MIKE key, a byte flipped
    // at the start, middle and end of the encoding
    let mut lines = vec![format!(
        "# eclipse-rs ECLIPSE signatures under keys derived from MIKE secrets at the shared set \
         (p = {} * 2^{} - 1, e' = {}, torsion 2^{}, MIKE e = {}); fields: A_vk hint x(P_vk) x(Q_vk) \
         x(P_vk-Q_vk) A_sig x(P_sig) x(Q_sig) x(P_sig-Q_sig) s expected",
        L::COFACTOR,
        f,
        params.ep(),
        t,
        rec.e
    )];
    let mut r = rng("oracle");
    let (mut accepted, mut rejected) = (0usize, 0usize);
    for (idx, key) in keys.iter().enumerate() {
        let other = &keys[1 - idx].pk;
        let (mut acc, mut rej) = (0usize, 0usize);
        for m in 0..10 {
            let msg = format!("MIKE {NAME} key {} message {m}", key.name);
            let sig = sign::<L, N, ShakeRng>(
                &level,
                &key.sk,
                msg.as_bytes(),
                SaltMode::Deterministic,
                &mut SignStats::default(),
            )
            .expect("sign");
            let ok = |pk: &PublicKey<L>,
                      msg: &[u8],
                      sig: &eclipse_verify::salt_prism::Signature<L>|
             -> bool {
                verify::<L>(
                    params,
                    pk,
                    sig,
                    msg,
                    &mut rng("mr"),
                    &mut VerifyStats::default(),
                )
            };
            assert!(
                ok(&key.pk, msg.as_bytes(), &sig),
                "{} message {m}",
                key.name
            );
            acc += 1;
            assert!(!ok(&key.pk, b"another message", &sig), "wrong message");
            rej += 1;
            assert!(!ok(other, msg.as_bytes(), &sig), "the other MIKE key");
            rej += 1;
            let mut buf = [0u8; MAX_SIGNATURE_BYTES];
            let n = signature_to_bytes::<L>(params, &sig, &mut buf).expect("encode");
            for pos in [0usize, n / 2, n - 1] {
                let mut tampered = buf[..n].to_vec();
                tampered[pos] ^= 1;
                if let Some(s2) = signature_from_bytes::<L>(params, &key.pk, &tampered) {
                    assert!(!ok(&key.pk, msg.as_bytes(), &s2), "tampered byte {pos}");
                }
                rej += 1;
            }
            // the oracle record: the signature and, once per key, one with a wrong s
            let mut e_vk = key.pk.curve.clone();
            let b_vk = ec_curve_to_basis_2f_from_hint(&mut e_vk, t, key.pk.hint).expect("basis");
            let (s, _, _) = hash_to_squares(
                &params.hsq,
                &key.pkb,
                msg.as_bytes(),
                &sig.salt[..params.hsq.salt_bytes],
                &mut r,
            )
            .expect("in Squares");
            let sw = params.hsq.s_words();
            let mut s_wrong = s;
            s_wrong[0] ^= 2;
            for (sv, expected) in [(s, 1), (s_wrong, 0)] {
                if expected == 0 && m > 0 {
                    continue;
                }
                lines.push(format!(
                    "{} {} {} {} {} {} {} {} {} {} {}",
                    fp2_hex(&key.pk.curve.a),
                    key.pk.hint,
                    x_hex(&b_vk.p),
                    x_hex(&b_vk.q),
                    x_hex(&b_vk.pmq),
                    fp2_hex(&sig.curve.a),
                    x_hex(&sig.basis.p),
                    x_hex(&sig.basis.q),
                    x_hex(&sig.basis.pmq),
                    words_hex(&sv[..sw]),
                    expected
                ));
            }
        }
        assert_eq!(
            (acc, rej),
            (10, 50),
            "{}: ten signatures, fifty negatives",
            key.name
        );
        accepted += acc;
        rejected += rej;
    }
    println!("signatures accepted {accepted}/20, negatives rejected {rejected}/100");
    if std::env::var("PRISM_WRITE_MIKE_SAGE").is_ok() {
        let path = format!(
            "{}/../../sage/vectors/mike_rust_{NAME}.txt",
            env!("CARGO_MANIFEST_DIR")
        );
        std::fs::write(&path, lines.join("\n") + "\n").expect("write");
        eprintln!("wrote {path}");
    }
}
