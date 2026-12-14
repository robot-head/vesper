//! The Vesper X.509 path validator against rustls-webpki, the validator it
//! replaced. Generated chains and CRLs (rcgen) and seeded mutations of
//! them must get the same verdict from both, error variant included.
//!
//! The one deliberate difference: a certificate with a nameConstraints
//! extension is refused by the Vesper validator (`UnsupportedNameConstraints`)
//! where webpki would match the names, so those cases are only required to
//! be refused (see `name_constraints_are_refused`).

use rcgen::{
    BasicConstraints, CertificateParams, CertificateRevocationListParams, CrlDistributionPoint,
    CrlIssuingDistributionPoint, CrlScope, CustomExtension, DnType, ExtendedKeyUsagePurpose, IsCa,
    Issuer, KeyIdMethod, KeyPair, KeyUsagePurpose, RevocationReason, RevokedCertParams,
    SerialNumber, date_time_ymd,
};
use rustls_pki_types::{
    AlgorithmIdentifier, CertificateDer, InvalidSignature, SignatureVerificationAlgorithm,
    UnixTime, alg_id,
};
use std::time::Duration;
use vesper_aegis::chain::{Curve, RevocationScope, TrustRoot, verify_chain_with_crls};
use vesper_aegis::error::AttestError;

mod support;
use support::NOW_NS;

/// The path algorithms the reference accepts, as `src/chain.rs` listed them
/// before the port: webpki's four ECDSA and RSA-PSS ones, and AMD's PSS form.
static CHAIN_ALGS: &[&dyn SignatureVerificationAlgorithm] = &[
    webpki::ring::ECDSA_P256_SHA256,
    webpki::ring::ECDSA_P256_SHA384,
    webpki::ring::ECDSA_P384_SHA256,
    webpki::ring::ECDSA_P384_SHA384,
    webpki::ring::RSA_PSS_2048_8192_SHA384_LEGACY_KEY,
    &AmdRsaPssSha384,
];

/// AMD's `AlgorithmIdentifier` for RSASSA-PSS/SHA-384 (trailer field written).
const AMD_RSA_PSS_SHA384_ALG_ID: &[u8] = &[
    0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a, 0x30, 0x39, 0xa0, 0x0f, 0x30,
    0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0xa1, 0x1c,
    0x30, 0x1a, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08, 0x30, 0x0d, 0x06,
    0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0xa2, 0x03, 0x02, 0x01,
    0x30, 0xa3, 0x03, 0x02, 0x01, 0x01,
];

#[derive(Debug)]
struct AmdRsaPssSha384;

impl SignatureVerificationAlgorithm for AmdRsaPssSha384 {
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        webpki::ring::RSA_PSS_2048_8192_SHA384_LEGACY_KEY
            .verify_signature(public_key, message, signature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::RSA_ENCRYPTION
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        AlgorithmIdentifier::from_slice(AMD_RSA_PSS_SHA384_ALG_ID)
    }

    fn fips(&self) -> bool {
        false
    }
}

/// How a verdict reads once the payloads of webpki's errors are dropped.
fn variant(debug: &str) -> String {
    let end = debug
        .find(|c: char| !(c.is_alphanumeric()))
        .unwrap_or(debug.len());
    let head = &debug[..end];
    if head == "TrailingData" {
        return debug.to_string();
    }
    head.strip_suffix("Context").unwrap_or(head).to_string()
}

/// The reference verdict: the pre-port `verify_path`, as a string.
fn reference(
    leaf: &[u8],
    intermediates: &[Vec<u8>],
    root: &[u8],
    crls: Option<(&[&[u8]], RevocationScope)>,
) -> String {
    let root_der = CertificateDer::from(root);
    let anchor = match webpki::anchor_from_trusted_cert(&root_der) {
        Ok(a) => a,
        Err(e) => return format!("root:{}", variant(&format!("{e:?}"))),
    };
    let leaf_der = CertificateDer::from(leaf);
    let ee = match webpki::EndEntityCert::try_from(&leaf_der) {
        Ok(e) => e,
        Err(e) => return format!("leaf:{}", variant(&format!("{e:?}"))),
    };
    let inter: Vec<CertificateDer<'_>> = intermediates
        .iter()
        .map(|d| CertificateDer::from(d.as_slice()))
        .collect();
    let time = UnixTime::since_unix_epoch(Duration::from_nanos(NOW_NS));
    let mut parsed = Vec::new();
    let mut scope = None;
    if let Some((crls, s)) = crls {
        if crls.is_empty() {
            return "missing:CRL".into();
        }
        for der in crls {
            match webpki::BorrowedCertRevocationList::from_der(der) {
                Ok(c) => parsed.push(webpki::CertRevocationList::from(c)),
                Err(e) => return format!("crl:{}", variant(&format!("{e:?}"))),
            }
        }
        if s == RevocationScope::IssuedByRoot
            && !parsed.iter().any(|c| c.issuer() == anchor.subject.as_ref())
        {
            return "missing:CRL issued by the root".into();
        }
        scope = Some(s);
    }
    let refs: Vec<&webpki::CertRevocationList<'_>> = parsed.iter().collect();
    let options = scope.map(|scope| {
        webpki::RevocationOptionsBuilder::new(&refs)
            .unwrap()
            .with_depth(webpki::RevocationCheckDepth::Chain)
            .with_status_policy(match scope {
                RevocationScope::EveryCertificate => webpki::UnknownStatusPolicy::Deny,
                RevocationScope::IssuedByRoot => webpki::UnknownStatusPolicy::Allow,
            })
            .with_expiration_policy(webpki::ExpirationPolicy::Enforce)
            .build()
    });
    match ee.verify_for_usage(
        CHAIN_ALGS,
        &[anchor],
        &inter,
        time,
        webpki::KeyUsage::client_auth(),
        options,
        None,
    ) {
        Ok(_) => "ok".into(),
        Err(webpki::Error::CertRevoked) => "revoked".into(),
        Err(webpki::Error::UnknownRevocationStatus) => "missing:path".into(),
        Err(webpki::Error::CrlExpired { .. }) => "crl_expired".into(),
        Err(webpki::Error::CertExpired { .. }) => "expired".into(),
        Err(webpki::Error::CertNotValidYet { .. }) => "not_yet_valid".into(),
        Err(e) => format!("chain:{}", variant(&format!("{e:?}"))),
    }
}

/// The Vesper verdict, in the same words.
fn vesper(
    leaf: &[u8],
    intermediates: &[Vec<u8>],
    root: &[u8],
    crls: Option<(&[&[u8]], RevocationScope)>,
) -> String {
    let trust = match TrustRoot::from_der(root.to_vec()) {
        Ok(t) => t,
        Err(AttestError::CertificateChain(m)) => {
            return format!("root:{}", variant(m.trim_start_matches("trust root: ")));
        }
        Err(e) => panic!("{e:?}"),
    };
    let (list, scope) = crls.unwrap_or((&[], RevocationScope::EveryCertificate));
    let verdict = if crls.is_some() {
        verify_chain_with_crls(
            leaf,
            intermediates,
            &trust,
            NOW_NS,
            Curve::P256,
            list,
            scope,
        )
    } else {
        vesper_aegis::chain::verify_chain(leaf, intermediates, &trust, NOW_NS, Curve::P256)
    };
    match verdict {
        Ok(_) | Err(AttestError::UnexpectedKeyType { .. }) => "ok".into(),
        Err(AttestError::Revoked { .. }) => "revoked".into(),
        Err(AttestError::MissingCollateral { what }) => match what {
            "CRL" => "missing:CRL".into(),
            "CRL issued by the root" => "missing:CRL issued by the root".into(),
            _ => "missing:path".into(),
        },
        Err(AttestError::CollateralExpired { .. }) => "crl_expired".into(),
        Err(AttestError::CertificateExpired) => "expired".into(),
        Err(AttestError::CertificateNotYetValid) => "not_yet_valid".into(),
        Err(AttestError::Crl(m)) => format!("crl:{}", variant(&m)),
        Err(AttestError::CertificateChain(m)) => match m.strip_prefix("leaf: ") {
            Some(rest) => format!("leaf:{}", variant(rest)),
            None => format!("chain:{}", variant(&m)),
        },
        Err(e) => panic!("{e:?}"),
    }
}

/// xorshift64*: the seeded source of every random choice.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }
}

struct Ca {
    issuer: Issuer<'static, KeyPair>,
    der: Vec<u8>,
    cn: String,
    /// What signs this CA's CRLs: its own name and key, with no key-usage
    /// restriction (rcgen refuses to sign CRLs when `cRLSign` is missing).
    crl_issuer: Issuer<'static, KeyPair>,
}

fn ca_from(cn: &str, params: CertificateParams, key: KeyPair, der: Vec<u8>) -> Ca {
    let mut open = params.clone();
    open.key_usages.clear();
    let same_key = KeyPair::try_from(key.serialize_der().as_slice()).unwrap();
    Ca {
        issuer: Issuer::new(params, key),
        der,
        cn: cn.to_string(),
        crl_issuer: Issuer::new(open, same_key),
    }
}

fn key(rng: &mut Rng) -> KeyPair {
    let alg = if rng.chance(2) {
        &rcgen::PKCS_ECDSA_P256_SHA256
    } else {
        &rcgen::PKCS_ECDSA_P384_SHA384
    };
    KeyPair::generate_for(alg).unwrap()
}

/// Certificate parameters with a random mix of the features path
/// validation looks at.
fn params(rng: &mut Rng, cn: &str, serial: u64, ca: bool, issuer_cn: &str) -> CertificateParams {
    let names = if rng.chance(3) {
        vec![format!(
            "{}.vesper.test",
            cn.to_lowercase().replace(' ', "-")
        )]
    } else {
        Vec::new()
    };
    let mut p = CertificateParams::new(names).unwrap();
    p.distinguished_name.push(DnType::CommonName, cn);
    p.serial_number = Some(SerialNumber::from(serial));
    p.is_ca = if ca {
        match rng.below(24) {
            0 => IsCa::Ca(BasicConstraints::Constrained(rng.below(3) as u8)),
            1 => IsCa::NoCa,
            2 => IsCa::Ca(BasicConstraints::Constrained(6)),
            _ => IsCa::Ca(BasicConstraints::Unconstrained),
        }
    } else if rng.chance(40) {
        IsCa::Ca(BasicConstraints::Unconstrained)
    } else {
        IsCa::NoCa
    };
    match rng.below(24) {
        0 | 3 | 4 => p.extended_key_usages = vec![ExtendedKeyUsagePurpose::ClientAuth],
        1 => p.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth],
        2 => {
            p.extended_key_usages = vec![
                ExtendedKeyUsagePurpose::ServerAuth,
                ExtendedKeyUsagePurpose::ClientAuth,
            ]
        }
        _ => {}
    }
    if rng.chance(5) {
        p.key_usages = vec![
            KeyUsagePurpose::DigitalSignature,
            KeyUsagePurpose::KeyCertSign,
        ];
    } else if rng.chance(8) {
        p.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    }
    if rng.chance(30) {
        p.not_before = date_time_ymd(2026, 6, 1);
    } else if rng.chance(30) {
        p.not_after = date_time_ymd(2025, 6, 1);
    } else {
        p.not_before = date_time_ymd(2024, 1, 1);
        p.not_after = date_time_ymd(2030, 1, 1);
    }
    // Where the issuer's CRL is published, sometimes not where it says.
    if rng.chance(3) {
        let uri = if rng.chance(8) { "other" } else { issuer_cn };
        p.crl_distribution_points = vec![CrlDistributionPoint {
            uris: vec![format!("http://crl.test/{uri}")],
        }];
    }
    if rng.chance(60) {
        p.custom_extensions
            .push(CustomExtension::from_oid_content(&[1, 2, 3, 4], vec![5, 0]));
        p.custom_extensions
            .last_mut()
            .unwrap()
            .set_criticality(true);
    }
    p
}

/// A random chain: root, 0 to 3 intermediates, leaf, and CRLs for them.
struct Scenario {
    leaf: Vec<u8>,
    intermediates: Vec<Vec<u8>>,
    root: Vec<u8>,
    crls: Vec<Vec<u8>>,
}

fn crl_for(rng: &mut Rng, ca: &Ca, serials: &[u64]) -> Vec<u8> {
    let mut revoked: Vec<RevokedCertParams> = Vec::new();
    for &serial in serials {
        if !rng.chance(3) {
            continue;
        }
        revoked.push(RevokedCertParams {
            serial_number: SerialNumber::from(serial),
            revocation_time: date_time_ymd(2025, 6, 1),
            reason_code: match rng.below(14) {
                0 => Some(RevocationReason::KeyCompromise),
                1 => Some(RevocationReason::CertificateHold),
                2 => Some(RevocationReason::Superseded),
                _ => None,
            },
            invalidity_date: rng.chance(6).then(|| date_time_ymd(2025, 5, 1)),
        });
    }
    let idp = if rng.chance(3) {
        let uri = if rng.chance(8) { "other" } else { &ca.cn };
        Some(CrlIssuingDistributionPoint {
            distribution_point: CrlDistributionPoint {
                uris: vec![format!("http://crl.test/{uri}")],
            },
            scope: match rng.below(6) {
                0 => Some(CrlScope::UserCertsOnly),
                1 => Some(CrlScope::CaCertsOnly),
                _ => None,
            },
        })
    } else {
        None
    };
    let next = if rng.chance(14) {
        date_time_ymd(2025, 12, 1)
    } else {
        date_time_ymd(2026, 6, 1)
    };
    CertificateRevocationListParams {
        this_update: date_time_ymd(2025, 1, 1),
        next_update: next,
        crl_number: SerialNumber::from(7u64),
        issuing_distribution_point: idp,
        revoked_certs: revoked,
        key_identifier_method: KeyIdMethod::Sha256,
    }
    .signed_by(&ca.crl_issuer)
    .unwrap()
    .der()
    .to_vec()
}

fn scenario(rng: &mut Rng) -> Scenario {
    let root_params = params(rng, "Diff Root", 1, true, "none");
    let root_key = key(rng);
    let root_cert = root_params.self_signed(&root_key).unwrap();
    let root = ca_from("Diff Root", root_params, root_key, root_cert.der().to_vec());
    let depth = rng.below(4);
    let mut parents = vec![root];
    for i in 0..depth {
        let cn = format!("Diff CA {i}");
        let p = params(rng, &cn, 10 + i as u64, true, &parents.last().unwrap().cn);
        let k = key(rng);
        let cert = p.signed_by(&k, &parents.last().unwrap().issuer).unwrap();
        parents.push(ca_from(&cn, p, k, cert.der().to_vec()));
    }
    let leaf_params = params(rng, "Diff Leaf", 100, false, &parents.last().unwrap().cn);
    let leaf_key = key(rng);
    let leaf_cert = leaf_params
        .signed_by(&leaf_key, &parents.last().unwrap().issuer)
        .unwrap();
    let mut crls = Vec::new();
    for (i, ca) in parents.iter().enumerate() {
        if rng.chance(14) {
            continue;
        }
        let serials: Vec<u64> = if i == 0 {
            (10..10 + depth as u64).collect()
        } else {
            vec![100, 10 + i as u64]
        };
        crls.push(crl_for(rng, ca, &serials));
    }
    // Intermediates in a random order, sometimes with a stray extra one.
    let mut intermediates: Vec<Vec<u8>> = parents.iter().skip(1).map(|c| c.der.clone()).collect();
    if rng.chance(2) {
        intermediates.reverse();
    }
    let root_der = parents[0].der.clone();
    if rng.chance(10) {
        intermediates.push(root_der.clone());
    }
    Scenario {
        leaf: leaf_cert.der().to_vec(),
        intermediates,
        root: root_der,
        crls,
    }
}

/// One input of the comparison: the original chain or a mutation of it.
struct Variant {
    what: String,
    leaf: Vec<u8>,
    inter: Vec<Vec<u8>>,
    root: Vec<u8>,
    crls: Vec<Vec<u8>>,
}

/// `count` random byte changes in `der`.
fn mutate(rng: &mut Rng, der: &[u8]) -> Vec<u8> {
    let mut out = der.to_vec();
    match rng.below(5) {
        0 => {
            let cut = rng.below(out.len().max(1));
            out.truncate(cut);
        }
        1 => out.push(rng.next() as u8),
        _ => {
            for _ in 0..1 + rng.below(3) {
                let at = rng.below(out.len().max(1));
                if let Some(b) = out.get_mut(at) {
                    *b ^= 1 << rng.below(8);
                }
            }
        }
    }
    out
}

/// Where `after` differs from `before`: the length change and up to eight
/// changed offsets (for reading a disagreement).
fn diff(before: &[u8], after: &[u8]) -> String {
    let changed: Vec<String> = before
        .iter()
        .zip(after)
        .enumerate()
        .filter(|(_, (a, b))| a != b)
        .take(8)
        .map(|(i, (a, b))| format!("{i}:{a:02x}->{b:02x}"))
        .collect();
    format!(
        "len {}->{} [{}]",
        before.len(),
        after.len(),
        changed.join(" ")
    )
}

/// Whether both verdicts agree, allowing the Vesper validator's stricter
/// refusal of nameConstraints.
fn agree(reference: &str, vesper: &str) -> bool {
    reference == vesper || vesper == "chain:UnsupportedNameConstraints"
}

/// A chain whose intermediate carries nameConstraints that its leaf
/// satisfies: webpki accepts it, the Vesper validator refuses it by name.
#[test]
fn name_constraints_are_refused() {
    use rcgen::{GeneralSubtree, NameConstraints};
    let mut rng = Rng(7);
    let root_params = {
        let mut p = CertificateParams::new(Vec::<String>::new()).unwrap();
        p.distinguished_name.push(DnType::CommonName, "NC Root");
        p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        p.not_before = date_time_ymd(2024, 1, 1);
        p.not_after = date_time_ymd(2030, 1, 1);
        p
    };
    let root_key = key(&mut rng);
    let root_cert = root_params.self_signed(&root_key).unwrap();
    let root = ca_from("NC Root", root_params, root_key, root_cert.der().to_vec());
    let mut ca_params = CertificateParams::new(Vec::<String>::new()).unwrap();
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "NC CA");
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    ca_params.not_before = date_time_ymd(2024, 1, 1);
    ca_params.not_after = date_time_ymd(2030, 1, 1);
    ca_params.name_constraints = Some(NameConstraints {
        permitted_subtrees: vec![GeneralSubtree::DnsName("vesper.test".into())],
        excluded_subtrees: vec![],
    });
    let ca_key = key(&mut rng);
    let ca_cert = ca_params.signed_by(&ca_key, &root.issuer).unwrap();
    let ca = ca_from("NC CA", ca_params, ca_key, ca_cert.der().to_vec());
    let mut leaf_params = CertificateParams::new(vec!["a.vesper.test".to_string()]).unwrap();
    leaf_params.not_before = date_time_ymd(2024, 1, 1);
    leaf_params.not_after = date_time_ymd(2030, 1, 1);
    let leaf_key = key(&mut rng);
    let leaf = leaf_params.signed_by(&leaf_key, &ca.issuer).unwrap();
    let inter = vec![ca.der.clone()];
    assert_eq!(reference(leaf.der(), &inter, &root.der, None), "ok");
    assert_eq!(
        vesper(leaf.der(), &inter, &root.der, None),
        "chain:UnsupportedNameConstraints"
    );
}

#[test]
fn generated_chains_and_mutations_agree_with_webpki() {
    let cases: u64 = std::env::var("VESPER_AEGIS_DIFF_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(300);
    let seed: u64 = std::env::var("VESPER_AEGIS_DIFF_SEED")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0x9e37_79b9_7f4a_7c15);
    let mut rng = Rng(seed);
    let mut tally = std::collections::BTreeMap::<String, u64>::new();
    let mut disagreements = Vec::new();
    for case in 0..cases {
        let s = scenario(&mut rng);
        let mut variants: Vec<Variant> = vec![Variant {
            what: "plain".into(),
            leaf: s.leaf.clone(),
            inter: s.intermediates.clone(),
            root: s.root.clone(),
            crls: s.crls.clone(),
        }];
        for m in 0..12 {
            let mut leaf = s.leaf.clone();
            let mut inter = s.intermediates.clone();
            let mut root = s.root.clone();
            let mut crls = s.crls.clone();
            match rng.below(4) {
                0 => leaf = mutate(&mut rng, &leaf),
                1 if !inter.is_empty() => {
                    let i = rng.below(inter.len());
                    inter[i] = mutate(&mut rng, &inter[i]);
                }
                2 if !crls.is_empty() => {
                    let i = rng.below(crls.len());
                    crls[i] = mutate(&mut rng, &crls[i]);
                }
                _ => root = mutate(&mut rng, &root),
            }
            variants.push(Variant {
                what: format!("mutation {m}"),
                leaf,
                inter,
                root,
                crls,
            });
        }
        for Variant {
            what,
            leaf,
            inter,
            root,
            crls,
        } in variants
        {
            let refs: Vec<&[u8]> = crls.iter().map(Vec::as_slice).collect();
            for scope in [
                None,
                Some(RevocationScope::EveryCertificate),
                Some(RevocationScope::IssuedByRoot),
            ] {
                let revocation = scope.map(|s| (refs.as_slice(), s));
                let r = reference(&leaf, &inter, &root, revocation);
                let v = vesper(&leaf, &inter, &root, revocation);
                *tally.entry(r.clone()).or_default() += 1;
                if !agree(&r, &v) {
                    let mut where_ = vec![
                        format!("leaf {}", diff(&s.leaf, &leaf)),
                        format!("root {}", diff(&s.root, &root)),
                    ];
                    for (i, (a, b)) in s.intermediates.iter().zip(&inter).enumerate() {
                        where_.push(format!("inter{i} {}", diff(a, b)));
                    }
                    for (i, (a, b)) in s.crls.iter().zip(&crls).enumerate() {
                        where_.push(format!("crl{i} {}", diff(a, b)));
                    }
                    disagreements.push(format!(
                        "case {case} {what} scope {scope:?}: webpki {r}, vesper {v}; {}",
                        where_.join("; ")
                    ));
                }
            }
        }
    }
    eprintln!("verdicts: {tally:#?}");
    assert!(
        disagreements.is_empty(),
        "{} disagreements, first 20:\n{}",
        disagreements.len(),
        disagreements
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}

/// A B B A timing of the two validators on valid chains with revocation:
/// `cargo test --release -p vesper-aegis --test chain_differential -- --ignored --nocapture`.
#[test]
#[ignore = "timing, not a check"]
fn chain_validation_speed() {
    use std::time::Instant;
    let mut rng = Rng(0x5eed);
    let mut chains = Vec::new();
    while chains.len() < 20 {
        let s = scenario(&mut rng);
        let refs: Vec<&[u8]> = s.crls.iter().map(Vec::as_slice).collect();
        let revocation = Some((refs.as_slice(), RevocationScope::IssuedByRoot));
        if reference(&s.leaf, &s.intermediates, &s.root, revocation) == "ok" {
            chains.push(s);
        }
    }
    let run = |webpki: bool| {
        let start = Instant::now();
        for _ in 0..50 {
            for s in &chains {
                let refs: Vec<&[u8]> = s.crls.iter().map(Vec::as_slice).collect();
                let revocation = Some((refs.as_slice(), RevocationScope::IssuedByRoot));
                let verdict = if webpki {
                    reference(&s.leaf, &s.intermediates, &s.root, revocation)
                } else {
                    vesper(&s.leaf, &s.intermediates, &s.root, revocation)
                };
                assert_eq!(verdict, "ok");
            }
        }
        start.elapsed()
    };
    let (mut rust, mut port) = (Vec::new(), Vec::new());
    for _ in 0..5 {
        rust.push(run(true));
        port.push(run(false));
        port.push(run(false));
        rust.push(run(true));
    }
    rust.sort();
    port.sort();
    let (r, p) = (rust[rust.len() / 2], port[port.len() / 2]);
    eprintln!(
        "webpki {r:?} vesper {p:?} ratio {:.2}",
        p.as_secs_f64() / r.as_secs_f64()
    );
}
