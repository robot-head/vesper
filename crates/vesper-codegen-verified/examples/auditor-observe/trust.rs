use super::gate::hex;
use ed25519_dalek::{SECRET_KEY_LENGTH, Signer, SigningKey};
use std::fmt::Write;
use vesper_codegen_verified::trust as c;

const SIGNATURES: usize = 3;
const KEY_COUNT: u8 = 4;
const AUDIT_TIME: u64 = 200;
const LARGE_BLOB: usize = 5000;

pub(super) fn measure(op: &str, packet: &[u8]) {
    match op {
        "packages" => {
            for name in std::str::from_utf8(packet).unwrap().lines() {
                println!("{}", c::PackageName::parse(name).is_ok());
            }
        }
        "object-ids" => {
            let mut transcript = String::new();
            for d in [c::Domain::Source, c::Domain::Interface, c::Domain::Artifact] {
                for bytes in [&b""[..], b"abc", &[0u8; LARGE_BLOB]] {
                    writeln!(transcript, "{}", c::blob_id(d, bytes)).unwrap();
                }
            }
            for s in std::str::from_utf8(packet).unwrap().lines() {
                writeln!(
                    transcript,
                    "{:?}",
                    c::ObjectId::parse(s).map(|i| i.to_string())
                )
                .unwrap();
            }
            println!("{}", blake3::hash(transcript.as_bytes()));
        }
        "trust" => signing(packet),
        _ => panic!("unknown vector operation {op}"),
    }
}

fn identity_json(i: usize) -> serde_json::Value {
    let src = c::ObjectId::new(
        c::Domain::Source,
        c::ObjectKind::Tree,
        [i as u8; blake3::OUT_LEN],
    )
    .to_string();
    let out = c::blob_id(c::Domain::Artifact, format!("stage3-{i}").as_bytes()).to_string();
    serde_json::json!({
        "package": "@vesper-lang/compiler",
        "version": "1.0.0",
        "source_tree": src,
        "derivation": c::derivation_id(&[7; blake3::OUT_LEN]),
        "target": "x86_64-unknown-linux-gnu",
        "builder_blake3": hex(&[9; blake3::OUT_LEN]),
        "sandbox_contract": "vesper:sandbox/step@0.1.0",
        "output": out,
    })
}

fn signing(packet: &[u8]) {
    let vectors: serde_json::Value = serde_json::from_slice(packet).unwrap();
    let patches = vectors["identity"].as_array().unwrap();
    let keys: Vec<_> = (1..=KEY_COUNT)
        .map(|i| SigningKey::from_bytes(&[i; SECRET_KEY_LENGTH]))
        .collect();
    let mut signing = blake3::Hasher::new();
    let mut reports = String::new();
    for (index, mode) in vectors["policy"].as_array().unwrap().iter().enumerate() {
        let base = index * patches.len();
        for (offset, patch) in patches.iter().enumerate() {
            let i = base + offset;
            let mut ident = identity_json(i);
            for (field, value) in patch.as_object().unwrap() {
                ident[field] = match value.as_str() {
                    Some("source-blob") => c::blob_id(c::Domain::Source, b"x").to_string().into(),
                    Some("interface-blob") => {
                        c::blob_id(c::Domain::Interface, b"x").to_string().into()
                    }
                    _ => value.clone(),
                };
            }
            let expected_json = identity_json(base);
            if serde_json::from_value::<c::BuildIdentity>(ident.clone()).is_err() {
                writeln!(reports, "case {i}: identity does not parse").unwrap();
                continue;
            }
            let policy = serde_json::json!({
                "schema_version": 1,
                "minimum_operators": if mode == "one-operator" { 1 } else { 2 },
                "max_statement_ttl": if mode == "short-ttl" { 50 } else { 500 },
                "builders": keys.iter().enumerate().map(|(k, key)| serde_json::json!({
                    "key_id": format!("lila-{k}"),
                    "operator_id": format!("op-{}", if mode == "shared-operator" { 0 } else { k }),
                    "public_key": hex(&key.verifying_key().to_bytes()),
                    "valid_from": 10,
                    "valid_until": 1000,
                    "revoked": mode == "revoked" && k == 0,
                })).collect::<Vec<_>>(),
            });
            let mut attestations = vec![];
            for (k, key) in keys.iter().enumerate().take(SIGNATURES) {
                let statement = serde_json::json!({
                    "schema_version": 1,
                    "key_id": format!("lila-{k}"),
                    "identity": ident,
                    "issued_at": if mode == "expired-invalid" && k == 1 { 5 } else { 100 },
                    "expires_at": 300,
                });
                let cs: c::Statement = serde_json::from_value(statement.clone()).unwrap();
                let cb = c::canonical_signing_bytes(&cs);
                if let Ok(b) = &cb {
                    signing.update(b);
                }
                let msg = cb.unwrap_or_else(|_| b"x".to_vec());
                let mut sig = key.sign(&msg).to_bytes();
                if mode == "expired-invalid" && k == 2 {
                    sig[0] ^= 1;
                }
                attestations
                    .push(serde_json::json!({"statement": statement, "signature": hex(&sig)}));
            }
            let bundle = serde_json::json!({"schema_version": 1, "attestations": attestations});
            let r = c::verify_attestations(
                &serde_json::from_value(expected_json).unwrap(),
                &serde_json::from_value(bundle).unwrap(),
                &serde_json::from_value(policy).unwrap(),
                AUDIT_TIME,
            );
            writeln!(
                reports,
                "case {i}: {} {:?} {:?} {:?}",
                r.accepted, r.verified_keys, r.verified_operators, r.diagnostics
            )
            .unwrap();
        }
    }
    println!(
        "{} {}",
        signing.finalize(),
        blake3::hash(reports.as_bytes())
    );
}
