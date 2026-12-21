use ed25519_dalek::{SECRET_KEY_LENGTH, Signer, SigningKey};
use vesper_codegen_verified::trust::{
    Attestation, AttestationBundle, BuilderPolicy, Statement, TrustedBuilder,
    canonical_signing_bytes, derivation_id,
};
use vesper_codegen_verified::*;

const STAGE: &[u8] = b"\x7fELF stage-2 == stage-3 == stage-3' compiler image";
const SPEC: &[u8] = b"VesperMetatheory.olean interface bytes";
const SOURCES: [(&str, &[u8]); 2] = [
    ("src/driver.vsp", b"pub fn compile_unit_verified() {}"),
    ("Loom.toml", b"capability_ceiling = [\"Fail\"]"),
];
const TARGET: &str = "x86_64-unknown-linux-gnu";
const SANDBOX: &str = "vesper:sandbox/step@0.1.0";

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A canonical `drv:b3v1:` id; the gate checks its form and that the
/// builders signed it, not how it was derived.
fn derivation() -> String {
    derivation_id(blake3::hash(b"vesperc-vsp-2 stage2 x86_64-unknown-linux-gnu").as_bytes())
}

fn honest_lock(quorum: usize, tee: bool) -> BootstrapLock {
    let fixed = blake3::hash(STAGE);
    BootstrapLock::new(
        BootstrapSection {
            compiler_package: "@vesper-lang/compiler".into(),
            version: "1.0.0".into(),
            source_merkle: source_merkle(&SOURCES).unwrap(),
            lean_spec: blake3::hash(SPEC),
            allowed_lean_axioms: vec!["propext".into(), "Quot.sound".into()],
        },
        FixedPointQuorum {
            path_a_stage2: fixed,
            path_a_stage3: fixed,
            path_b_lean_ddc: fixed,
            lila_builder_signatures: quorum,
            aegis_tdx_snp_attested: tee,
        },
    )
    .unwrap()
}

struct Builders {
    keys: Vec<SigningKey>,
    policy: BuilderPolicy,
    derivation: String,
}

fn builders(n: u8) -> Builders {
    let keys: Vec<_> = (1..=n)
        .map(|i| SigningKey::from_bytes(&[i; SECRET_KEY_LENGTH]))
        .collect();
    let policy = BuilderPolicy {
        schema_version: 1,
        minimum_operators: 2,
        max_statement_ttl: 500,
        builders: keys
            .iter()
            .enumerate()
            .map(|(i, k)| TrustedBuilder {
                key_id: format!("lila-{i}"),
                operator_id: format!("operator-{i}"),
                public_key: hex(&k.verifying_key().to_bytes()),
                valid_from: 10,
                valid_until: 1000,
                revoked: false,
            })
            .collect(),
    };
    Builders {
        keys,
        policy,
        derivation: derivation(),
    }
}

impl Builders {
    fn evidence<'a>(&'a self, bundle: &'a AttestationBundle) -> BuilderEvidence<'a> {
        BuilderEvidence {
            bundle,
            policy: &self.policy,
            derivation: &self.derivation,
            target: TARGET,
            sandbox_contract: SANDBOX,
            now: 200,
        }
    }

    /// Sign the identity the gate expects for `stage3` with keys `which`.
    fn sign(&self, lock: &BootstrapLock, stage3: &[u8], which: &[usize]) -> AttestationBundle {
        let empty = AttestationBundle {
            schema_version: 1,
            attestations: vec![],
        };
        let identity = expected_build_identity(
            lock,
            source_merkle(&SOURCES).unwrap(),
            blake3::hash(stage3),
            stage3,
            &self.evidence(&empty),
        )
        .unwrap();
        AttestationBundle {
            schema_version: 1,
            attestations: which
                .iter()
                .map(|&i| {
                    let statement = Statement {
                        schema_version: 1,
                        key_id: format!("lila-{i}"),
                        identity: identity.clone(),
                        issued_at: 100,
                        expires_at: 300,
                    };
                    let signature = hex(&self.keys[i]
                        .sign(&canonical_signing_bytes(&statement).unwrap())
                        .to_bytes());
                    Attestation {
                        statement,
                        signature,
                    }
                })
                .collect(),
        }
    }
}

fn error(e: BootstrapVerifyError) {
    match e {
        BootstrapVerifyError::LockSyntax { .. } => println!("LockSyntax"),
        BootstrapVerifyError::InvalidLockField { field, .. } => {
            println!("InvalidLockField {field}")
        }
        other => println!("{other:?}"),
    }
}

pub(super) fn parse(packet: &[u8]) {
    match parse_lock(packet) {
        Ok(lock) => println!(
            "{} {}",
            lock.quorum.lila_builder_signatures, lock.quorum.aegis_tdx_snp_attested
        ),
        Err(e) => error(e),
    }
}

// Sign the requested stage image with the selected fixture key indices.
// Edits to the parsed record are separate from edits to its wire image.
pub(super) fn measure(quorum: usize, signers: &str, tee: bool, edits: &[&str]) {
    const KEY_COUNT: u8 = 3;
    const REPORT_DATA_BYTES: usize = 64;
    let mut source = honest_lock(quorum, tee);
    let mut signed = STAGE;
    for edit in edits {
        match *edit {
            "lock-digest" => {
                let other = blake3::hash(b"trojaned compiler");
                source.quorum.path_a_stage2 = other;
                source.quorum.path_a_stage3 = other;
                source.quorum.path_b_lean_ddc = other;
            }
            "different-identity" => signed = b"another stage 3",
            _ => (),
        }
    }
    let mut lock = parse_lock(source.to_toml().as_bytes()).unwrap();
    println!("roundtrip {}", source == lock);
    let b = builders(KEY_COUNT);
    let indices: Vec<_> = signers
        .split(',')
        .map(|n| n.parse::<usize>().unwrap())
        .collect();
    let mut bundle = b.sign(&lock, signed, &indices);
    if edits.contains(&"invalid-signature") {
        let sig = &mut bundle.attestations[1].signature;
        sig.replace_range(..1, if sig.starts_with('0') { "1" } else { "0" });
    }
    let changed: [(&str, &[u8]); 2] =
        [SOURCES[0], ("Loom.toml", b"capability_ceiling = [\"Net\"]")];
    let mut e = BootstrapEvidence {
        source_files: &SOURCES,
        lean_spec: SPEC,
        lean_axioms_used: &["propext"],
        stage2: STAGE,
        stage3: STAGE,
        path_b_ddc: STAGE,
        builders: b.evidence(&bundle),
        tee: TeeEvidence::None,
        rewrite: RewriteEvidence::None,
    };
    for edit in edits {
        match *edit {
            "lock-digest" | "different-identity" | "invalid-signature" => (),
            "edit-ddc" => lock.quorum.path_b_lean_ddc = blake3::hash(b"edited"),
            "edit-axiom" => {
                lock.bootstrap.allowed_lean_axioms.push("sorryAx".into());
                e.lean_axioms_used = &["sorryAx"];
            }
            "source" => e.source_files = &changed,
            "spec" => e.lean_spec = b"different spec",
            "choice" => e.lean_axioms_used = &["propext", "Classical.choice"],
            "stage3" => e.stage3 = b"\x7fELF stage-3 with a self-propagating backdoor",
            "path-b" => e.path_b_ddc = b"\x7fELF stage-3' built by vesperc-lean-ddc",
            "empty-report" => e.tee = TeeEvidence::VerifiedReportData([0; REPORT_DATA_BYTES]),
            "report" => {
                let mut data = [0; REPORT_DATA_BYTES];
                data[..blake3::OUT_LEN].copy_from_slice(blake3::hash(STAGE).as_bytes());
                e.tee = TeeEvidence::VerifiedReportData(data);
            }
            "rewrite" => e.rewrite = RewriteEvidence::Certificates(vec![1, 2, 3]),
            other => panic!("unknown edit {other}"),
        }
    }
    match audit_ddc_bootstrap_quorum(&lock, &e) {
        Ok(report) => println!("{} {}", report.fixed_point, report.verified_operators.len()),
        Err(e) => error(e),
    }
}
