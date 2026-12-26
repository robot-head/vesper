//! §42.5 gate acceptance: the honest lock passes; each tampering fails with its
//! own typed error.

use ed25519_dalek::{Signer, SigningKey};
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

fn hex(bytes: &[u8]) -> String {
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
    let keys: Vec<_> = (1..=n).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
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

fn evidence<'a>(
    b: &'a Builders,
    bundle: &'a AttestationBundle,
    stage2: &'a [u8],
    stage3: &'a [u8],
    path_b: &'a [u8],
) -> BootstrapEvidence<'a> {
    BootstrapEvidence {
        source_files: &SOURCES,
        lean_spec: SPEC,
        lean_axioms_used: &["propext"],
        stage2,
        stage3,
        path_b_ddc: path_b,
        builders: b.evidence(bundle),
        tee: TeeEvidence::None,
        rewrite: RewriteEvidence::None,
    }
}

#[test]
fn honest_lock_passes_and_round_trips() {
    let lock = honest_lock(3, false);
    assert_eq!(parse_lock(lock.to_toml().as_bytes()).unwrap(), lock);
    let b = builders(3);
    let bundle = b.sign(&lock, STAGE, &[0, 1, 2]);
    let report = audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE))
        .expect("honest lock passes");
    assert_eq!(report.fixed_point, blake3::hash(STAGE));
    assert_eq!(report.verified_operators.len(), 3);
}

#[test]
fn tampered_lock_digest_fails() {
    let mut lock = honest_lock(3, false);
    let other = blake3::hash(b"trojaned compiler");
    lock.quorum.path_a_stage2 = other;
    lock.quorum.path_a_stage3 = other;
    lock.quorum.path_b_lean_ddc = other;
    let lock = parse_lock(lock.to_toml().as_bytes()).unwrap();
    let b = builders(3);
    let bundle = b.sign(&lock, STAGE, &[0, 1, 2]);
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::TamperedDigest {
            field: "path_a_stage3_blake3",
            locked: other,
            actual: blake3::hash(STAGE),
        })
    );
}

#[test]
fn lock_with_one_tampered_field_is_not_a_fixed_point() {
    let text = honest_lock(3, false).to_toml();
    let fixed = blake3::hash(STAGE).to_hex().to_string();
    let other = blake3::hash(b"x").to_hex().to_string();
    let tampered = text.replacen(
        &format!("path_b_lean_compcert_ddc  = \"blake3:{fixed}\""),
        &format!("path_b_lean_compcert_ddc  = \"blake3:{other}\""),
        1,
    );
    assert_ne!(tampered, text);
    assert_eq!(
        parse_lock(tampered.as_bytes()),
        Err(BootstrapVerifyError::LockNotAtFixedPoint)
    );
}

#[test]
fn missing_signature_fails_quorum() {
    let lock = honest_lock(3, false);
    let b = builders(3);
    let bundle = b.sign(&lock, STAGE, &[0, 2]);
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::InsufficientLilaBuilderQuorum {
            actual: 2,
            min_required: 3,
        })
    );
    // Below the policy's own minimum too.
    let bundle = b.sign(&lock, STAGE, &[1]);
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::InsufficientLilaBuilderQuorum { actual: 1, .. })
    ));
}

#[test]
fn forged_or_mismatched_signature_is_rejected() {
    let lock = honest_lock(2, false);
    let b = builders(3);
    let mut bundle = b.sign(&lock, STAGE, &[0, 1, 2]);
    let mut sig = bundle.attestations[1].signature.clone().into_bytes();
    sig[0] = if sig[0] == b'0' { b'1' } else { b'0' };
    bundle.attestations[1].signature = String::from_utf8(sig).unwrap();
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::BuilderSignatureRejected {
            codes: vec!["invalid_signature".into()],
        })
    );
    // Signatures over a different Stage 3 do not count for this one.
    let bundle = b.sign(&lock, b"another stage 3", &[0, 1, 2]);
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::BuilderSignatureRejected { codes }) if codes.contains(&"identity_mismatch".to_string())
    ));
}

#[test]
fn stage2_stage3_mismatch_fails() {
    let lock = honest_lock(3, false);
    let b = builders(3);
    let bundle = b.sign(&lock, STAGE, &[0, 1, 2]);
    let stage3 = b"\x7fELF stage-3 with a self-propagating backdoor";
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, stage3, STAGE)),
        Err(BootstrapVerifyError::StageFixedPointDivergence {
            stage2: blake3::hash(STAGE),
            stage3: blake3::hash(stage3),
        })
    );
}

#[test]
fn path_b_mismatch_fails() {
    let lock = honest_lock(3, false);
    let b = builders(3);
    let bundle = b.sign(&lock, STAGE, &[0, 1, 2]);
    let path_b = b"\x7fELF stage-3' built by vesperc-lean-ddc";
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, path_b)),
        Err(BootstrapVerifyError::DdcCrossCompilerMismatch {
            stage3_path_a: blake3::hash(STAGE),
            stage3_path_b_ddc: blake3::hash(path_b),
        })
    );
}

#[test]
fn source_spec_and_axioms_are_bound() {
    let lock = honest_lock(2, false);
    let b = builders(2);
    let bundle = b.sign(&lock, STAGE, &[0, 1]);
    let base = evidence(&b, &bundle, STAGE, STAGE, STAGE);

    let changed: [(&str, &[u8]); 2] =
        [SOURCES[0], ("Loom.toml", b"capability_ceiling = [\"Net\"]")];
    let mut e = base.clone();
    e.source_files = &changed;
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::SourceMerkleMismatch { .. })
    ));

    let mut e = base.clone();
    e.lean_spec = b"different spec";
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::LeanSpecMismatch { .. })
    ));

    let mut e = base.clone();
    e.lean_axioms_used = &["propext", "Classical.choice"];
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::DisallowedLeanAxiom {
            axiom: "Classical.choice".into()
        })
    );
}

#[test]
fn tee_attestation_must_bind_the_fixed_point() {
    let lock = honest_lock(2, true);
    let b = builders(2);
    let bundle = b.sign(&lock, STAGE, &[0, 1]);
    let mut e = evidence(&b, &bundle, STAGE, STAGE, STAGE);
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::MissingTeeAttestation)
    );
    e.tee = TeeEvidence::VerifiedReportData([0; 64]);
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::TeeReportDataMismatch)
    );
    let mut data = [0; 64];
    data[..32].copy_from_slice(blake3::hash(STAGE).as_bytes());
    e.tee = TeeEvidence::VerifiedReportData(data);
    assert!(audit_ddc_bootstrap_quorum(&lock, &e).is_ok());
}

#[test]
fn rewrite_certificates_are_verified_by_the_gate() {
    let lock = honest_lock(2, false);
    let b = builders(2);
    let bundle = b.sign(&lock, STAGE, &[0, 1]);
    let mut e = evidence(&b, &bundle, STAGE, STAGE, STAGE);
    e.rewrite = RewriteEvidence::Certificates(vec![1, 2, 3]);
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::InvalidRewriteCertificate { step: 0, .. })
    ));
    let mut valid = cert_new(1);
    push_abortive_hopper(&mut valid, 0);
    e.rewrite = RewriteEvidence::Certificates(valid);
    assert!(audit_ddc_bootstrap_quorum(&lock, &e).is_ok());
}

#[test]
fn specification_example_lock_parses() {
    // The §42.2 listing, verbatim.
    let text = r#"# bootstrap/stage3_ddc.lock — Pinned Hermetic Fixed-Point & Diverse Double-Compile Anchor
[bootstrap]
compiler_package     = "@vesper-lang/compiler"
version              = "1.0.0"
source_merkle_blake3 = "blake3:7a19e4c0f82b31d69a04e581c3b72f109e84d2a16c5b30f9e1d2a4c8b7f60123"
lean_spec_mif        = "mif:blake3:3c8e91a204f7b5d1e6c28094a7b3d5f18290e4c6b1a3f5d790e2c4a6b8d0f1e2"
allowed_lean_axioms  = ["propext", "Quot.sound"]
[fixed_point_quorum]
path_a_stage2_blake3      = "blake3:e9f01b4c8d2a76543210fedcba9876543210fedcba9876543210fedcba987654"
path_a_stage3_blake3      = "blake3:e9f01b4c8d2a76543210fedcba9876543210fedcba9876543210fedcba987654"
path_b_lean_compcert_ddc  = "blake3:e9f01b4c8d2a76543210fedcba9876543210fedcba9876543210fedcba987654"
lila_builder_signatures   = 3
aegis_tdx_snp_attested    = true
"#;
    let lock = parse_lock(text.as_bytes()).unwrap();
    assert_eq!(lock.quorum.lila_builder_signatures, 3);
    assert!(lock.quorum.aegis_tdx_snp_attested);
}

#[test]
fn malformed_locks_are_typed_errors() {
    let good = honest_lock(3, false).to_toml();
    type Check = fn(&BootstrapVerifyError) -> bool;
    let cases: Vec<(String, Check)> = vec![
        (
            good.replace("aegis_tdx_snp_attested", "aegis_tdx_snp_attested_x"),
            |e| matches!(e, BootstrapVerifyError::LockSyntax { .. }),
        ),
        (format!("{good}extra = 1\n"), |e| {
            matches!(e, BootstrapVerifyError::LockSyntax { .. })
        }),
        (good.replacen("blake3:", "sha256:", 1), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "source_merkle_blake3",
                    ..
                }
            )
        }),
        (good.replace("= 3\n", "= 1\n"), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "lila_builder_signatures",
                    ..
                }
            )
        }),
        (good.replace("= 3\n", "= -3\n"), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "lila_builder_signatures",
                    ..
                }
            )
        }),
        (good.replace("\"Quot.sound\"", "\"sorryAx\""), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "allowed_lean_axioms",
                    ..
                }
            )
        }),
        (good.replace("\"Quot.sound\"", "\"propext\""), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "allowed_lean_axioms",
                    ..
                }
            )
        }),
        (good.replace("\"1.0.0\"", "\"1.0\""), |e| {
            matches!(
                e,
                BootstrapVerifyError::InvalidLockField {
                    field: "version",
                    ..
                }
            )
        }),
        (
            good.replace("@vesper-lang/compiler", "not a package"),
            |e| {
                matches!(
                    e,
                    BootstrapVerifyError::InvalidLockField {
                        field: "compiler_package",
                        ..
                    }
                )
            },
        ),
    ];
    for (text, expected) in cases {
        assert_ne!(text, good);
        let err = parse_lock(text.as_bytes()).unwrap_err();
        assert!(expected(&err), "{err:?} for\n{text}");
    }
    assert!(matches!(
        parse_lock(&[0xff, 0xfe]),
        Err(BootstrapVerifyError::LockSyntax { .. })
    ));
    assert!(matches!(
        parse_lock(&vec![b'#'; MAX_LOCK_BYTES + 1]),
        Err(BootstrapVerifyError::LockTooLarge { .. })
    ));
    // Upper-case hex is not canonical.
    let fixed = blake3::hash(STAGE).to_hex().to_string();
    let upper = good.replace(&fixed, &fixed.to_uppercase());
    assert!(matches!(
        parse_lock(upper.as_bytes()),
        Err(BootstrapVerifyError::InvalidLockField { .. })
    ));
}

#[test]
fn source_merkle_is_order_independent_and_rejects_duplicates() {
    let a = source_merkle(&SOURCES).unwrap();
    let b = source_merkle(&[SOURCES[1], SOURCES[0]]).unwrap();
    assert_eq!(a, b);
    assert!(source_merkle(&[SOURCES[0], SOURCES[0]]).is_err());
    // Moving bytes between the path and the content changes the root.
    assert_ne!(
        source_merkle(&[("ab", b"c")]).unwrap(),
        source_merkle(&[("a", b"bc")]).unwrap()
    );
}

#[test]
fn rewrite_hook_rejects_empty_and_malformed_chains() {
    assert_refused(&[], 0, "header");
    assert_refused(&cert_new(0), 0, "1..=4096");
    let mut trailing = cert_new(1);
    push_abortive_hopper(&mut trailing, 0);
    trailing.push(0);
    assert_refused(&trailing, 1, "trailing");
    let mut short = cert_new(2);
    push_abortive_hopper(&mut short, 0);
    assert_refused(&short, 1, "step tag");
}

#[test]
fn a_lock_edited_after_parsing_is_revalidated() {
    let b = builders(2);
    let mut lock = honest_lock(2, false);
    let bundle = b.sign(&lock, STAGE, &[0, 1]);
    lock.quorum.path_b_lean_ddc = blake3::hash(b"edited");
    assert_eq!(
        audit_ddc_bootstrap_quorum(&lock, &evidence(&b, &bundle, STAGE, STAGE, STAGE)),
        Err(BootstrapVerifyError::LockNotAtFixedPoint)
    );
    let mut lock = honest_lock(2, false);
    lock.bootstrap.allowed_lean_axioms.push("sorryAx".into());
    let mut e = evidence(&b, &bundle, STAGE, STAGE, STAGE);
    e.lean_axioms_used = &["sorryAx"];
    assert!(matches!(
        audit_ddc_bootstrap_quorum(&lock, &e),
        Err(BootstrapVerifyError::InvalidLockField {
            field: "allowed_lean_axioms",
            ..
        })
    ));
}

const WIDTH_U8: u8 = 0;
const WIDTH_U32: u8 = 1;
const WIDTH_U64: u8 = 2;
const WIDTH_I64: u8 = 3;

const OP_ADD: u8 = 0;
const OP_SUB: u8 = 1;
const OP_MUL: u8 = 2;

const RULE_ADD_ZERO: u8 = 1;
const RULE_MUL_ZERO_TOTAL: u8 = 6;
const RULE_W_ADD_ASSOC: u8 = 14;
const RULE_W_ADD_CANCEL_TOTAL: u8 = 16;
const RULE_CHECKED_CONST_FOLD: u8 = 19;
const RULE_WRAPPING_CONST_FOLD: u8 = 20;

const SORT_INLINE_FIELD: u8 = 0;
const SORT_BOXED_CELL: u8 = 1;

const STEP_INT: u8 = 1;
const STEP_FIP_HOLE: u8 = 2;
const STEP_HANDLER: u8 = 3;

const TERM_CONST: u8 = 1;
const TERM_VAR: u8 = 2;
const TERM_CHECKED: u8 = 3;
const TERM_WRAPPING: u8 = 4;

const FIP_OPEN_BLOCK: u8 = 1;
const FIP_FILL_CTOR: u8 = 2;
const FIP_FILL_LEAF: u8 = 3;
const FIP_CLOSE_BLOCK: u8 = 4;
const FIP_GIVE_UP: u8 = 5;
const FIP_FAIL_BLOCK: u8 = 6;

const HANDLER_TAIL_LINEAR_FUSE: u8 = 1;
const HANDLER_ABORTIVE_HOPPER: u8 = 2;

fn cert_new(steps: u16) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"VRWC");
    out.push(1);
    out.extend_from_slice(&steps.to_le_bytes());
    out
}

fn push_int_step(out: &mut Vec<u8>, width: u8, rule: u8) {
    out.push(STEP_INT);
    out.push(width);
    out.push(rule);
}

fn push_const(out: &mut Vec<u8>, value: i128) {
    let bits = value as u128;
    out.push(TERM_CONST);
    out.extend_from_slice(&(bits as u64).to_le_bytes());
    out.extend_from_slice(&((bits >> 64) as u64).to_le_bytes());
}

fn push_var(out: &mut Vec<u8>, id: u32) {
    out.push(TERM_VAR);
    out.extend_from_slice(&id.to_le_bytes());
}

fn push_checked(out: &mut Vec<u8>, op: u8) {
    out.push(TERM_CHECKED);
    out.push(op);
}

fn push_wrapping(out: &mut Vec<u8>, op: u8) {
    out.push(TERM_WRAPPING);
    out.push(op);
}

fn push_fip_step(out: &mut Vec<u8>, ops: u16) {
    out.push(STEP_FIP_HOLE);
    out.extend_from_slice(&ops.to_le_bytes());
}

fn push_open_block(out: &mut Vec<u8>, hole: u32, sort: u8) {
    out.push(FIP_OPEN_BLOCK);
    out.extend_from_slice(&hole.to_le_bytes());
    out.push(sort);
}

fn push_fill_ctor(
    out: &mut Vec<u8>,
    parent: u32,
    expected: u8,
    first_child: u32,
    children: u16,
    child_sort: u8,
) {
    out.push(FIP_FILL_CTOR);
    out.extend_from_slice(&parent.to_le_bytes());
    out.push(expected);
    out.extend_from_slice(&first_child.to_le_bytes());
    out.extend_from_slice(&children.to_le_bytes());
    out.push(child_sort);
}

fn push_fill_leaf(out: &mut Vec<u8>, hole: u32, expected: u8, value_age: u32) {
    out.push(FIP_FILL_LEAF);
    out.extend_from_slice(&hole.to_le_bytes());
    out.push(expected);
    out.extend_from_slice(&value_age.to_le_bytes());
}

fn push_close_block(out: &mut Vec<u8>) {
    out.push(FIP_CLOSE_BLOCK);
}

fn push_give_up(out: &mut Vec<u8>, hole: u32) {
    out.push(FIP_GIVE_UP);
    out.extend_from_slice(&hole.to_le_bytes());
}

fn push_fail_block(out: &mut Vec<u8>) {
    out.push(FIP_FAIL_BLOCK);
}

fn push_tail_fuse(out: &mut Vec<u8>, linear: bool, state_words: u16) {
    out.push(STEP_HANDLER);
    out.push(HANDLER_TAIL_LINEAR_FUSE);
    out.push(u8::from(linear));
    out.extend_from_slice(&state_words.to_le_bytes());
}

fn push_abortive_hopper(out: &mut Vec<u8>, live: u32) {
    out.push(STEP_HANDLER);
    out.push(HANDLER_ABORTIVE_HOPPER);
    out.extend_from_slice(&live.to_le_bytes());
}

fn push_times_zero(out: &mut Vec<u8>, width: u8, wrapping: bool) {
    push_int_step(out, width, RULE_MUL_ZERO_TOTAL);
    push_checked(out, OP_MUL);
    if wrapping {
        push_wrapping(out, OP_ADD);
    } else {
        push_checked(out, OP_ADD);
    }
    push_var(out, 0);
    push_const(out, 1);
    push_const(out, 0);
    push_const(out, 0);
}

fn fold_cert(width: u8, wrapping: bool, op: u8, a: i128, b: i128, result: i128) -> Vec<u8> {
    let mut cert = cert_new(1);
    if wrapping {
        push_int_step(&mut cert, width, RULE_WRAPPING_CONST_FOLD);
        push_wrapping(&mut cert, op);
    } else {
        push_int_step(&mut cert, width, RULE_CHECKED_CONST_FOLD);
        push_checked(&mut cert, op);
    }
    push_const(&mut cert, a);
    push_const(&mut cert, b);
    push_const(&mut cert, result);
    cert
}

fn assert_refused(cert: &[u8], expected_step: usize, needle: &str) {
    match verify_rewrite_certificate_chain(cert) {
        Err(BootstrapVerifyError::InvalidRewriteCertificate { step, reason }) => {
            assert_eq!(step, expected_step, "unexpected step for reason: {reason}");
            assert!(
                reason.contains(needle),
                "expected reason containing {needle:?}, got {reason:?}"
            );
        }
        other => panic!("expected InvalidRewriteCertificate, got {other:?}"),
    }
}

#[test]
fn rewrite_accepts_a_chain_over_all_three_domains() {
    let mut cert = cert_new(4);
    push_times_zero(&mut cert, WIDTH_I64, true);
    push_fip_step(&mut cert, 5);
    push_open_block(&mut cert, 0, SORT_BOXED_CELL);
    push_fill_ctor(&mut cert, 0, SORT_BOXED_CELL, 1, 2, SORT_INLINE_FIELD);
    push_fill_leaf(&mut cert, 1, SORT_INLINE_FIELD, 1);
    push_fill_leaf(&mut cert, 2, SORT_INLINE_FIELD, 0);
    push_close_block(&mut cert);
    push_tail_fuse(&mut cert, true, 2);
    push_abortive_hopper(&mut cert, 0);
    assert!(verify_rewrite_certificate_chain(&cert).is_ok());
}

#[test]
fn rewrite_refuses_overflow_erasure_and_validates_width_folds() {
    let mut non_total = cert_new(1);
    push_times_zero(&mut non_total, WIDTH_U8, false);
    assert_refused(
        &non_total,
        0,
        "non-total subexpression in checked mul-by-zero",
    );

    assert!(
        verify_rewrite_certificate_chain(&fold_cert(WIDTH_U8, true, OP_ADD, 200, 100, 44)).is_ok()
    );
    assert!(
        verify_rewrite_certificate_chain(&fold_cert(WIDTH_U8, false, OP_ADD, 200, 55, 255)).is_ok()
    );
    assert_refused(
        &fold_cert(WIDTH_U8, false, OP_ADD, 200, 100, 300),
        0,
        "outside width bounds",
    );
    assert_refused(
        &fold_cert(WIDTH_U8, false, OP_ADD, 200, 100, 44),
        0,
        "does not match catalog theorem",
    );
    assert!(
        verify_rewrite_certificate_chain(&fold_cert(WIDTH_U32, true, OP_SUB, 0, 1, 4_294_967_295))
            .is_ok()
    );
    assert!(
        verify_rewrite_certificate_chain(&fold_cert(
            WIDTH_U64,
            true,
            OP_MUL,
            18_446_744_073_709_551_615,
            18_446_744_073_709_551_615,
            1
        ))
        .is_ok()
    );
    assert_refused(
        &fold_cert(
            WIDTH_U64,
            false,
            OP_MUL,
            18_446_744_073_709_551_615,
            18_446_744_073_709_551_615,
            1,
        ),
        0,
        "does not match catalog theorem",
    );
    assert!(
        verify_rewrite_certificate_chain(&fold_cert(
            WIDTH_I64,
            true,
            OP_ADD,
            9_223_372_036_854_775_807,
            1,
            -9_223_372_036_854_775_808
        ))
        .is_ok()
    );
    assert!(
        verify_rewrite_certificate_chain(&fold_cert(WIDTH_I64, false, OP_MUL, -3, 7, -21)).is_ok()
    );
}

#[test]
fn rewrite_structural_and_totality_rules_match_vesper_checker() {
    let mut good = cert_new(1);
    push_int_step(&mut good, WIDTH_U32, RULE_W_ADD_ASSOC);
    push_wrapping(&mut good, OP_ADD);
    push_wrapping(&mut good, OP_ADD);
    push_var(&mut good, 0);
    push_var(&mut good, 1);
    push_var(&mut good, 2);
    push_wrapping(&mut good, OP_ADD);
    push_var(&mut good, 0);
    push_wrapping(&mut good, OP_ADD);
    push_var(&mut good, 1);
    push_var(&mut good, 2);
    assert!(verify_rewrite_certificate_chain(&good).is_ok());

    let mut bad = cert_new(1);
    push_int_step(&mut bad, WIDTH_U32, RULE_W_ADD_ASSOC);
    push_wrapping(&mut bad, OP_ADD);
    push_wrapping(&mut bad, OP_ADD);
    push_var(&mut bad, 0);
    push_var(&mut bad, 1);
    push_var(&mut bad, 2);
    push_wrapping(&mut bad, OP_ADD);
    push_var(&mut bad, 0);
    push_wrapping(&mut bad, OP_ADD);
    push_var(&mut bad, 2);
    push_var(&mut bad, 1);
    assert_refused(&bad, 0, "does not match catalog theorem");

    let mut cancel = cert_new(1);
    push_int_step(&mut cancel, WIDTH_U64, RULE_W_ADD_CANCEL_TOTAL);
    push_wrapping(&mut cancel, OP_SUB);
    push_wrapping(&mut cancel, OP_ADD);
    push_var(&mut cancel, 0);
    push_checked(&mut cancel, OP_ADD);
    push_var(&mut cancel, 1);
    push_const(&mut cancel, 1);
    push_checked(&mut cancel, OP_ADD);
    push_var(&mut cancel, 1);
    push_const(&mut cancel, 1);
    push_var(&mut cancel, 0);
    assert_refused(&cancel, 0, "non-total cancelled operand");
}

#[test]
fn rewrite_fip_and_handler_rules_match_vesper_checker() {
    let mut escape = cert_new(1);
    push_fip_step(&mut escape, 3);
    push_open_block(&mut escape, 0, SORT_INLINE_FIELD);
    push_fill_leaf(&mut escape, 0, SORT_INLINE_FIELD, 2);
    push_close_block(&mut escape);
    assert_refused(&escape, 0, "inner destination age escapes");

    let mut open = cert_new(1);
    push_fip_step(&mut open, 2);
    push_open_block(&mut open, 0, SORT_INLINE_FIELD);
    push_close_block(&mut open);
    assert_refused(&open, 0, "hole of its age open");

    let mut twice = cert_new(1);
    push_fip_step(&mut twice, 4);
    push_open_block(&mut twice, 0, SORT_INLINE_FIELD);
    push_fill_leaf(&mut twice, 0, SORT_INLINE_FIELD, 0);
    push_fill_leaf(&mut twice, 0, SORT_INLINE_FIELD, 0);
    push_close_block(&mut twice);
    assert_refused(&twice, 0, "double fill of write-once leaf hole");

    let mut failed = cert_new(1);
    push_fip_step(&mut failed, 3);
    push_open_block(&mut failed, 0, SORT_INLINE_FIELD);
    push_give_up(&mut failed, 0);
    push_fail_block(&mut failed);
    assert!(verify_rewrite_certificate_chain(&failed).is_ok());

    let mut returned = cert_new(1);
    push_fip_step(&mut returned, 3);
    push_open_block(&mut returned, 0, SORT_INLINE_FIELD);
    push_give_up(&mut returned, 0);
    push_close_block(&mut returned);
    assert_refused(&returned, 0, "gave up a hole cannot return");

    let mut written = cert_new(1);
    push_fip_step(&mut written, 4);
    push_open_block(&mut written, 0, SORT_INLINE_FIELD);
    push_give_up(&mut written, 0);
    push_fill_leaf(&mut written, 0, SORT_INLINE_FIELD, 0);
    push_fail_block(&mut written);
    assert_refused(&written, 0, "filling a hole that was given up");

    let mut child_block = cert_new(1);
    push_fip_step(&mut child_block, 7);
    push_open_block(&mut child_block, 0, SORT_INLINE_FIELD);
    push_fill_ctor(
        &mut child_block,
        0,
        SORT_INLINE_FIELD,
        1,
        1,
        SORT_INLINE_FIELD,
    );
    push_open_block(&mut child_block, 2, SORT_INLINE_FIELD);
    push_fill_leaf(&mut child_block, 2, SORT_INLINE_FIELD, 2);
    push_close_block(&mut child_block);
    push_fill_leaf(&mut child_block, 1, SORT_INLINE_FIELD, 1);
    push_close_block(&mut child_block);
    assert!(verify_rewrite_certificate_chain(&child_block).is_ok());

    let mut stray = cert_new(1);
    push_fip_step(&mut stray, 1);
    push_close_block(&mut stray);
    assert_refused(&stray, 0, "no destination hole block is open");

    let mut left = cert_new(1);
    push_fip_step(&mut left, 2);
    push_open_block(&mut left, 0, SORT_INLINE_FIELD);
    push_fill_leaf(&mut left, 0, SORT_INLINE_FIELD, 0);
    assert_refused(&left, 0, "ends inside a block");

    let mut hop = cert_new(1);
    push_abortive_hopper(&mut hop, 1);
    assert_refused(&hop, 0, "abandons live linear frame resource");

    let mut fuse = cert_new(1);
    push_tail_fuse(&mut fuse, false, 0);
    assert_refused(&fuse, 0, "requires a linear continuation");
}

fn nested_cert(depth: usize) -> Vec<u8> {
    let mut cert = cert_new(1);
    push_int_step(&mut cert, WIDTH_U64, RULE_ADD_ZERO);
    push_checked(&mut cert, OP_ADD);
    for _ in 1..depth {
        push_checked(&mut cert, OP_ADD);
    }
    push_var(&mut cert, 0);
    for _ in 1..depth {
        push_const(&mut cert, 0);
    }
    push_const(&mut cert, 0);
    push_var(&mut cert, 0);
    cert
}

#[test]
fn rewrite_bounds_term_depth() {
    assert_refused(
        &nested_cert(vesper_codegen_verified::rewrite_cert::MAX_TERM_DEPTH),
        0,
        "does not match catalog theorem",
    );
    assert_refused(
        &nested_cert(vesper_codegen_verified::rewrite_cert::MAX_TERM_DEPTH + 1),
        0,
        "overly deep lhs integer term",
    );
}
