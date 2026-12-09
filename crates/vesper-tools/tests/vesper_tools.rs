//! The Vesper `vesper-<tool>` executables against their Rust twins (#6647).
//!
//! Each tool in [`TOOLS`] has a Vesper package under `packages/`. The test
//! builds it with the shipped compiler into `vesper-<tool>` and runs it and the
//! Rust binary of this crate on the same arguments and standard input. The
//! standard output, standard error and exit status must be equal, byte for
//! byte. A tool leaves the Rust table when its row has no difference.
//!
//! The compiler is the one `vesper_tools::compiler::locate` finds
//! (`VESPER_COMPILER`, else `vesper` on `PATH`). Without one the test says so
//! and passes, unless it runs under Bazel (`TEST_SRCDIR` is set).
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

/// One way of running a tool: in a fresh directory holding `files`, with
/// these arguments and standard input. The bytes of every file in `outputs`
/// afterwards (or that it is missing) are compared too.
struct Case {
    args: &'static [&'static str],
    stdin: &'static [u8],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
}

const fn args(args: &'static [&'static str]) -> Case {
    Case {
        args,
        stdin: b"",
        files: &[],
        outputs: &[],
    }
}

/// A run of `args` over `files`, reading back `outputs`.
const fn with_files(
    args: &'static [&'static str],
    files: &'static [(&'static str, &'static [u8])],
    outputs: &'static [&'static str],
) -> Case {
    Case {
        args,
        stdin: b"",
        files,
        outputs,
    }
}

/// A tool with a Vesper package: its name, the Rust binary, the package
/// directory under `packages/` and the cases.
struct Tool {
    name: &'static str,
    rust: &'static str,
    package: &'static str,
    cases: &'static [Case],
}

const VALID: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const UNSAMPLED: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-00";
const FLAG_BITS: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-ff";
const UPPERCASE: &str = "00-0AF7651916CD43DD8448EB211C80319C-b7ad6b7169203331-01";
const VERSION_ONE: &str = "01-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const ZERO_TRACE: &str = "00-00000000000000000000000000000000-b7ad6b7169203331-01";
const ZERO_SPAN: &str = "00-0af7651916cd43dd8448eb211c80319c-0000000000000000-01";
const NO_HYPHEN: &str = "00_0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const SECOND_HYPHEN: &str = "00-0af7651916cd43dd8448eb211c80319c_b7ad6b7169203331-01";
const THIRD_HYPHEN: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331_01";
const BAD_HEX_TRACE: &str = "00-0af7651916cd43dd8448eb211c80319g-b7ad6b7169203331-01";
const BAD_HEX_SPAN: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b716920333z-01";
const BAD_HEX_FLAGS: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-0g";
const BAD_VERSION_DIGIT: &str = "0x-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01";
const TOO_LONG: &str = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01-extra";

const TRACEPARENT_CASES: &[Case] = &[
    args(&[VALID]),
    args(&[VALID, "--json"]),
    args(&["--json", VALID]),
    args(&[UNSAMPLED]),
    args(&[UNSAMPLED, "--json"]),
    args(&[FLAG_BITS, "--json"]),
    args(&[UPPERCASE]),
    args(&[UPPERCASE, "--json"]),
    args(&[VERSION_ONE, "--json"]),
    args(&[ZERO_TRACE, "--json"]),
    args(&[ZERO_SPAN, "--json"]),
    args(&[NO_HYPHEN]),
    args(&[SECOND_HYPHEN, "--json"]),
    args(&[THIRD_HYPHEN]),
    args(&[BAD_HEX_TRACE, "--json"]),
    args(&[BAD_HEX_SPAN]),
    args(&[BAD_HEX_FLAGS, "--json"]),
    args(&[BAD_VERSION_DIGIT, "--json"]),
    args(&[TOO_LONG, "--json"]),
    args(&["short"]),
    args(&["short", "--json"]),
    args(&[""]),
    args(&["", "--json"]),
    args(&[]),
    args(&["--json"]),
    args(&["--help"]),
    args(&["-h"]),
    args(&["--help", "--bogus"]),
    args(&["--bogus", "--help"]),
    args(&["-x"]),
    args(&["-x", "--json"]),
    args(&["--quote\"back\\slash"]),
    args(&["--quote\"back\\slash", "--json"]),
    args(&["--tab\there", "--json"]),
    args(&["--ünïcode", "--json"]),
    args(&[VALID, VALID]),
    args(&[VALID, VALID, "--json"]),
    args(&["--json", "--json", VALID]),
];

const EXECUTABLE_BYTES: &[u8] = b"vesper";
const ARTIFACT: &str = "artifact";
const ARTIFACT_REPORT: &str = "artifact.tee.json";
/// More than two BLAKE3 chunks of 1024 bytes, so the tree has an interior
/// node (the SHA-384 and SHA-512 inputs are 96 and 128 bytes whatever the
/// file holds).
const MULTI_CHUNK_BYTES: &[u8] = &[0xa5; 3000];

const TEE_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["--help", "measure"]),
    args(&[]),
    args(&["measure"]),
    args(&["measure", "a", "b"]),
    args(&["other", "a"]),
    args(&["bogus"]),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, EXECUTABLE_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, b"")],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", ARTIFACT],
        &[(ARTIFACT, MULTI_CHUNK_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", "./artifact"],
        &[(ARTIFACT, EXECUTABLE_BYTES)],
        &[ARTIFACT_REPORT],
    ),
    with_files(
        &["measure", "dir/artifact"],
        &[("dir/artifact", EXECUTABLE_BYTES)],
        &["dir/artifact.tee.json"],
    ),
    with_files(
        &["measure", "quote\"name"],
        &[("quote\"name", EXECUTABLE_BYTES)],
        &["quote\"name.tee.json"],
    ),
    with_files(&["measure", "missing"], &[], &["missing.tee.json"]),
    with_files(
        &["measure", "dir"],
        &[("dir/file", b"x")],
        &["dir.tee.json"],
    ),
];

const JSON_INPUT: &str = "input.json";
/// One byte past the CLI's 1 MiB bound.
const OVER_LIMIT_JSON: &[u8] = &[b' '; 1_048_577];
/// Exactly 1 MiB, so the size check passes and the parse fails.
const AT_LIMIT_JSON: &[u8] = &[b' '; 1_048_576];
/// Nesting of 64 arrays (the parser's depth budget) and of 65.
const DEPTH_64_JSON: &[u8] = &json_nested::<128>(64);
const DEPTH_65_JSON: &[u8] = &json_nested::<130>(65);

/// `depth` opening brackets then as many closing ones.
const fn json_nested<const N: usize>(depth: usize) -> [u8; N] {
    let mut bytes = [b']'; N];
    let mut at = 0;
    while at < depth {
        bytes[at] = b'[';
        at += 1;
    }
    bytes
}

/// A run of `args` over `input.json` holding `contents`.
macro_rules! json_case {
    ($args:expr, $contents:expr $(,)?) => {
        with_files($args, &[(JSON_INPUT, $contents)], &[])
    };
}

const JSON_CASES: &[Case] = &[
    args(&["--help"]),
    args(&["-h"]),
    args(&["check", "--help"]),
    args(&[]),
    args(&["check"]),
    args(&["check", "--json"]),
    args(&["check", JSON_INPUT, "extra"]),
    args(&["check", JSON_INPUT, "--bogus"]),
    args(&["bogus", JSON_INPUT]),
    args(&["check", "missing.json"]),
    args(&["check", "missing.json", "--json"]),
    with_files(&["check", "dir"], &[("dir/file", b"1")], &[]),
    json_case!(&["check", JSON_INPUT], b"{\"a\":[1,2,{\"b\":null}]}"),
    json_case!(
        &["check", JSON_INPUT, "--json"],
        b"{\"a\":[1,2,{\"b\":null}]}",
    ),
    json_case!(&["check", "--json", JSON_INPUT], b"[true]"),
    json_case!(&["check", JSON_INPUT], b"\"text\""),
    json_case!(&["check", JSON_INPUT], b"-1.5e3"),
    json_case!(&["check", JSON_INPUT], b"null"),
    json_case!(&["check", JSON_INPUT], b"  \n true \n"),
    json_case!(&["check", JSON_INPUT], b""),
    json_case!(&["check", JSON_INPUT, "--json"], b""),
    json_case!(&["check", JSON_INPUT], b"[1,2"),
    json_case!(&["check", JSON_INPUT, "--json"], b"[1,2"),
    json_case!(&["check", JSON_INPUT], b"{\"a\":1,\"a\":2}"),
    json_case!(&["check", JSON_INPUT, "--json"], b"{\"a\":1,\"a\":2}"),
    json_case!(&["check", JSON_INPUT], b"{} x"),
    json_case!(&["check", JSON_INPUT], b"[01]"),
    json_case!(&["check", JSON_INPUT], b"\"\xff\""),
    json_case!(&["check", JSON_INPUT], b"\"\\q\""),
    json_case!(&["check", JSON_INPUT], b"\"\\ud800\""),
    json_case!(&["check", JSON_INPUT], OVER_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT, "--json"], OVER_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT], AT_LIMIT_JSON),
    json_case!(&["check", JSON_INPUT], DEPTH_64_JSON),
    json_case!(&["check", JSON_INPUT, "--json"], DEPTH_64_JSON),
    json_case!(&["check", JSON_INPUT], DEPTH_65_JSON),
];

const TOOLS: &[Tool] = &[
    Tool {
        name: "traceparent",
        rust: env!("CARGO_BIN_EXE_vesper-traceparent"),
        package: "vesper-tool-traceparent",
        cases: TRACEPARENT_CASES,
    },
    Tool {
        name: "tee",
        rust: env!("CARGO_BIN_EXE_vesper-tee"),
        package: "vesper-tool-tee",
        cases: TEE_CASES,
    },
    Tool {
        name: "json",
        rust: env!("CARGO_BIN_EXE_vesper-json"),
        package: "vesper-tool-json",
        cases: JSON_CASES,
    },
];

/// Where `packages/` is: beside the crate under Cargo, in the runfiles under
/// Bazel.
fn packages() -> PathBuf {
    for base in [
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
        PathBuf::from("."),
    ] {
        let dir = base.join("packages");
        if dir.is_dir() {
            return fs::canonicalize(dir).unwrap();
        }
    }
    panic!("no packages directory beside the test")
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("vesper-tools-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// What a run left behind: its output and the bytes of each file in
/// `outputs` (`None` when missing).
#[derive(PartialEq, Debug)]
struct Outcome {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    outputs: Vec<Option<Vec<u8>>>,
}

/// Run `exe` on `case` inside the fresh directory `dir`.
fn run(exe: &Path, case: &Case, dir: &Path) -> Outcome {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (name, bytes) in case.files {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
    let mut child = Command::new(exe)
        .args(case.args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    child.stdin.take().unwrap().write_all(case.stdin).unwrap();
    let output = child.wait_with_output().unwrap();
    Outcome {
        status: output.status.code(),
        stdout: output.stdout,
        stderr: output.stderr,
        outputs: case
            .outputs
            .iter()
            .map(|name| fs::read(dir.join(name)).ok())
            .collect(),
    }
}

#[test]
fn vesper_tools_match_their_rust_twins() {
    let compiler = match vesper_tools::compiler::locate() {
        Ok(path) => path,
        Err(e) => {
            assert!(
                std::env::var_os("TEST_SRCDIR").is_none(),
                "no shipped compiler under Bazel: {e}"
            );
            eprintln!("skipped: no shipped compiler ({e})");
            return;
        }
    };
    let packages = packages();
    let dir = scratch("differential");
    let mut differences = vec![];
    for tool in TOOLS {
        let exe = dir.join(format!(
            "vesper-{}{}",
            tool.name,
            std::env::consts::EXE_SUFFIX
        ));
        let built = Command::new(&compiler)
            .arg("build")
            .arg(packages.join(tool.package))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "vesper build {}: {}",
            tool.package,
            String::from_utf8_lossy(&built.stderr)
        );
        for case in tool.cases {
            let rust = run(Path::new(tool.rust), case, &dir.join("rust"));
            let vesper = run(&exe, case, &dir.join("vesper"));
            if rust != vesper {
                differences.push(format!(
                    "vesper-{} {:?}\n  rust:   {rust:?}\n  vesper: {vesper:?}",
                    tool.name, case.args,
                ));
            }
        }
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// The replay tool reads `.vchrono` bundles, which a table of constant bytes
/// cannot hold: this test makes them with `vesper_chrono`, then runs the Rust
/// and the Vesper `replay` over the same files and arguments.
mod replay {
    use super::*;
    use vesper_chrono::{
        Bundle, BundleKey, BundleLimits, FieldRule, FlightRecorder, HopKind, RecorderConfig,
        RedactionPolicy,
    };

    const KEY: [u8; 32] = [7; 32];
    const OTHER_KEY: [u8; 32] = [9; 32];
    const KEY_HEX: &str = "0707070707070707070707070707070707070707070707070707070707070707";
    const OTHER_KEY_HEX: &str = "0909090909090909090909090909090909090909090909090909090909090909";
    const PLACE: u64 = 0xab;
    const MAC_BYTES: usize = 32;
    const MAGIC_BYTES: usize = 8;
    const SECRET: &[u8] = b"hunter2-secret";
    /// How many of the cases succeed and fail in the Rust tool, at least.
    const MIN_OK_CASES: usize = 40;
    const MIN_FAILED_CASES: usize = 60;
    /// Bytes of one wire header of a record.
    const HEADER_BYTES: usize = 32;
    /// Offsets in the body, after the magic: version, flags, metadata length.
    const VERSION_AT: usize = 8;
    const FLAGS_AT: usize = 12;
    const METADATA_LEN_AT: usize = 16;

    fn key() -> BundleKey {
        BundleKey::new(KEY)
    }

    fn recorder() -> FlightRecorder {
        FlightRecorder::new(RecorderConfig::small()).unwrap()
    }

    fn export(rec: &FlightRecorder, policy: &RedactionPolicy, metadata: &[u8]) -> Vec<u8> {
        Bundle::export(rec, policy, metadata, &key()).unwrap()
    }

    fn plain() -> Vec<u8> {
        let mut rec = recorder();
        rec.record_effect(0, 10, 1, 2, b"first").unwrap();
        rec.record_effect(1, 20, 3, 4, b"").unwrap();
        rec.record_effect(300, 20, 0x7fff, 0, b"third payload")
            .unwrap();
        export(&rec, &RedactionPolicy::new(), b"meta")
    }

    fn lineage(finish: Option<HopKind>) -> Vec<u8> {
        let mut rec = recorder();
        let txn = rec.mint_obligation(0, 1, 10, None).unwrap();
        rec.record_inout_write(0, 2, PLACE, 5).unwrap();
        rec.record_obligation_hop(0, 3, txn, HopKind::SinkMove, 11)
            .unwrap();
        let page = rec.mint_obligation(1, 4, 12, Some(txn)).unwrap();
        rec.record_inout_write(1, 5, PLACE, 6).unwrap();
        rec.record_inout_write(2, 6, 0x1_0000_0000, 7).unwrap();
        rec.record_obligation_hop(0, 7, txn, HopKind::Projection { place_hash: 77 }, 13)
            .unwrap();
        rec.record_obligation_hop(1, 8, page, HopKind::ChannelHandoff { to_fiber: 9 }, 14)
            .unwrap();
        rec.record_obligation_hop(0, 9, txn, HopKind::UnpackDischarge, 15)
            .unwrap();
        if let Some(kind) = finish {
            rec.record_obligation_hop(1, 10, page, kind, 16).unwrap();
        }
        export(&rec, &RedactionPolicy::new(), b"")
    }

    fn snapshots() -> Vec<u8> {
        let mut rec = recorder();
        rec.record_effect(0, 1, 1, 0, b"a").unwrap();
        rec.capture_snapshot(2, b"state after one").unwrap();
        rec.record_inout_write(0, 3, PLACE, 1).unwrap();
        rec.capture_snapshot(4, b"state after two").unwrap();
        rec.record_effect(0, 5, 1, 0, b"b").unwrap();
        export(&rec, &RedactionPolicy::new(), b"snap")
    }

    fn truncated() -> Vec<u8> {
        let mut rec = FlightRecorder::new(RecorderConfig {
            ring_bytes: 4096,
            max_records: 8,
            max_payload: 64,
            snapshot_slots: 0,
            snapshot_image_bytes: 0,
        })
        .unwrap();
        let old = rec.mint_obligation(0, 0, 1, None).unwrap();
        for t in 1..10 {
            rec.record_effect(0, t, 1, 0, b"filler").unwrap();
        }
        let child = rec.mint_obligation(1, 10, 2, Some(old)).unwrap();
        rec.record_obligation_hop(1, 11, old, HopKind::SinkMove, 3)
            .unwrap();
        rec.record_obligation_hop(1, 12, child, HopKind::UnpackDischarge, 4)
            .unwrap();
        rec.record_obligation_hop(1, 13, old, HopKind::UnpackDischarge, 5)
            .unwrap();
        export(&rec, &RedactionPolicy::new(), b"")
    }

    fn redacted() -> Vec<u8> {
        let mut rec = recorder();
        let mut payload = b"user=".to_vec();
        payload.extend_from_slice(SECRET);
        rec.record_effect(0, 1, 5, 6, &payload).unwrap();
        rec.record_effect(0, 2, 7, 8, b"0123456789").unwrap();
        rec.capture_snapshot(3, &payload).unwrap();
        let mut policy = RedactionPolicy::new();
        policy.secret_value(SECRET).unwrap();
        policy
            .pii_field(FieldRule {
                effect_id: 7,
                op_tag: 8,
                offset: 2,
                len: 3,
            })
            .unwrap();
        let mut metadata = b"token=".to_vec();
        metadata.extend_from_slice(SECRET);
        export(&rec, &policy, &metadata)
    }

    fn digest() -> Vec<u8> {
        let mut rec = recorder();
        rec.record_effect_digest(0, 1, 5, 6, b"outcome").unwrap();
        rec.record_effect(0, 2, 5, 7, b"kept").unwrap();
        export(&rec, &RedactionPolicy::new(), b"")
    }

    fn empty() -> Vec<u8> {
        export(&recorder(), &RedactionPolicy::new(), b"")
    }

    /// The parsed bundle, changed, sealed again under the same key.
    fn changed(bytes: &[u8], change: impl FnOnce(&mut Bundle)) -> Vec<u8> {
        let mut bundle = Bundle::open(bytes, &key(), &BundleLimits::default()).unwrap();
        change(&mut bundle);
        bundle.seal(&key()).unwrap()
    }

    /// The bytes with the body changed in place, the MAC recomputed.
    fn patched(bytes: &[u8], patch: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
        let mut body = bytes[..bytes.len() - MAC_BYTES].to_vec();
        patch(&mut body);
        let mac = blake3::keyed_hash(&KEY, &body);
        body.extend_from_slice(mac.as_bytes());
        body
    }

    fn put_u32(body: &mut [u8], at: usize, value: u32) {
        body[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }

    /// Where the records start: after the metadata and 28 bytes of counts.
    fn records_at(body: &[u8]) -> usize {
        let metadata = u32::from_le_bytes(
            body[METADATA_LEN_AT..METADATA_LEN_AT + 4]
                .try_into()
                .unwrap(),
        );
        METADATA_LEN_AT + 4 + metadata as usize + 28
    }

    /// A name, the bundle it starts from and the change that breaks it.
    type Damage<'a> = (&'a str, &'a [u8], fn(&mut Bundle));

    fn files() -> Vec<(String, Vec<u8>)> {
        let lineage_open = lineage(Some(HopKind::SinkMove));
        let lineage_leak = lineage(Some(HopKind::Leak));
        let lineage_done = lineage(Some(HopKind::UnpackDischarge));
        let plain = plain();
        let mut files: Vec<(String, Vec<u8>)> = vec![
            ("plain.vchrono".into(), plain.clone()),
            ("empty.vchrono".into(), empty()),
            ("open.vchrono".into(), lineage_open),
            ("leak.vchrono".into(), lineage_leak),
            ("done.vchrono".into(), lineage_done.clone()),
            ("snapshots.vchrono".into(), snapshots()),
            ("truncated.vchrono".into(), truncated()),
            ("redacted.vchrono".into(), redacted()),
            ("digest.vchrono".into(), digest()),
            ("key.raw".into(), KEY.to_vec()),
            ("key.hex".into(), format!("  {KEY_HEX}\n").into_bytes()),
            ("key.upper".into(), KEY_HEX.to_uppercase().into_bytes()),
            ("key.short".into(), b"0707".to_vec()),
            (
                "key.nbsp".into(),
                format!("\u{a0}{KEY_HEX}\u{3000}").into_bytes(),
            ),
            ("key.latin1".into(), vec![0xff; 40]),
            ("other.raw".into(), OTHER_KEY.to_vec()),
        ];
        // Damage that the MAC catches.
        let mut flipped = plain.clone();
        let middle = flipped.len() / 2;
        flipped[middle] ^= 1;
        files.push(("flipped.vchrono".into(), flipped));
        let mut bad_mac = plain.clone();
        *bad_mac.last_mut().unwrap() ^= 1;
        files.push(("badmac.vchrono".into(), bad_mac));
        files.push((
            "short.vchrono".into(),
            plain[..MAGIC_BYTES + MAC_BYTES - 1].to_vec(),
        ));
        let mut bad_magic = plain.clone();
        bad_magic[0] = b'X';
        files.push(("magic.vchrono".into(), bad_magic));
        files.push(("garbage.vchrono".into(), vec![0u8; 100]));
        // Damage under a valid MAC.
        files.push((
            "version.vchrono".into(),
            patched(&plain, |b| put_u32(b, VERSION_AT, 2)),
        ));
        files.push((
            "flags.vchrono".into(),
            patched(&plain, |b| put_u32(b, FLAGS_AT, 1)),
        ));
        files.push((
            "metadata_limit.vchrono".into(),
            patched(&plain, |b| put_u32(b, METADATA_LEN_AT, 2 << 20)),
        ));
        files.push((
            "records_limit.vchrono".into(),
            patched(&plain, |b| {
                let at = records_at(b) - 4;
                put_u32(b, at, 5_000_000);
            }),
        ));
        files.push((
            "payload_limit.vchrono".into(),
            patched(&plain, |b| {
                let at = records_at(b) + HEADER_BYTES - 4;
                put_u32(b, at, 2 << 20);
            }),
        ));
        files.push((
            "truncated_body.vchrono".into(),
            patched(&plain, |b| b.truncate(b.len() - 6)),
        ));
        files.push((
            "trailing.vchrono".into(),
            patched(&plain, |b| b.extend_from_slice(b"xx")),
        ));
        files.push((
            "records_truncated.vchrono".into(),
            patched(&plain, |b| {
                let at = records_at(b);
                b.truncate(at + 4);
            }),
        ));
        // Validation failures of a well-formed encoding.
        let bundle_cases: &[Damage] = &[
            ("v_first_seq.vchrono", &plain, |b| b.evicted_records = 5),
            ("v_range.vchrono", &plain, |b| b.next_seq += 1),
            ("v_consecutive.vchrono", &plain, |b| {
                b.records[1].lamport_seq = 9;
            }),
            ("v_time.vchrono", &plain, |b| b.records[1].time_ns = 1),
            ("v_digest_size.vchrono", &plain, |b| {
                b.records[0].digest = true
            }),
            ("v_inout_size.vchrono", &lineage_done, |b| {
                let at = b
                    .records
                    .iter()
                    .position(|r| r.effect_id == 0xfff0)
                    .unwrap();
                b.records[at].payload.pop();
            }),
            ("v_obligation_size.vchrono", &lineage_done, |b| {
                let at = b
                    .records
                    .iter()
                    .position(|r| r.effect_id == 0xfff1)
                    .unwrap();
                b.records[at].payload.pop();
            }),
            ("v_hop_kind.vchrono", &lineage_done, |b| {
                let at = b
                    .records
                    .iter()
                    .position(|r| r.effect_id == 0xfff1)
                    .unwrap();
                b.records[at].payload[20] = 9;
            }),
            ("v_pad.vchrono", &lineage_done, |b| {
                let at = b
                    .records
                    .iter()
                    .position(|r| r.effect_id == 0xfff0)
                    .unwrap();
                b.records[at].payload[13] = 1;
            }),
            ("v_reserved.vchrono", &plain, |b| {
                b.records[0].effect_id = 0xfff9
            }),
            ("v_scheduler_digest.vchrono", &plain, |b| {
                b.records[0].effect_id = 0xfff3;
                b.records[0].digest = true;
                b.records[0].payload = vec![0; 32];
            }),
            ("v_snapshot_zero.vchrono", &snapshots(), |b| {
                b.snapshots[0].epoch_id = 0
            }),
            ("v_snapshot_after.vchrono", &snapshots(), |b| {
                b.snapshots[1].start_lamport_seq = 99;
            }),
            ("v_snapshot_order.vchrono", &snapshots(), |b| {
                b.snapshots.swap(0, 1)
            }),
            ("v_snapshot_marker.vchrono", &snapshots(), |b| {
                b.snapshots[0].epoch_id = 9
            }),
            ("v_redaction_record.vchrono", &redacted(), |b| {
                b.redactions[0].target = vesper_chrono::RedactionTarget::Record { lamport_seq: 99 };
            }),
            ("v_redaction_snapshot.vchrono", &redacted(), |b| {
                b.redactions[0].target = vesper_chrono::RedactionTarget::Snapshot { epoch_id: 77 };
            }),
            ("v_redaction_range.vchrono", &redacted(), |b| {
                b.redactions[0].len = 999
            }),
            // Replay-time lineage failures behind a valid bundle.
            ("l_double_mint.vchrono", &lineage_done, |b| {
                let at = b
                    .records
                    .iter()
                    .position(|r| r.effect_id == 0xfff1)
                    .unwrap();
                let copy = b.records[at].clone();
                let seq = b.records[at + 1].lamport_seq;
                let mut dup = copy;
                dup.lamport_seq = seq;
                b.records[at + 1] = dup;
            }),
        ];
        for (name, base, change) in bundle_cases {
            files.push(((*name).into(), changed(base, change)));
        }
        files
    }

    fn cases() -> Vec<Vec<String>> {
        let mut cases: Vec<Vec<String>> = Vec::new();
        let mut add = |args: &[&str]| cases.push(args.iter().map(|s| (*s).to_owned()).collect());
        for name in [
            "plain",
            "empty",
            "open",
            "leak",
            "done",
            "snapshots",
            "truncated",
            "redacted",
            "digest",
        ] {
            let file = format!("{name}.vchrono");
            add(&[&file, "--key", KEY_HEX]);
            add(&[&file, "--key", KEY_HEX, "--timeline"]);
            add(&["--timeline", "--key-file", "key.raw", &file]);
            add(&[&file, "--key-file", "key.hex", "--watch", "0xab"]);
            add(&[&file, "--key", KEY_HEX, "--watch", "171", "--before", "5"]);
            add(&[
                &file, "--key", KEY_HEX, "--watch", "0xAB", "--before", "0x2",
            ]);
            add(&[&file, "--key", KEY_HEX, "--watch", "4"]);
            add(&[&file, "--key", KEY_HEX, "--watch", "0xab", "--before", "0"]);
            add(&[&file, "--key", KEY_HEX, "--watch", "0xab", "--before", "99"]);
            add(&[&file, "--key", KEY_HEX, "--lineage", "1"]);
            add(&[&file, "--key", KEY_HEX, "--lineage", "2"]);
            add(&[&file, "--key", KEY_HEX, "--lineage", "3"]);
            add(&[&file, "--key", KEY_HEX, "--lineage", "0"]);
            add(&[
                &file,
                "--key",
                KEY_HEX,
                "--timeline",
                "--watch",
                "0x1",
                "--lineage",
                "2",
            ]);
        }
        for name in [
            "flipped",
            "badmac",
            "short",
            "magic",
            "garbage",
            "version",
            "flags",
            "metadata_limit",
            "records_limit",
            "payload_limit",
            "truncated_body",
            "trailing",
            "records_truncated",
            "v_first_seq",
            "v_range",
            "v_consecutive",
            "v_time",
            "v_digest_size",
            "v_inout_size",
            "v_obligation_size",
            "v_hop_kind",
            "v_pad",
            "v_reserved",
            "v_scheduler_digest",
            "v_snapshot_zero",
            "v_snapshot_after",
            "v_snapshot_order",
            "v_snapshot_marker",
            "v_redaction_record",
            "v_redaction_snapshot",
            "v_redaction_range",
            "l_double_mint",
        ] {
            let file = format!("{name}.vchrono");
            add(&[&file, "--key", KEY_HEX]);
        }
        // Keys.
        add(&["plain.vchrono", "--key", OTHER_KEY_HEX]);
        add(&["plain.vchrono", "--key-file", "other.raw"]);
        add(&["plain.vchrono", "--key-file", "key.upper"]);
        add(&["plain.vchrono", "--key-file", "key.nbsp"]);
        add(&["plain.vchrono", "--key-file", "key.short"]);
        add(&["plain.vchrono", "--key-file", "key.latin1"]);
        add(&["plain.vchrono", "--key-file", "missing.key"]);
        add(&["plain.vchrono", "--key", "0707"]);
        add(&["plain.vchrono", "--key", &format!(" {KEY_HEX} ")]);
        add(&["plain.vchrono", "--key", &KEY_HEX.replace("07", "0g")]);
        add(&["plain.vchrono", "--key", &format!("{KEY_HEX}00")]);
        add(&["plain.vchrono", "--key", ""]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--key", OTHER_KEY_HEX]);
        add(&["plain.vchrono", "--key", OTHER_KEY_HEX, "--key", KEY_HEX]);
        // Arguments.
        add(&[]);
        add(&["--help"]);
        add(&["-h"]);
        add(&["plain.vchrono", "--help", "--bogus"]);
        add(&["--bogus", "--help"]);
        add(&["plain.vchrono"]);
        add(&["--key", KEY_HEX]);
        add(&["--key"]);
        add(&["plain.vchrono", "--key"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "x"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "-1"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "+5"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "0x"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "0x+1"]);
        add(&[
            "plain.vchrono",
            "--key",
            KEY_HEX,
            "--watch",
            "18446744073709551615",
        ]);
        add(&[
            "plain.vchrono",
            "--key",
            KEY_HEX,
            "--watch",
            "18446744073709551616",
        ]);
        add(&[
            "plain.vchrono",
            "--key",
            KEY_HEX,
            "--watch",
            "0xffffffffffffffff",
        ]);
        add(&[
            "plain.vchrono",
            "--key",
            KEY_HEX,
            "--watch",
            "0x10000000000000000",
        ]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--watch", "1_0"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--before", "2"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--before", "bad"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--lineage", "-3"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "--bogus"]);
        add(&["plain.vchrono", "--key", KEY_HEX, "-"]);
        add(&["plain.vchrono", "other.vchrono", "--key", KEY_HEX]);
        add(&["missing.vchrono", "--key", KEY_HEX]);
        add(&[".", "--key", KEY_HEX]);
        cases
    }

    fn run_owned(exe: &Path, args: &[String], files: &[(String, Vec<u8>)], dir: &Path) -> Outcome {
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).unwrap();
        for (name, bytes) in files {
            fs::write(dir.join(name), bytes).unwrap();
        }
        let output = Command::new(exe)
            .args(args)
            .current_dir(dir)
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
        Outcome {
            status: output.status.code(),
            stdout: output.stdout,
            stderr: output.stderr,
            outputs: Vec::new(),
        }
    }

    #[test]
    fn vesper_replay_matches_its_rust_twin() {
        let compiler = match vesper_tools::compiler::locate() {
            Ok(path) => path,
            Err(e) => {
                assert!(
                    std::env::var_os("TEST_SRCDIR").is_none(),
                    "no shipped compiler under Bazel: {e}"
                );
                eprintln!("skipped: no shipped compiler ({e})");
                return;
            }
        };
        let dir = scratch("replay");
        let exe = dir.join(format!("vesper-replay{}", std::env::consts::EXE_SUFFIX));
        let built = Command::new(&compiler)
            .arg("build")
            .arg(packages().join("vesper-tool-replay"))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "vesper build vesper-tool-replay: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let files = files();
        let mut differences = vec![];
        let mut compared = 0;
        let mut succeeded = 0;
        let mut failed = 0;
        for args in cases() {
            let rust = run_owned(
                Path::new(env!("CARGO_BIN_EXE_vesper-replay")),
                &args,
                &files,
                &dir.join("rust"),
            );
            let vesper = run_owned(&exe, &args, &files, &dir.join("vesper"));
            compared += 1;
            match rust.status {
                Some(0) => succeeded += 1,
                _ => failed += 1,
            }
            if rust != vesper {
                differences.push(format!(
                    "vesper-replay {args:?}\n  rust:   {rust:?}\n  vesper: {vesper:?}"
                ));
            }
        }
        let _ = fs::remove_dir_all(&dir);
        assert!(
            differences.is_empty(),
            "{} of {compared} differ:\n{}",
            differences.len(),
            differences.join("\n")
        );
        // The table must exercise both outcomes, or an empty comparison passes.
        assert!(
            succeeded >= MIN_OK_CASES && failed >= MIN_FAILED_CASES,
            "{succeeded} ok, {failed} failed"
        );
    }
}
