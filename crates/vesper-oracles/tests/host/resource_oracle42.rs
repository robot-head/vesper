//! Observe genuine finite-model sessions. The Vesper consumer checks the
//! complete value, ownership, stage, framing and retirement expectations.
#[path = "../../src/bin/resource_oracle42/mod.rs"]
pub mod oracle;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use oracle::process::{self, Config, Session};
use oracle::protocol::{self, Outcome, Request, SourceRow, TypeRow, ValueRow};
use std::{
    fs,
    io::{self, Cursor, Read, Write},
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
};
use trace::Trace;

static GENUINE_SESSION: Mutex<()> = Mutex::new(());

const BINARY: &str = "VESPER_ORACLES_TEST";
const SUITE: &str = "oracles";
const RAW_NODES: usize = 0;
const TYPE_NODES: usize = 3;
const VALUE_NODES: usize = 5;
const INITIAL_VALUES: usize = 7;
const RESOURCES: usize = 11;
const EVENTS: usize = 12;
const FUEL: usize = 13;
const SHORT_IO: usize = 5;
const HEADER: usize = size_of::<u32>();
const FOOTER_RESERVE: usize = 512;
const STALL_MS: u64 = 300;
const STDERR_BYTES: usize = 1024;
const EOF_TIMEOUT_SECS: u64 = 5;
const SOURCE_CAP: usize = 4 * 1024 * 1024;
const VALUE_DEPTH: usize = 10;
const TREE_INPUTS: usize = 64;

fn json<T: serde::Serialize>(t: &mut Trace, value: &T) {
    t.bytes(&serde_json::to_vec(value).unwrap());
}
fn status<T, E>(t: &mut Trace, result: Result<T, E>) {
    t.words(&[u64::from(result.is_ok())]);
}

const FIXTURES: &[(&str, &[u8])] = &[
    (
        "affine_branch",
        include_bytes!("../fixtures/resource_oracle42/affine_branch.json"),
    ),
    (
        "branch_mints",
        include_bytes!("../fixtures/resource_oracle42/branch_mints.json"),
    ),
    (
        "branch_ownership",
        include_bytes!("../fixtures/resource_oracle42/branch_ownership.json"),
    ),
    (
        "copy_inputs",
        include_bytes!("../fixtures/resource_oracle42/copy_inputs.json"),
    ),
    (
        "duplicate_use",
        include_bytes!("../fixtures/resource_oracle42/duplicate_use.json"),
    ),
    (
        "dynamic_growth",
        include_bytes!("../fixtures/resource_oracle42/dynamic_growth.json"),
    ),
    (
        "field_modality",
        include_bytes!("../fixtures/resource_oracle42/field_modality.json"),
    ),
    (
        "literal_out_of_range",
        include_bytes!("../fixtures/resource_oracle42/literal_out_of_range.json"),
    ),
    (
        "mint_consume",
        include_bytes!("../fixtures/resource_oracle42/mint_consume.json"),
    ),
    (
        "natural",
        include_bytes!("../fixtures/resource_oracle42/natural.json"),
    ),
    (
        "return_ticket",
        include_bytes!("../fixtures/resource_oracle42/return_ticket.json"),
    ),
    (
        "sequential_resources",
        include_bytes!("../fixtures/resource_oracle42/sequential_resources.json"),
    ),
    (
        "type_mismatch",
        include_bytes!("../fixtures/resource_oracle42/type_mismatch.json"),
    ),
    (
        "unit",
        include_bytes!("../fixtures/resource_oracle42/unit.json"),
    ),
    (
        "unknown_variable",
        include_bytes!("../fixtures/resource_oracle42/unknown_variable.json"),
    ),
    (
        "unpack_owners",
        include_bytes!("../fixtures/resource_oracle42/unpack_owners.json"),
    ),
    (
        "unpack_values",
        include_bytes!("../fixtures/resource_oracle42/unpack_values.json"),
    ),
    (
        "unused_linear",
        include_bytes!("../fixtures/resource_oracle42/unused_linear.json"),
    ),
];

fn request(name: &str) -> Request {
    let bytes = FIXTURES.iter().find(|(n, _)| *n == name).unwrap().1;
    let (_, request) = protocol::decode_request(bytes).expect("fixed typed request fixture");
    request
}

/// The repository root: the oracle reads the fixed Lean sources under `lean/`.
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn config(repo_root: PathBuf) -> Config {
    Config {
        lean: std::env::var_os("VESPER_LEAN").map_or_else(|| PathBuf::from("lean"), PathBuf::from),
        repo_root,
        artifact_dir: None,
        limits: Default::default(),
    }
}

fn observe(t: &mut Trace, session: &mut Session, request: &Request) {
    let response = session.evaluate(request).expect("genuine worker response");
    t.words(&[response.sequence]);
    json(t, &response.stage());
    match response.outcome {
        Outcome::Evaluation(value) => {
            json(t, &value.checked);
            json(t, &value.status);
            t.words(&[value.transition_count]);
            json(t, &value.events);
            json(t, &value.residual);
            json(t, &value.ledger);
        }
        Outcome::CheckSemantic {
            error,
            source_stats,
        } => {
            json(t, &error);
            t.words(&[source_stats.nodes]);
        }
        Outcome::CheckProfile { reason, .. } => json(t, &reason),
        Outcome::ValidationError(error) => json(t, &error),
        Outcome::InvocationError { checked, error } => {
            json(t, &checked);
            json(t, &error);
        }
        Outcome::EvalAdmissionError { error, .. } => json(t, &error),
    }
}

#[test]
fn genuine_worker_static_stages_values_ownership_and_limited_prefixes() {
    let _lease = GENUINE_SESSION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let mut session =
        process::start(&config(repo_root())).expect("required genuine pinned Lean worker");
    let mut t = Trace::default();
    fixtures(&mut t);
    let mut run = |r: &Request| observe(&mut t, &mut session, r);
    run(&request("unit"));
    run(&request("natural"));
    let mut copy = request("copy_inputs");
    run(&copy);
    copy.fuel = 1;
    run(&copy);
    copy.fuel = 2;
    copy.input_values[0] = vec![ValueRow::Nat(protocol::Natural::from_u64(11))];
    run(&copy);
    run(&request("return_ticket"));
    let mint_consume = request("mint_consume");
    run(&mint_consume);
    let mut short = mint_consume.clone();
    short.fuel = 2;
    run(&short);
    short.fuel = 0;
    run(&short);
    let mut terminal = request("unit");
    terminal.limits[RESOURCES] = 0;
    terminal.limits[EVENTS] = 0;
    terminal.limits[FUEL] = 0;
    run(&terminal);
    run(&request("sequential_resources"));
    let mut branch = request("branch_mints");
    run(&branch);
    branch.input_values[0] = vec![ValueRow::Nat(protocol::Natural::from_u64(7))];
    run(&branch);
    for name in [
        "unpack_values",
        "unpack_owners",
        "unknown_variable",
        "literal_out_of_range",
        "unused_linear",
        "duplicate_use",
        "type_mismatch",
        "field_modality",
        "branch_ownership",
        "affine_branch",
    ] {
        run(&request(name));
    }
    let mut bounded = request("unit");
    bounded.limits[TYPE_NODES] = 0;
    run(&bounded);
    let mut invalid_limits = request("unit");
    invalid_limits.limits[RAW_NODES] = 1025;
    run(&invalid_limits);
    let mut raw_nodes = request("unit");
    raw_nodes.limits[RAW_NODES] = 0;
    run(&raw_nodes);
    let mut duplicated_site = mint_consume.clone();
    duplicated_site.source[0] = SourceRow::Mint { site: 0 };
    run(&duplicated_site);
    let mut noncopy = request("branch_mints");
    noncopy.input_types[0] = vec![TypeRow::Ticket];
    run(&noncopy);
    for values in [
        vec![],
        vec![vec![ValueRow::Unit]],
        vec![vec![ValueRow::Handle(0)]],
        vec![vec![ValueRow::Nat(
            protocol::Natural::parse("18446744073709551616").unwrap(),
        )]],
    ] {
        let mut wrong = request("branch_mints");
        wrong.input_values = values;
        run(&wrong);
    }
    let mut initial_capacity = request("branch_mints");
    initial_capacity.limits[INITIAL_VALUES] = 0;
    run(&initial_capacity);
    let mut admission = request("unit");
    admission.fuel = 4;
    admission.limits[FUEL] = 3;
    run(&admission);
    let mut prefix = request("sequential_resources");
    prefix.limits[RESOURCES] = 1;
    run(&prefix);
    let mut event_prefix = mint_consume;
    event_prefix.limits[EVENTS] = 1;
    run(&event_prefix);
    let mut growth = request("dynamic_growth");
    growth.limits[VALUE_NODES] = 4;
    run(&growth);
    growth.limits[VALUE_NODES] = 7;
    run(&growth);
    let evidence = session
        .finish()
        .expect("exact BYE, EOF, successful exit and identities");
    t.words(&[u64::from(evidence.completed), evidence.requests]);
    t.words(&evidence.counters);
    t.words(&[evidence.framed_bytes, evidence.artifacts.len() as u64]);
    t.bytes(evidence.transcript_blake3.as_bytes());
    t.verdict("genuine_worker_static_stages_values_ownership_and_limited_prefixes");
    eprintln!(
        "RESOURCE_ORACLE42_SESSION_EVIDENCE {}",
        serde_json::to_string(&evidence).unwrap()
    );
    eprintln!("RESOURCE_ORACLE42_STAGE_COUNTS {:?}", evidence.counters);
}

struct ShortReader {
    bytes: Cursor<Vec<u8>>,
    stride: usize,
}
impl Read for ShortReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let n = out.len().min(self.stride);
        self.bytes.read(&mut out[..n])
    }
}
struct ShortWriter {
    bytes: Vec<u8>,
    stride: usize,
}
impl Write for ShortWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = bytes.len().min(self.stride);
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn fixtures(t: &mut Trace) {
    for (name, bytes) in FIXTURES {
        let (sequence, request) = protocol::decode_request(bytes).unwrap();
        let encoded = protocol::encode_request(sequence, &request).unwrap();
        t.bytes(name.as_bytes());
        t.words(&[sequence]);
        json(t, &(sequence, request));
        json(t, &protocol::decode_request(&encoded).unwrap());
    }
}

#[test]
fn production_codec_fixed_requests_short_io_and_hostile_lexical_envelope() {
    let mut t = Trace::default();
    fixtures(&mut t);
    let payload = protocol::encode_request(0, &request("unit")).unwrap();
    t.bytes(&payload);
    for stride in 1..=SHORT_IO {
        let mut writer = ShortWriter {
            bytes: Vec::new(),
            stride,
        };
        protocol::write_frame(&mut writer, &payload, protocol::REQUEST_CAP).unwrap();
        t.bytes(&writer.bytes);
        for read_stride in 1..=SHORT_IO {
            let mut reader = ShortReader {
                bytes: Cursor::new(writer.bytes.clone()),
                stride: read_stride,
            };
            let first = protocol::read_frame(&mut reader, protocol::REQUEST_CAP).unwrap();
            t.bytes(&first.unwrap_or_default());
            t.words(&[u64::from(
                protocol::read_frame(&mut reader, protocol::REQUEST_CAP)
                    .unwrap()
                    .is_some(),
            )]);
        }
        for cut in 1..writer.bytes.len() {
            let mut truncated = Cursor::new(writer.bytes[..cut].to_vec());
            status(
                &mut t,
                protocol::read_frame(&mut truncated, protocol::REQUEST_CAP),
            );
        }
    }
    for size in [
        0,
        u32::try_from(protocol::REQUEST_CAP + 1).unwrap(),
        u32::MAX,
    ] {
        let mut bytes = Cursor::new(size.to_le_bytes().to_vec());
        status(
            &mut t,
            protocol::read_frame(&mut bytes, protocol::REQUEST_CAP),
        );
        t.words(&[bytes.position()]);
    }
    for invalid in [
        b"{}".as_slice(),
        b"true",
        b"null",
        b"[-1]",
        b"[1.0]",
        b"[1e2]",
        b"[01]",
        br#"["a\nb"]"#,
        br#"["\u0061"]"#,
        b"[\"\xc3\xa9\"]",
        b"[10000000000]",
        b"[[[[[[[[[0]]]]]]]]]",
        b"[1,\"eval\",0]",
        b"[1,\"unknown\",0]",
    ] {
        status(&mut t, protocol::decode_request(invalid));
    }
    for decimal in [
        "",
        "00",
        "01",
        "+1",
        "-1",
        "1.0",
        "1e2",
        "123456789012345678901",
        "１２",
    ] {
        status(&mut t, protocol::Natural::parse(decimal));
    }
    for decimal in ["0", "18446744073709551616", "99999999999999999999"] {
        t.bytes(
            protocol::Natural::parse(decimal)
                .unwrap()
                .as_str()
                .as_bytes(),
        );
    }
    let mut invalid_tree = request("unit");
    invalid_tree.source = vec![SourceRow::Let { site: 0 }];
    status(&mut t, protocol::encode_request(0, &invalid_tree));
    invalid_tree.source = vec![SourceRow::Unit { site: 0 }, SourceRow::Unit { site: 1 }];
    status(&mut t, protocol::encode_request(0, &invalid_tree));
    invalid_tree.source = vec![
        SourceRow::Mint { site: 0 },
        SourceRow::Unit { site: 1 },
        SourceRow::Pair {
            site: 2,
            floor: protocol::Floor::Copy,
            left_mode: protocol::Mode::Linear,
            right_mode: protocol::Mode::Copy,
        },
    ];
    status(&mut t, protocol::encode_request(0, &invalid_tree));
    invalid_tree.source = vec![SourceRow::Unit { site: 0 }; 2049];
    status(&mut t, protocol::encode_request(0, &invalid_tree));
    let mut too_many = request("unit");
    too_many.input_values = vec![vec![ValueRow::Unit]; 66];
    status(&mut t, protocol::encode_request(0, &too_many));
    let unit_payload = String::from_utf8(payload).unwrap();
    for source in ["[[9,0]]", "[[2,0,-1]]", "[[1,0,\"01\"]]", "[[0,0,1]]"] {
        let hostile = unit_payload.replace("[[0,0]]", source);
        t.bytes(hostile.as_bytes());
        status(&mut t, protocol::decode_request(hostile.as_bytes()));
    }
    let mut too_deep = request("unit");
    too_deep.input_values = vec![vec![ValueRow::Unit]];
    for _ in 0..256 {
        too_deep.input_values[0].push(ValueRow::Unit);
        too_deep.input_values[0].push(ValueRow::Pair);
    }
    status(&mut t, protocol::encode_request(0, &too_deep));
    for payload in [
        br#"[1,"result",0,"validation_error",[["invalidLimits"],[]]]"#.as_slice(),
        br#"[1,"result",0,"validation_error",[["unknown"]]]"#,
        br#"[1,"result",0,"check_semantic",[["unknown",0,[]],[1,1,0,0,0]]]"#,
        br#"[1,"result",0,"evaluation",[]]"#,
        br#"[1,"bye",0,[0,0,0,0,0,0,0],[]]"#,
    ] {
        status(&mut t, protocol::decode_message(payload));
    }
    t.verdict("production_codec_fixed_requests_short_io_and_hostile_lexical_envelope");
}

struct Directory(PathBuf);
impl Directory {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = std::env::temp_dir().join(format!(
            "vesper-resource-endpoint-acceptance-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).unwrap();
        Self(root)
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
const SOURCES: &[&str] = &[
    "lean/MetatheoryFull.lean",
    "lean/ResourceModel42/Syntax.lean",
    "lean/ResourceModel42/Checker.lean",
    "lean/ResourceModel42/Evaluator.lean",
    "lean/ResourceOracle42.lean",
];
fn fixed_source_copy(t: &mut Trace, destination: &Path) {
    for relative in SOURCES {
        let source = repo_root().join(relative);
        t.words(&[u64::from(
            fs::symlink_metadata(&source).unwrap().file_type().is_file(),
        )]);
        let target = destination.join(relative);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::copy(source, target).unwrap();
    }
}

#[test]
fn changed_missing_nonregular_and_oversize_fixed_sources_never_start_a_model_session() {
    let mut t = Trace::default();
    for mutation in ["changed", "missing", "directory", "oversize"] {
        let root = Directory::new();
        fixed_source_copy(&mut t, &root.0);
        let source = root.0.join("lean/ResourceOracle42.lean");
        match mutation {
            "changed" => {
                let mut bytes = fs::read(&source).unwrap();
                bytes.push(b'\n');
                fs::write(&source, bytes).unwrap();
            }
            "missing" => fs::remove_file(&source).unwrap(),
            "directory" => {
                fs::remove_file(&source).unwrap();
                fs::create_dir(&source).unwrap();
            }
            "oversize" => fs::write(&source, vec![b' '; SOURCE_CAP + 1]).unwrap(),
            _ => unreachable!(),
        }
        observe_start(&mut t, root.0.clone());
    }
    t.verdict("changed_missing_nonregular_and_oversize_fixed_sources_never_start_a_model_session");
}

fn observe_start(t: &mut Trace, root: PathBuf) {
    match process::start(&config(root)) {
        Ok(_) => t.bytes(b"Started"),
        Err(error) => t.bytes(format!("{:?}", error.kind).as_bytes()),
    }
}

#[cfg(unix)]
#[test]
fn symlinked_fixed_source_is_refused_even_with_identical_target_bytes() {
    let mut t = Trace::default();
    let root = Directory::new();
    fixed_source_copy(&mut t, &root.0);
    let source = root.0.join("lean/ResourceOracle42.lean");
    let target = root.0.join("same-worker.lean");
    fs::rename(&source, &target).unwrap();
    std::os::unix::fs::symlink(target, source).unwrap();
    observe_start(&mut t, root.0.clone());
    t.verdict("symlinked_fixed_source_is_refused_even_with_identical_target_bytes");
}

fn evaluation_error(t: &mut Trace, mut session: Session, r: &Request) {
    match session.evaluate(r) {
        Ok(_) => t.bytes(b"Evaluated"),
        Err(error) => t.bytes(format!("{:?}", error.kind).as_bytes()),
    }
    status(t, session.finish());
}

#[test]
fn changed_executable_object_is_refused_before_any_model_response_or_evidence() {
    let _lease = GENUINE_SESSION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let session = process::start(&config(repo_root())).unwrap();
    let object = session.artifact_root().join("ResourceOracle42.olean");
    let mut bytes = fs::read(&object).unwrap();
    bytes.push(0);
    // Production seals compiled objects read-only. Deliberately make only
    // this owned fixture writable before corrupting its actual bytes.
    let mut permissions = fs::metadata(&object).unwrap().permissions();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        const OWNER_WRITE: u32 = 0o200;
        permissions.set_mode(permissions.mode() | OWNER_WRITE);
    }
    #[cfg(windows)]
    #[expect(
        clippy::permissions_set_readonly_false,
        reason = "On Windows this clears only the read-only attribute; ACL permissions are unchanged."
    )]
    permissions.set_readonly(false);
    fs::set_permissions(&object, permissions).unwrap();
    fs::write(object, bytes).unwrap();
    let mut t = Trace::default();
    evaluation_error(&mut t, session, &request("unit"));
    t.verdict("changed_executable_object_is_refused_before_any_model_response_or_evidence");
}

fn negative_peer(kind: &str) -> std::process::Command {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_resource_oracle42"));
    command.args(["--fault-peer", kind]);
    command
}

#[cfg(unix)]
#[test]
fn negative_peer_closes_stdout_while_the_direct_child_is_alive() {
    use std::{io::Read, process::Stdio, sync::mpsc, time::Duration};

    let mut child = negative_peer("bye_eof_stall")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let (sender, receiver) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let result = stdout.read_to_end(&mut bytes).map(|_| bytes);
        sender.send(result).unwrap();
    });
    let output = receiver.recv_timeout(Duration::from_secs(EOF_TIMEOUT_SECS));
    let alive = child.try_wait().unwrap().is_none();
    if alive {
        child.kill().unwrap();
    }
    child.wait().unwrap();
    reader.join().unwrap();

    let mut t = Trace::default();
    t.words(&[u64::from(alive)]);
    t.bytes(&output.expect("stdout EOF before timeout").unwrap());
    t.verdict("negative_peer_closes_stdout_while_the_direct_child_is_alive");
}

#[test]
fn hostile_peers_use_production_process_and_cannot_return_mathematical_evidence() {
    use process::HarnessLimits;
    use std::time::Instant;
    let mut t = Trace::default();
    for (kind, send) in [
        ("wrong_ready", false),
        ("stdout_noise", false),
        ("malformed", true),
        ("unknown_constructor", true),
        ("reordered", true),
        ("oversize", true),
        ("zero_length", true),
        ("truncated_header", true),
        ("truncated_payload", true),
        ("stall", true),
        ("flood", true),
        ("crash", true),
        ("bad_bye", false),
        ("trailing", false),
        ("exit_failure", false),
        ("no_bye", false),
    ] {
        let command = negative_peer(kind);
        let requests = if send { vec![request("unit")] } else { vec![] };
        let limits = HarnessLimits {
            request_timeout_ms: if kind == "stall" {
                STALL_MS
            } else {
                HarnessLimits::default().request_timeout_ms
            },
            shutdown_timeout_ms: STALL_MS,
            stderr_bytes: STDERR_BYTES,
            ..HarnessLimits::default()
        };
        t.bytes(kind.as_bytes());
        t.words(&[
            requests.len() as u64,
            limits.request_timeout_ms,
            limits.shutdown_timeout_ms,
        ]);
        let started = Instant::now();
        let error = process::test_transport_failure(command, &requests, limits);
        t.words(&[started.elapsed().as_millis() as u64]);
        t.bytes(format!("{:?}", error.kind).as_bytes());
    }
    #[cfg(unix)]
    {
        let command = negative_peer("bye_eof_stall");
        let started = Instant::now();
        let cleanup_failures = process::cleanup_failures();
        let error = process::test_transport_failure(
            command,
            &[],
            HarnessLimits {
                request_timeout_ms: STALL_MS,
                shutdown_timeout_ms: STALL_MS,
                ..HarnessLimits::default()
            },
        );
        t.words(&[
            started.elapsed().as_millis() as u64,
            cleanup_failures,
            process::cleanup_failures(),
        ]);
        t.bytes(format!("{:?}", error.kind).as_bytes());
    }
    let mut blocked = request("unit");
    // Sixty-four independent balanced trees use 131,008 rows, below the
    // 131,072-row aggregate cap, and exceed ordinary OS pipe capacity.
    fn value_tree(depth: usize, rows: &mut Vec<ValueRow>) {
        if depth == 0 {
            rows.push(ValueRow::Unit);
        } else {
            value_tree(depth - 1, rows);
            value_tree(depth - 1, rows);
            rows.push(ValueRow::Pair);
        }
    }
    let mut tree = Vec::new();
    value_tree(VALUE_DEPTH, &mut tree);
    t.words(&[tree.len() as u64]);
    blocked.input_values = vec![tree; TREE_INPUTS];
    t.words(&[protocol::encode_request(0, &blocked).unwrap().len() as u64]);
    let command = negative_peer("blocked_stdin");
    let error = process::test_transport_failure(
        command,
        &[blocked],
        HarnessLimits {
            request_timeout_ms: STALL_MS,
            shutdown_timeout_ms: STALL_MS,
            ..HarnessLimits::default()
        },
    );
    t.bytes(format!("{:?}", error.kind).as_bytes());
    t.verdict("hostile_peers_use_production_process_and_cannot_return_mathematical_evidence");
}

#[test]
fn retirement_reserve_is_prepaid_and_unconfirmed_retirement_has_no_evidence() {
    let _lease = GENUINE_SESSION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let request = request("unit");
    let ready = serde_json::to_vec(&serde_json::json!([
        1,
        "ready",
        protocol::PROTOCOL_ID,
        protocol::LEAN_VERSION,
        protocol::LEAN_COMMIT,
        protocol::BOUNDS
    ]))
    .unwrap();
    let request_bytes = protocol::encode_request(0, &request).unwrap();
    let threshold = HEADER
        + ready.len()
        + HEADER
        + request_bytes.len()
        + HEADER
        + protocol::RESPONSE_CAP
        + FOOTER_RESERVE;
    let mut configuration = config(repo_root());
    configuration.limits.session_wire_bytes = u64::try_from(threshold - 1).unwrap();
    let session = process::start(&configuration).expect("genuine READY below bounded wire quota");
    let mut t = Trace::default();
    evaluation_error(&mut t, session, &request);
    t.verdict("retirement_reserve_is_prepaid_and_unconfirmed_retirement_has_no_evidence");
}

#[test]
fn dropping_genuine_session_records_abandonment_and_never_completed_evidence() {
    let _lease = GENUINE_SESSION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let before = process::abandoned_sessions();
    let session = process::start(&config(repo_root())).unwrap();
    let private_root = session.artifact_root().to_path_buf();
    let mut t = Trace::default();
    t.words(&[before, u64::from(private_root.is_dir())]);
    drop(session);
    t.words(&[
        process::abandoned_sessions(),
        u64::from(private_root.exists()),
    ]);
    t.verdict("dropping_genuine_session_records_abandonment_and_never_completed_evidence");
}
