//! Observe real Lean responses and all evaluator/JIT modes. The independent
//! encoder and transport are kept separate from the production driver.
#[path = "../common/mod.rs"]
mod common;
#[path = "../../src/bin/arithmetic_oracle42/mod.rs"]
pub mod oracle;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use oracle::{
    Callee, Case, HarnessLimits, Input, Intent, Kind, Node, Op, OracleAnswer, Program, RunConfig,
    RunReport, RustAnswer, Scope, Suite,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    fs::{self, File},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc::{self, Receiver, SyncSender},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};
use trace::Trace;

/// What the compiler under test says about `source`.
fn front(source: &str) -> oracle::compiler::Front {
    let scratch = oracle::compiler::Scratch::new("acceptance-test").unwrap();
    oracle::compiler::front(
        &oracle::compiler::Compiler::new(common::vesper()),
        &scratch.0,
        "case.ves",
        source,
    )
    .unwrap()
}

const CAPTURE: usize = 65536;

const BINARY: &str = "VESPER_ORACLES_TEST";
const SUITE: &str = "oracles";
const RESPONSE_BYTES: usize = 512;
const STDERR_BYTES: usize = 1024;
const REQUEST_BYTES: usize = 65536;
const FRAME_HEADER: usize = size_of::<u32>();
const PROGRAM_BYTES: usize = 16384;
const CI: u64 = 128;
const FULL: u64 = 100000;
const NEGATIVES: u64 = 15;
const PROGRAM_FUEL: u16 = 128;
const TEST_LABEL: u64 = 700;
const RESET_ID: u64 = 1_000_000;
const LEAN_SECONDS: u64 = 300;
const PROTOCOL_SECONDS: u64 = 5;
const STARTUP_SECONDS: u64 = 30;
const SHORT_SECONDS: u64 = 10;
const CI_SECONDS: u64 = 840;
const STALL_MS: u64 = 100;
const PROBE_MS: u64 = 5000;
const SHUTDOWN_MS: u64 = 1000;
const POLL_MS: u64 = 10;
const UNRELATED: &str = "unrelated.txt";
const KEEP: &[u8] = b"keep original bytes";

fn debug(t: &mut Trace, v: impl std::fmt::Debug) {
    t.bytes(format!("{v:?}").as_bytes());
}
fn json(t: &mut Trace, v: &impl serde::Serialize) {
    t.bytes(&serde_json::to_vec(v).unwrap());
}
fn accepted<T, E>(t: &mut Trace, r: Result<T, E>) {
    t.words(&[u64::from(r.is_ok())]);
}

const SEED: u64 = 0;
static SERIAL: Mutex<()> = Mutex::new(());

struct Directory(PathBuf);
impl Directory {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "vesper-oracle42-acceptance-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).expect("fresh regular-file acceptance directory");
        Self(path)
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn actual_binary() -> PathBuf {
    let given = PathBuf::from(env!("CARGO_BIN_EXE_arithmetic_oracle42"));
    let path = if given.components().count() > 1 || given.is_absolute() {
        given
    } else {
        std::env::split_paths(&std::env::var_os("PATH").expect("binary discovery PATH"))
            .flat_map(|directory| {
                let direct = directory.join(&given);
                let mut candidates = vec![direct];
                if cfg!(windows) && given.extension().is_none() {
                    candidates.push(directory.join(&given).with_extension("exe"));
                }
                candidates
            })
            .find(|path| path.is_file())
            .expect("the genuine Cargo binary on PATH")
    };
    path.canonicalize()
        .expect("canonical actual Cargo oracle binary")
}

fn hash_file(path: &Path) -> [u8; 32] {
    let mut file = File::open(path).unwrap();
    let mut buffer = [0; 65536];
    let mut hash = blake3::Hasher::new();
    loop {
        let count = file.read(&mut buffer).unwrap();
        if count == 0 {
            break;
        }
        hash.update(&buffer[..count]);
    }
    *hash.finalize().as_bytes()
}

struct Captured {
    status: ExitStatus,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
impl Captured {
    fn diagnostic(&self) -> String {
        format!(
            "{}\n{}",
            String::from_utf8_lossy(&self.stdout),
            String::from_utf8_lossy(&self.stderr)
        )
    }
    fn success(&self) {
        if !self.status.success() {
            eprintln!("process returned {}\n{}", self.status, self.diagnostic());
        }
        let mut t = Trace::default();
        t.words(&[u64::from(self.status.success())]);
        t.bytes(&self.stderr);
        t.verdict("arithmetic_success");
    }
    fn json(&self) -> Value {
        serde_json::from_slice(&self.stdout).unwrap_or_else(|error| {
            panic!("invalid bounded CLI JSON: {error}\n{}", self.diagnostic())
        })
    }
}
fn drain(mut pipe: impl Read, overflow: &AtomicBool) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut buffer = [0; 4096];
    loop {
        let count = pipe
            .read(&mut buffer)
            .expect("read captured subprocess pipe");
        if count == 0 {
            return bytes;
        }
        let room = CAPTURE.saturating_sub(bytes.len());
        bytes.extend_from_slice(&buffer[..count.min(room)]);
        if count > room {
            overflow.store(true, Ordering::Relaxed);
        }
    }
}
fn execute(command: &mut Command, seconds: u64) -> Captured {
    let started = Instant::now();
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("required real subprocess {command:?}: {error}"));
    let stdout = child.stdout.take().unwrap();
    let stderr = child.stderr.take().unwrap();
    let overflow = AtomicBool::new(false);
    let (status, stdout, stderr, refused) = thread::scope(|scope| {
        let out = scope.spawn(|| drain(stdout, &overflow));
        let err = scope.spawn(|| drain(stderr, &overflow));
        let mut refused = false;
        let status = loop {
            if overflow.load(Ordering::Relaxed) || started.elapsed() > Duration::from_secs(seconds)
            {
                refused = true;
                let _ = child.kill();
                break child.wait().unwrap();
            }
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            thread::sleep(Duration::from_millis(POLL_MS));
        };
        (status, out.join().unwrap(), err.join().unwrap(), refused)
    });
    let captured = Captured {
        status,
        stdout,
        stderr,
    };
    let mut t = Trace::default();
    t.words(&[
        u64::from(refused),
        u64::from(overflow.load(Ordering::Relaxed)),
    ]);
    t.bytes(&captured.stdout);
    t.bytes(&captured.stderr);
    t.verdict("arithmetic_transport");
    eprintln!(
        "oracle42 acceptance subprocess {:.2}s: {command:?}",
        started.elapsed().as_secs_f64()
    );
    captured
}

struct Toolchain {
    lean: PathBuf,
    prefix: PathBuf,
}
impl Toolchain {
    fn resolve() -> Self {
        let selected = std::env::var_os("VESPER_LEAN").unwrap_or_else(|| "lean".into());
        let output = execute(
            Command::new(selected)
                // The repository root, where `lean-toolchain` selects the pinned Lean.
                .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
                .arg("--print-prefix"),
            STARTUP_SECONDS,
        );
        output.success();
        let prefix = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim())
            .canonicalize()
            .expect("actual pinned Lean prefix");
        let lean = prefix
            .join("bin")
            .join(format!("lean{}", std::env::consts::EXE_SUFFIX));
        let version = execute(Command::new(&lean).arg("--version"), SHORT_SECONDS);
        version.success();
        let mut t = Trace::default();
        t.bytes(&version.stdout);
        t.verdict("arithmetic_lean_version");
        Self { lean, prefix }
    }
    fn command(&self, root: &Path) -> Command {
        let mut command = Command::new(&self.lean);
        command
            .env_clear()
            .current_dir(root)
            .env(
                "LEAN_PATH",
                std::env::join_paths([root.to_path_buf(), self.prefix.join("lib/lean")]).unwrap(),
            )
            .env("LEAN_ABORT_ON_PANIC", "1");
        #[cfg(windows)]
        for key in ["SystemRoot", "WINDIR", "TEMP", "TMP"] {
            if let Some(value) = std::env::var_os(key) {
                command.env(key, value);
            }
        }
        command
    }
}

fn portable_faults(binary: &Path) {
    use oracle::process::testing::{ProbeKind as P, ProbeLimits, probe};
    let mut t = Trace::default();
    for (mode, kind) in [
        ("malformed", P::Malformed),
        ("oversize", P::Oversize),
        ("truncated_header", P::TruncatedHeader),
        ("truncated_payload", P::TruncatedPayload),
        ("stall", P::Stall),
        ("stderr_flood", P::StderrFlood),
        ("reordered", P::Reordered),
        ("bad_bye", P::BadBye),
        ("short_writes", P::ShortWrites),
        ("crash", P::Crash),
    ] {
        let mut command = Command::new(binary);
        command.args(["--fault-peer", mode]);
        let report = probe(
            command,
            kind,
            ProbeLimits {
                frame_bytes: RESPONSE_BYTES,
                stderr_bytes: STDERR_BYTES,
                timeout_ms: if mode == "stall" { STALL_MS } else { PROBE_MS },
                shutdown_timeout_ms: SHUTDOWN_MS,
            },
        )
        .expect("real production transport probe");
        t.bytes(mode.as_bytes());
        debug(&mut t, report.kind);
        debug(&mut t, report.observed);
        t.words(&[
            u64::from(report.child_reaped),
            u64::from(report.reader_joined),
            u64::from(report.writer_joined),
            u64::from(report.stderr_joined),
            report.max_frame_bytes as u64,
            report.stderr_bytes as u64,
        ]);
    }
    let invalid = probe(
        Command::new(binary),
        P::Stall,
        ProbeLimits {
            frame_bytes: 0,
            stderr_bytes: 1,
            timeout_ms: 1,
            shutdown_timeout_ms: 1,
        },
    )
    .expect_err("invalid probe caps before spawn");
    debug(&mut t, invalid.kind);
    t.verdict("arithmetic_fault_peers");
}

fn config(binary: &Path, tool: &Toolchain, jobs: u8) -> RunConfig {
    RunConfig {
        suite: Suite::Ci128,
        seed: SEED,
        jobs,
        lean: tool.lean.clone(),
        worker_exe: binary.to_path_buf(),
        compiler: common::vesper(),
        artifacts: None,
        limits: HarnessLimits::default(),
    }
}

fn report_counts(t: &mut Trace, r: &RunReport, binary: &Path) {
    t.words(&[u64::from(r.schema), r.seed]);
    debug(t, r.status);
    debug(t, r.suite);
    t.words(&[
        r.requested_valid,
        r.generated_valid,
        r.unique_valid,
        r.committed_valid,
        r.generated_negative,
        r.matched_negative,
        r.parser_calls,
        r.checker_calls,
        r.ast_optimizer_calls,
    ]);
    t.words(&r.evaluator_calls);
    t.words(&r.jit_calls);
    t.words(&[
        r.lean_requests,
        r.lean_responses,
        r.lean_spawns,
        u64::from(r.jobs),
        u64::from(r.max_worker_cases),
        u64::from(r.max_in_flight),
        r.rust_worker_spawns,
        r.rust_worker_recycles,
    ]);
    t.words(&[
        r.timeouts,
        r.crashes,
        r.protocol_errors,
        r.outcome_mismatches,
        r.diagnostic_mismatches,
        r.cancelled_cases,
        r.shrink_attempts,
        r.interrupted_worker_cases,
    ]);
    t.words(&r.per_kind_valid);
    t.words(&r.per_op_nodes);
    t.words(&[r.lean_values, r.lean_overflows]);
    t.words(&r.diagnostic_counts);
    debug(t, r.first_failed_case);
    t.words(&[r.elapsed_ms]);
    t.bytes(r.tools.lean_version.as_bytes());
    t.bytes(r.tools.os.as_bytes());
    t.bytes(std::env::consts::OS.as_bytes());
    t.bytes(r.tools.arch.as_bytes());
    t.bytes(std::env::consts::ARCH.as_bytes());
    t.bytes(&r.worker_blake3);
    t.bytes(&hash_file(binary));
    t.bytes(&r.model_blake3);
    t.bytes(blake3::hash(include_bytes!("../../../../lean/RewriteWitness.lean")).as_bytes());
    t.bytes(&r.driver_blake3);
    t.bytes(blake3::hash(include_bytes!("../../../../lean/ArithmeticOracle.lean")).as_bytes());
    let shrink = &r.shrink_calls;
    t.words(&[
        shrink.lean_requests,
        shrink.lean_responses,
        shrink.parser_calls,
        shrink.checker_calls,
        shrink.ast_optimizer_calls,
    ]);
    t.words(&shrink.evaluator_calls);
    t.words(&shrink.jit_calls);
}
fn kind_tag(kind: Kind) -> u8 {
    match kind {
        Kind::U8 => 0,
        Kind::U32 => 1,
        Kind::U64 => 2,
        Kind::I64 => 3,
    }
}
fn op_tag(op: Op) -> u8 {
    match op {
        Op::Add => 0,
        Op::Sub => 1,
        Op::Mul => 2,
    }
}
fn independent_fingerprint(case: &Case) -> [u8; 32] {
    fn code(bytes: &mut Vec<u8>, code: &[Node]) {
        bytes.extend((code.len() as u16).to_le_bytes());
        for node in code {
            match node {
                Node::Int(value) => {
                    bytes.push(0);
                    bytes.extend(value.to_le_bytes());
                }
                Node::Variable(scope, slot) => {
                    bytes.push(if *scope == Scope::Input { 1 } else { 2 });
                    bytes.extend(slot.to_le_bytes());
                }
                Node::Checked(op) => {
                    bytes.push(3);
                    bytes.push(op_tag(*op));
                }
                Node::Call(callee, arity) => {
                    bytes.push(4);
                    let (target, selector) = match callee {
                        Callee::Intrinsic(op) => (0, u16::from(op_tag(*op))),
                        Callee::Variable(Scope::Input, slot) => (1, *slot),
                        Callee::Variable(Scope::Local, slot) => (2, *slot),
                    };
                    bytes.push(target);
                    bytes.extend(selector.to_le_bytes());
                    bytes.push(*arity);
                }
                Node::Bool(value) => {
                    bytes.push(5);
                    bytes.push(u8::from(*value));
                }
            }
        }
    }
    let program = &case.program;
    let mut bytes = b"vesper.oracle42.program\0".to_vec();
    bytes.extend(1u16.to_le_bytes());
    bytes.push(kind_tag(program.kind));
    bytes.push(program.inputs.len() as u8);
    for input in &program.inputs {
        bytes.push(kind_tag(input.kind));
        bytes.extend(input.value.to_le_bytes());
    }
    bytes.push(u8::from(program.allow_fail));
    bytes.push(program.locals.len() as u8);
    for local in &program.locals {
        code(&mut bytes, local);
    }
    code(&mut bytes, &program.result);
    *blake3::hash(&bytes).as_bytes()
}

fn corpus_hash(t: &mut Trace) {
    let negatives = oracle::corpus::negative_cases(CI).unwrap();
    t.words(&[negatives.len() as u64]);
    for id in 0..CI + NEGATIVES {
        let case = if id < CI {
            oracle::corpus::case_at(Suite::Ci128, SEED, id).unwrap()
        } else {
            negatives[(id - CI) as usize].clone()
        };
        t.words(&[case.id]);
        debug(t, case.intent);
        t.bytes(&independent_fingerprint(&case));
        t.bytes(&oracle::corpus::semantic_fingerprint(&case).unwrap());
        let mut renumbered = case.clone();
        renumbered.id += RESET_ID;
        t.bytes(&oracle::corpus::semantic_fingerprint(&renumbered).unwrap());
        let source = oracle::corpus::render_case(&case).unwrap();
        t.words(&[source.len() as u64]);
        match front(&source) {
            oracle::compiler::Front::Module(module) => {
                t.bytes(b"module");
                accepted(
                    t,
                    oracle::corpus::validate_rendered(&case, &source, &module),
                );
            }
            oracle::compiler::Front::Rejected { parse, .. } => {
                t.bytes(b"rejected");
                t.words(&[u64::from(parse)]);
            }
        }
    }
    let case = oracle::corpus::case_at(Suite::Ci128, SEED, 0).unwrap();
    let original = oracle::corpus::render_case(&case).unwrap();
    t.bytes(original.as_bytes());
    for changed in [
        original.replacen("42", "41", 1),
        format!("{original}\nfn unrelated()->u8{{0}}\n"),
    ] {
        t.bytes(changed.as_bytes());
        let oracle::compiler::Front::Module(module) = front(&changed) else {
            panic!("{changed} was rejected");
        };
        accepted(
            t,
            oracle::corpus::validate_rendered(&case, &changed, &module),
        );
    }
    accepted(t, oracle::corpus::case_at(Suite::Ci128, SEED, CI));
    accepted(t, oracle::corpus::case_at(Suite::Full100000, SEED, FULL));
}

fn inspect_artifacts(t: &mut Trace, parent: &Path, r: &RunReport) {
    t.bytes(&fs::read(parent.join(UNRELATED)).unwrap());
    let roots: Vec<_> = fs::read_dir(parent)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    t.words(&[roots.len() as u64]);
    let root = roots[0].canonicalize().unwrap();
    let mut pending = vec![root.clone()];
    let (mut total, mut files, mut links) = (0u64, 0u64, 0u64);
    while let Some(directory) = pending.pop() {
        for entry in fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_symlink() {
                links += 1;
            } else if entry.path().is_dir() {
                pending.push(entry.path());
            } else {
                total += entry.metadata().unwrap().len();
                files += 1;
            }
        }
    }
    let path = root.join("report.json");
    t.words(&[
        links,
        files,
        total,
        HarnessLimits::default().artifact_bytes as u64,
        u64::from(path.is_file()),
    ]);
    let saved: RunReport = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    debug(t, saved.status);
    t.words(&[saved.committed_valid, r.artifacts.len() as u64]);
    for a in &r.artifacts {
        t.bytes(a.relative_path.as_bytes());
        let relative = Path::new(&a.relative_path);
        let normal = relative
            .components()
            .all(|c| matches!(c, Component::Normal(_)));
        t.words(&[u64::from(normal)]);
        if !normal {
            continue;
        }
        t.bytes(relative.file_name().unwrap().as_encoded_bytes());
        let candidates = [root.join(relative), parent.join(relative)];
        let actual: Vec<_> = candidates.into_iter().filter(|p| p.is_file()).collect();
        t.words(&[actual.len() as u64]);
        if let [path] = actual.as_slice() {
            let path = path.canonicalize().unwrap();
            let contained = path.starts_with(&root);
            t.words(&[u64::from(contained)]);
            if contained {
                t.words(&[fs::metadata(&path).unwrap().len(), a.bytes]);
                t.bytes(&hash_file(&path));
                t.bytes(&a.blake3);
            }
        }
    }
}

fn real_ci(binary: &Path, tool: &Toolchain) {
    let artifacts = Directory::new();
    fs::write(artifacts.0.join(UNRELATED), KEEP).unwrap();
    let actual = execute(
        Command::new(binary)
            .arg("--lean")
            .arg(&tool.lean)
            .arg("--vesper")
            .arg(common::vesper())
            .arg("--artifacts")
            .arg(&artifacts.0),
        CI_SECONDS,
    );
    actual.success();
    let first: RunReport = serde_json::from_slice(&actual.stdout)
        .unwrap_or_else(|error| panic!("{error}\n{}", actual.diagnostic()));
    let mut t = Trace::default();
    report_counts(&mut t, &first, binary);
    corpus_hash(&mut t);
    t.bytes(&first.corpus_blake3);
    inspect_artifacts(&mut t, &artifacts.0, &first);
    let second =
        oracle::run(&config(binary, tool, 2)).expect("real CI128 with two bounded workers");
    report_counts(&mut t, &second, binary);
    t.bytes(&first.corpus_blake3);
    t.bytes(&second.corpus_blake3);
    t.bytes(&first.requests_blake3);
    t.bytes(&second.requests_blake3);
    t.bytes(&first.responses_blake3);
    t.bytes(&second.responses_blake3);
    t.verdict("arithmetic_ci_runs");
}

fn refusal(t: &mut Trace, r: &oracle::RunFailure) {
    debug(t, r.error.kind);
    debug(t, r.partial.status);
    t.words(&[r.partial.committed_valid]);
}

fn preflight_failures(binary: &Path, tool: &Toolchain) {
    let missing = Directory::new();
    let mut t = Trace::default();
    for setting in 0..8 {
        let mut invalid = config(binary, tool, 1);
        invalid.lean = missing.0.join("no-lean");
        invalid.worker_exe = missing.0.join("no-worker");
        match setting {
            0 => invalid.jobs = 0,
            1 => invalid.limits.request_bytes = 65537,
            2 => invalid.limits.source_bytes = 16385,
            3 => invalid.limits.worker_cases = 129,
            4 => invalid.limits.lean_fuel = 0,
            5 => invalid.limits.stderr_bytes = 0,
            6 => invalid.limits.shrink_attempts = 65,
            7 => invalid.limits.startup_timeout_ms = 300001,
            _ => unreachable!(),
        }
        let failure = oracle::run(&invalid).expect_err("invalid limits before any tool spawn");
        debug(&mut t, failure.error.kind);
        debug(&mut t, failure.case_id);
        t.words(&[
            failure.partial.committed_valid,
            failure.partial.lean_spawns,
            failure.partial.rust_worker_spawns,
        ]);
    }
    for arguments in [
        vec!["--unknown"],
        vec!["--suite", "129"],
        vec!["--suite", "128", "--suite", "128"],
        vec!["--jobs", "0"],
        vec!["--jobs", "5"],
        vec!["--seed", "invalid"],
        vec!["--shrink-attempts", "65"],
        vec!["--lean"],
    ] {
        let output = execute(Command::new(binary).args(arguments), SHORT_SECONDS);
        t.words(&[u64::from(output.status.success())]);
        let failure = output.json();
        let fields: BTreeSet<_> = failure
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        json(&mut t, &fields);
        json(&mut t, &failure["error"]["kind"]);
        json(&mut t, &failure["partial"]["status"]);
        for name in ["committed_valid", "lean_spawns", "rust_worker_spawns"] {
            t.words(&[failure["partial"][name].as_u64().unwrap()]);
        }
    }
    for lean in [missing.0.join("no-lean"), binary.to_path_buf()] {
        let mut invalid = config(binary, tool, 1);
        invalid.lean = lean;
        let failure =
            oracle::run(&invalid).expect_err("actual missing/wrong Lean is a hard failure");
        refusal(&mut t, &failure);
        t.bytes(failure.error.detail.as_bytes());
    }
    let mut wrong_worker = config(binary, tool, 1);
    wrong_worker.worker_exe = missing.0.join("no-worker");
    let failure =
        oracle::run(&wrong_worker).expect_err("missing actual worker never skips backend work");
    refusal(&mut t, &failure);
    // Run a real worker with an incompatible protocol and a full artifact quota.
    let artifacts = Directory::new();
    fs::write(artifacts.0.join(UNRELATED), KEEP).unwrap();
    let mut wrong_protocol = config(binary, tool, 1);
    wrong_protocol.worker_exe = PathBuf::from(env!("CARGO_BIN_EXE_logos42"));
    wrong_protocol.artifacts = Some(artifacts.0.clone());
    wrong_protocol.limits.artifact_bytes = 1;
    let failure =
        oracle::run(&wrong_protocol).expect_err("foreign worker and refused artifact cannot pass");
    refusal(&mut t, &failure);
    t.bytes(&fs::read(artifacts.0.join(UNRELATED)).unwrap());
    t.verdict("arithmetic_preflight");
}

fn independent_wire(program: &Program, id: u64, fuel: u16) -> Vec<u8> {
    fn code(nodes: &[Node]) -> Value {
        Value::Array(
            nodes
                .iter()
                .map(|node| match node {
                    Node::Int(value) => json!([0, value.to_string()]),
                    Node::Bool(value) => json!([5, u8::from(*value)]),
                    Node::Variable(scope, slot) => {
                        json!([if *scope == Scope::Input { 1 } else { 2 }, slot])
                    }
                    Node::Checked(op) => json!([3, op_tag(*op)]),
                    Node::Call(callee, arity) => {
                        let (target, selector) = match callee {
                            Callee::Intrinsic(op) => (0, u16::from(op_tag(*op))),
                            Callee::Variable(Scope::Input, slot) => (1, *slot),
                            Callee::Variable(Scope::Local, slot) => (2, *slot),
                        };
                        json!([4, target, selector, arity])
                    }
                })
                .collect(),
        )
    }
    serde_json::to_vec(&json!([
        1,
        id,
        kind_tag(program.kind),
        fuel,
        u8::from(program.allow_fail),
        program
            .inputs
            .iter()
            .map(|input| json!([kind_tag(input.kind), input.value.to_string()]))
            .collect::<Vec<_>>(),
        program
            .locals
            .iter()
            .map(|local| code(local))
            .collect::<Vec<_>>(),
        code(&program.result)
    ]))
    .unwrap()
}

enum FrameEvent {
    Frame(Vec<u8>),
    Eof,
    Error(String),
}
enum InputEvent {
    Bytes(Vec<u8>, bool),
}
fn read_frame(input: &mut impl Read) -> io::Result<Option<Vec<u8>>> {
    let mut header = [0; 4];
    loop {
        match input.read(&mut header[..1]) {
            Ok(0) => return Ok(None),
            Ok(_) => break,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
    input.read_exact(&mut header[1..])?;
    let length = u32::from_le_bytes(header) as usize;
    if length > RESPONSE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "actual Lean response exceeded512bytes",
        ));
    }
    let mut payload = vec![0; length];
    input.read_exact(&mut payload)?;
    Ok(Some(payload))
}

struct StaticDriver {
    directory: Directory,
}
impl StaticDriver {
    fn compile(tool: &Toolchain) -> Self {
        let directory = Directory::new();
        fs::write(
            directory.0.join("RewriteWitness.lean"),
            include_bytes!("../../../../lean/RewriteWitness.lean"),
        )
        .unwrap();
        fs::write(
            directory.0.join("ArithmeticOracle.lean"),
            include_bytes!("../../../../lean/ArithmeticOracle.lean"),
        )
        .unwrap();
        for module in ["RewriteWitness", "ArithmeticOracle"] {
            execute(
                tool.command(&directory.0)
                    .args(["-j1", "-M4096", "-o"])
                    .arg(format!("{module}.olean"))
                    .arg(format!("{module}.lean")),
                LEAN_SECONDS,
            )
            .success();
        }
        Self { directory }
    }
    fn session(&self, tool: &Toolchain) -> LeanSession {
        let mut command = tool.command(&self.directory.0);
        command.args(["-j1", "-M4096", "--run", "ArithmeticOracle.lean"]);
        let mut session = LeanSession::spawn(command);
        let mut t = Trace::default();
        json(&mut t, &session.recv_json(LEAN_SECONDS));
        t.verdict("arithmetic_ready");
        session
    }
}

/// Independent bounded client used only for direct real static-driver probes.
/// Production cleanup/failure handling is separately exercised by portable_faults.
struct LeanSession {
    child: Child,
    incoming: Receiver<FrameEvent>,
    outgoing: Option<SyncSender<InputEvent>>,
    reader: Option<JoinHandle<()>>,
    writer: Option<JoinHandle<()>>,
    stderr: Option<JoinHandle<()>>,
    fault: Arc<AtomicBool>,
    stderr_bytes: Arc<Mutex<Vec<u8>>>,
    next: u64,
}
impl LeanSession {
    fn spawn(mut command: Command) -> Self {
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|error| panic!("actual Lean driver {command:?}: {error}"));
        let mut output = child.stdout.take().unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut stderr = child.stderr.take().unwrap();
        let fault = Arc::new(AtomicBool::new(false));
        let (frames, incoming) = mpsc::sync_channel(2);
        let reader_fault = fault.clone();
        let reader = thread::spawn(move || {
            loop {
                let (event, stop) = match read_frame(&mut output) {
                    Ok(Some(bytes)) => (FrameEvent::Frame(bytes), false),
                    Ok(None) => (FrameEvent::Eof, true),
                    Err(error) => (FrameEvent::Error(error.to_string()), true),
                };
                if frames.try_send(event).is_err() {
                    reader_fault.store(true, Ordering::Relaxed);
                    break;
                }
                if stop {
                    break;
                }
            }
        });
        let (outgoing, writes) = mpsc::sync_channel(1);
        let writer_fault = fault.clone();
        let writer = thread::spawn(move || {
            while let Ok(InputEvent::Bytes(bytes, fragmented)) = writes.recv() {
                let result = if fragmented {
                    bytes
                        .iter()
                        .try_for_each(|byte| input.write_all(&[*byte]).and_then(|()| input.flush()))
                } else {
                    input.write_all(&bytes).and_then(|()| input.flush())
                };
                if result.is_err() {
                    writer_fault.store(true, Ordering::Relaxed);
                    break;
                }
            }
        });
        let stderr_bytes = Arc::new(Mutex::new(Vec::new()));
        let captured = stderr_bytes.clone();
        let stderr_fault = fault.clone();
        let stderr = thread::spawn(move || {
            let mut buffer = [0; 4096];
            loop {
                match stderr.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(count) => {
                        let mut bytes = captured.lock().unwrap();
                        let room = CAPTURE.saturating_sub(bytes.len());
                        bytes.extend_from_slice(&buffer[..count.min(room)]);
                        if count > room {
                            stderr_fault.store(true, Ordering::Relaxed);
                        }
                    }
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => {
                        stderr_fault.store(true, Ordering::Relaxed);
                        break;
                    }
                }
            }
        });
        Self {
            child,
            incoming,
            outgoing: Some(outgoing),
            reader: Some(reader),
            writer: Some(writer),
            stderr: Some(stderr),
            fault,
            stderr_bytes,
            next: 0,
        }
    }
    fn recv(&self, seconds: u64) -> FrameEvent {
        assert!(
            !self.fault.load(Ordering::Relaxed),
            "actual driver IO/queue cap fault"
        );
        self.incoming
            .recv_timeout(Duration::from_secs(seconds))
            .unwrap_or_else(|error| {
                panic!(
                    "actual driver response/EOF deadline: {error}; stderr={}",
                    String::from_utf8_lossy(&self.stderr_bytes.lock().unwrap())
                )
            })
    }
    fn recv_json(&mut self, seconds: u64) -> Value {
        match self.recv(seconds) {
            FrameEvent::Frame(bytes) => {
                assert!(bytes.is_ascii());
                serde_json::from_slice(&bytes).expect("bounded actual driver JSON")
            }
            FrameEvent::Eof => panic!("unexpected actual driver EOF"),
            FrameEvent::Error(error) => panic!("actual driver frame error: {error}"),
        }
    }
    fn raw(&mut self, bytes: Vec<u8>, fragmented: bool) {
        assert!(bytes.len() <= REQUEST_BYTES + FRAME_HEADER);
        self.outgoing
            .as_ref()
            .unwrap()
            .try_send(InputEvent::Bytes(bytes, fragmented))
            .unwrap_or_else(|_| panic!("bounded writer has unexpected queued request"));
    }
    fn payload(&mut self, payload: Vec<u8>, fragmented: bool) -> Value {
        assert!(payload.len() <= REQUEST_BYTES);
        let mut frame = (payload.len() as u32).to_le_bytes().to_vec();
        frame.extend(payload);
        self.raw(frame, fragmented);
        let response = self.recv_json(PROTOCOL_SECONDS);
        let mut t = Trace::default();
        t.words(&[
            self.next,
            response[0].as_u64().unwrap(),
            response[2].as_u64().unwrap(),
        ]);
        t.verdict("arithmetic_sequence");
        self.next += 1;
        response
    }
    fn program(&mut self, program: &Program, fuel: u16, fragmented: bool) -> Value {
        let independent = independent_wire(program, self.next, fuel);
        let encoded =
            oracle::protocol::encode_request(self.next, program, fuel, PROGRAM_BYTES).unwrap();
        let mut t = Trace::default();
        json(&mut t, &serde_json::from_slice::<Value>(&encoded).unwrap());
        json(
            &mut t,
            &serde_json::from_slice::<Value>(&independent).unwrap(),
        );
        t.verdict("arithmetic_request");
        self.payload(independent, fragmented)
    }
    fn close_input(&mut self) {
        // Disconnection drains the one queued frame before the writer closes
        // stdin, including intentionally fragmented/truncated fatal probes.
        self.outgoing.take();
    }
    fn wait(&mut self) -> ExitStatus {
        let deadline = Instant::now() + Duration::from_secs(PROTOCOL_SECONDS);
        loop {
            if let Some(status) = self.child.try_wait().unwrap() {
                return status;
            }
            assert!(Instant::now() < deadline, "actual driver shutdown deadline");
            thread::sleep(Duration::from_millis(POLL_MS));
        }
    }
    fn join(&mut self) {
        for thread in [&mut self.reader, &mut self.writer, &mut self.stderr] {
            thread
                .take()
                .unwrap()
                .join()
                .expect("actual driver pipe thread joined");
        }
        assert!(
            !self.fault.load(Ordering::Relaxed),
            "actual driver pipe/queue/capture fault"
        );
    }
    fn terminal(mut self, t: &mut Trace) {
        self.close_input();
        json(t, &self.recv_json(PROTOCOL_SECONDS));
        let eof = matches!(self.recv(PROTOCOL_SECONDS), FrameEvent::Eof);
        let success = self.wait().success();
        t.words(&[u64::from(eof), u64::from(success)]);
        self.join();
    }
}
impl Drop for LeanSession {
    fn drop(&mut self) {
        self.outgoing.take();
        let _ = self.child.kill();
        let _ = self.child.wait(); // Always kill/reap before joining blocked pipe threads.
        for thread in [&mut self.reader, &mut self.writer, &mut self.stderr] {
            if let Some(thread) = thread.take() {
                let _ = thread.join();
            }
        }
    }
}

fn tiny(kind: Kind, value: i128) -> Program {
    Program {
        kind,
        inputs: vec![],
        locals: vec![],
        result: vec![Node::Int(value)],
        allow_fail: true,
    }
}

fn compare_real_backends(t: &mut Trace, case: &Case, response: &Value) {
    t.words(&[case.id, response[2].as_u64().unwrap()]);
    t.bytes(response[1].as_str().unwrap().as_bytes());
    // The expected outcome is read from ACTUAL Lean, never Rust arithmetic.
    let bytes = serde_json::to_vec(response).unwrap();
    let answer = oracle::protocol::decode_answer(response[2].as_u64().unwrap(), &bytes).unwrap();
    let rust = oracle::worker::execute_case(
        &oracle::compiler::Compiler::new(common::vesper()),
        case,
        100000,
    )
    .expect("real compiler/evaluator/JIT execution");
    match answer {
        OracleAnswer::Diagnostic { class, blame } => {
            t.bytes(response[3].as_str().unwrap().as_bytes());
            debug(t, class);
            t.words(&[u64::from(blame.scope)]);
        }
        OracleAnswer::Outcome { outcome, .. } => debug(t, outcome),
    }
    match rust {
        RustAnswer::Diagnostic { phase, codes } => {
            debug(t, phase);
            json(t, &codes);
        }
        RustAnswer::Outcomes { evaluator, jit } => {
            for value in evaluator.iter().chain(jit.iter()) {
                debug(t, value);
            }
        }
    }
}

fn direct_semantics(driver: &StaticDriver, tool: &Toolchain) {
    let mut t = Trace::default();
    let mut session = driver.session(tool);
    json(
        &mut t,
        &session.program(&tiny(Kind::U8, 42), PROGRAM_FUEL, true),
    );
    for case in oracle::corpus::negative_cases(TEST_LABEL).unwrap() {
        let response = session.program(&case.program, PROGRAM_FUEL, false);
        compare_real_backends(&mut t, &case, &response);
    }
    // Strict unused local overflow survives all eight execution settings.
    let case = oracle::corpus::case_at(Suite::Ci128, SEED, 14 * 4).unwrap();
    let response = session.program(&case.program, PROGRAM_FUEL, false);
    compare_real_backends(&mut t, &case, &response);
    // Static checking sees the result error despite an earlier strict overflow.
    let mut late_error = case.clone();
    late_error.id = 900;
    late_error.intent = Intent::StaticNegative;
    late_error.program.result = vec![Node::Variable(Scope::Local, 9)];
    let response = session.program(&late_error.program, PROGRAM_FUEL, false);
    compare_real_backends(&mut t, &late_error, &response);
    // A differently typed unused input is admitted; it is never a constant fact.
    let mut unused = tiny(Kind::U8, 42);
    unused.inputs.push(Input {
        kind: Kind::U32,
        value: 4294967295,
    });
    let case = Case {
        id: 901,
        program: unused,
        intent: Intent::Valid,
    };
    let response = session.program(&case.program, PROGRAM_FUEL, false);
    compare_real_backends(&mut t, &case, &response);
    let mut unknown_value = tiny(Kind::U8, 0);
    unknown_value.inputs.push(Input {
        kind: Kind::U8,
        value: 0,
    });
    unknown_value.result = vec![
        Node::Variable(Scope::Input, 0),
        Node::Int(0),
        Node::Checked(Op::Add),
    ];
    unknown_value.allow_fail = false;
    let case = Case {
        id: 902,
        program: unknown_value,
        intent: Intent::StaticNegative,
    };
    let response = session.program(&case.program, PROGRAM_FUEL, false);
    compare_real_backends(&mut t, &case, &response);
    // Resolution order is a direct reference-profile probe; unknown callees
    // are intentionally outside the compiler's isolated single-code matrix.
    let mut unknown_callee = tiny(Kind::U8, 0);
    unknown_callee.result = vec![
        Node::Int(1),
        Node::Int(2),
        Node::Call(Callee::Variable(Scope::Input, 9), 2),
    ];
    let response = session.program(&unknown_callee, PROGRAM_FUEL, false);
    t.bytes(response[1].as_str().unwrap().as_bytes());
    t.bytes(response[3].as_str().unwrap().as_bytes());
    let copies = Program {
        kind: Kind::U8,
        inputs: vec![],
        locals: vec![vec![Node::Int(1)], vec![Node::Variable(Scope::Local, 0)]],
        result: vec![Node::Variable(Scope::Local, 1)],
        allow_fail: true,
    };
    for fuel in [0, 2, 3] {
        json(&mut t, &session.program(&copies, fuel, false));
    }
    session.terminal(&mut t);
    t.verdict("arithmetic_direct");
}

fn invalid_payloads(driver: &StaticDriver, tool: &Toolchain) {
    let mut t = Trace::default();
    let mut session = driver.session(tool);
    for which in 0..NEGATIVES {
        let mut request: Value = serde_json::from_slice(&independent_wire(
            &tiny(Kind::U8, 42),
            session.next,
            PROGRAM_FUEL,
        ))
        .unwrap();
        let bytes = match which {
            0 => {
                request[0] = json!(2);
                serde_json::to_vec(&request).unwrap()
            }
            1 => {
                request[2] = json!(4);
                serde_json::to_vec(&request).unwrap()
            }
            2 => {
                request[3] = json!(4097);
                serde_json::to_vec(&request).unwrap()
            }
            3 => {
                request[5] = json!([[0, "256"]]);
                serde_json::to_vec(&request).unwrap()
            }
            4 => {
                request[7] = json!([[0, "1"], [0, "2"], [3, 3]]);
                serde_json::to_vec(&request).unwrap()
            }
            5 => {
                request[7] = json!([]);
                serde_json::to_vec(&request).unwrap()
            }
            6 => {
                request[7] = json!([[0, "-0"]]);
                serde_json::to_vec(&request).unwrap()
            }
            7 => {
                request[7] = json!([[0, "170141183460469231731687303715884105728"]]);
                serde_json::to_vec(&request).unwrap()
            }
            8 => b"{}".to_vec(),
            9 => "[\"é\"]".as_bytes().to_vec(),
            10 => br#"["\u0030"]"#.to_vec(),
            11 => {
                request[3] = json!(1.5);
                serde_json::to_vec(&request).unwrap()
            }
            12 => b"[[[[[]]]]]".to_vec(),
            13 => format!("[{}]", vec!["0"; 1025].join(",")).into_bytes(),
            14 => b"[".to_vec(),
            _ => unreachable!(),
        };
        let response = session.payload(bytes, false);
        t.bytes(response[1].as_str().unwrap().as_bytes());
        t.bytes(response[3].as_str().unwrap().as_bytes());
    }
    json(
        &mut t,
        &session.program(&tiny(Kind::U8, 42), PROGRAM_FUEL, false),
    );
    session.terminal(&mut t);
    t.verdict("arithmetic_invalid");
}

fn fatal_frames(driver: &StaticDriver, tool: &Toolchain) {
    let mut t = Trace::default();
    driver.session(tool).terminal(&mut t);
    let mut truncated = 5u32.to_le_bytes().to_vec();
    truncated.push(b'[');
    for bytes in [65537u32.to_le_bytes().to_vec(), vec![5, 0], truncated] {
        let mut session = driver.session(tool);
        session.raw(bytes, true);
        session.terminal(&mut t);
    }
    let mut wrong_id = driver.session(tool);
    let payload = independent_wire(&tiny(Kind::U8, 42), 9, PROGRAM_FUEL);
    let mut bytes = (payload.len() as u32).to_le_bytes().to_vec();
    bytes.extend(payload);
    wrong_id.raw(bytes, false);
    wrong_id.terminal(&mut t);
    let mut duplicate = driver.session(tool);
    duplicate.program(&tiny(Kind::U8, 42), PROGRAM_FUEL, false);
    let payload = independent_wire(&tiny(Kind::U8, 42), 0, PROGRAM_FUEL);
    let mut bytes = (payload.len() as u32).to_le_bytes().to_vec();
    bytes.extend(payload);
    duplicate.raw(bytes, false);
    duplicate.terminal(&mut t);
    t.verdict("arithmetic_fatal");
}

fn codec_refusals() {
    let mut t = Trace::default();
    debug(
        &mut t,
        oracle::protocol::decode_answer(0, br#"[1,"value",0,"0",1]"#).unwrap(),
    );
    for bytes in [
        &br#"[1,"value",1,"0",1]"#[..],
        &br#"[2,"value",0,"0",1]"#[..],
        &br#"[1,"value",0,"00",1]"#[..],
        &br#"[1,"value",0,"-0",1]"#[..],
        &br#"[1,"value",0,"0",65536]"#[..],
        &br#"[1,"value",0,"0",1,0]"#[..],
        &br#"[1,"diagnostic",0,"E0209","unknown_variable",[2,0,0]]"#[..],
        &br#"[1,"bye",0,0,0,0,0,0,0]"#[..],
        &b"["[..],
    ] {
        accepted(&mut t, oracle::protocol::decode_answer(0, bytes));
    }
    accepted(
        &mut t,
        oracle::protocol::decode_answer(0, &[b' '; RESPONSE_BYTES + 1]),
    );
    accepted(
        &mut t,
        oracle::protocol::encode_request(0, &tiny(Kind::U8, 42), PROGRAM_FUEL, 1),
    );
    for value in [
        i128::MIN,
        -18446744073709551616,
        0,
        18446744073709551616,
        i128::MAX,
    ] {
        let literal = serde_json::to_value(Node::Int(value)).unwrap();
        json(&mut t, &literal);
        debug(&mut t, serde_json::from_value::<Node>(literal).unwrap());
        let input = serde_json::to_value(Input {
            kind: Kind::U64,
            value,
        })
        .unwrap();
        json(&mut t, &input);
        debug(&mut t, serde_json::from_value::<Input>(input).unwrap());
    }
    for bad in [
        json!(0),
        json!("00"),
        json!("-0"),
        json!("1e3"),
        json!("1.0"),
        json!("170141183460469231731687303715884105728"),
    ] {
        accepted(&mut t, serde_json::from_value::<Node>(json!({"int":bad})));
    }
    t.verdict("arithmetic_codec");
}
#[test]
fn real_lean_oracle_all_modes_and_bounded_hostile_processes() {
    let _serial = SERIAL.lock().unwrap_or_else(|poison| poison.into_inner());
    let started = Instant::now();
    let binary = actual_binary();
    let tool = Toolchain::resolve(); // Mandatory, including when VESPER_LEAN is unset.
    codec_refusals();
    portable_faults(&binary);
    preflight_failures(&binary, &tool);
    real_ci(&binary, &tool);
    let driver = StaticDriver::compile(&tool);
    direct_semantics(&driver, &tool);
    invalid_payloads(&driver, &tool);
    fatal_frames(&driver, &tool);
    eprintln!(
        "oracle42 complete serial acceptance wall time {:.2}s",
        started.elapsed().as_secs_f64()
    );
}
