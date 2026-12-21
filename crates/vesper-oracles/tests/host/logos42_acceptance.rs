//! Genuine three-model external replay plus independently authored refusal cases.
//! Synthetic protocol fixtures and transport markers are never replay evidence.
#[path = "../../src/bin/logos42/mod.rs"]
pub mod driver;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;

use driver::protocol::{ExpectedControl, Inventory, Machine};
use driver::{Config, Error, Limits};
use serde_json::{Value, json};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Component, Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

const TOKEN: &str = "00000000000000000000000000000000";
const CAPTURE: usize = 1024 * 1024;
static SERIAL: Mutex<()> = Mutex::new(());
const ROOTS: [&str; 33] = [
    "r01_add_zero",
    "r02_zero_add",
    "r03_sub_zero",
    "r04_mul_one",
    "r05_one_mul",
    "r06_mul_zero",
    "r07_zero_mul",
    "r08_self_sub",
    "r09_wadd_zero",
    "r10_wsub_zero",
    "r11_wmul_one",
    "r12_wadd_comm",
    "r13_wmul_comm",
    "r14_wadd_assoc",
    "r15_wmul_assoc",
    "r16_wadd_cancel",
    "r17_wmul_zero",
    "r18_wself_sub",
    "r19_checked_add_constants",
    "r20_checked_sub_constants",
    "r21_checked_mul_constants",
    "r22_wrapping_add_constants",
    "r23_wrapping_sub_constants",
    "r24_wrapping_mul_constants",
    "value_fits",
    "literal_exact",
    "value_toInt_injective",
    "literal_roundtrip",
    "total_const",
    "total_var",
    "total_of_eq",
    "congr_checked",
    "congr_wrapping",
];

struct Directory(PathBuf);
impl Directory {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "vesper-logos42-acceptance-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).expect("fresh private acceptance directory");
        Self(path)
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn binary() -> PathBuf {
    let given = PathBuf::from(env!("CARGO_BIN_EXE_logos42"));
    let path = if given.components().count() > 1 || given.is_absolute() {
        given
    } else {
        std::env::split_paths(&std::env::var_os("PATH").expect("Cargo binary PATH"))
            .flat_map(|directory| {
                let mut paths = vec![directory.join(&given)];
                if cfg!(windows) && given.extension().is_none() {
                    paths.push(directory.join(&given).with_extension("exe"));
                }
                paths
            })
            .find(|path| path.is_file())
            .expect("actual Cargo logos42 binary")
    };
    path.canonicalize().expect("canonical actual binary")
}
fn hash_file(path: &Path) -> [u8; 32] {
    let mut input = File::open(path).unwrap();
    let mut hash = blake3::Hasher::new();
    let mut buffer = [0; 65536];
    loop {
        let count = input.read(&mut buffer).unwrap();
        if count == 0 {
            break;
        }
        hash.update(&buffer[..count]);
    }
    *hash.finalize().as_bytes()
}
fn controls() -> Vec<ExpectedControl> {
    let manifest: Value = serde_json::from_slice(KNOWN_FIXES).unwrap();
    serde_json::from_value(manifest["controls"].clone()).unwrap()
}

struct Captured {
    status: ExitStatus,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
impl Captured {
    fn text(&self) -> String {
        format!(
            "{}\n{}",
            String::from_utf8_lossy(&self.stdout),
            String::from_utf8_lossy(&self.stderr)
        )
    }
    fn json(&self) -> Value {
        serde_json::from_slice(&self.stdout)
            .unwrap_or_else(|error| panic!("{error}\n{}", self.text()))
    }
}
fn execute(command: &mut Command, seconds: u64) -> Captured {
    let started = Instant::now();
    let capture = Directory::new();
    let stdout_path = capture.0.join("stdout");
    let stderr_path = capture.0.join("stderr");
    // Regular files avoid an unbounded pipe-reader join if a descendant keeps
    // inherited descriptors after the direct CLI child is killed. This is not
    // descendant-process cancellation evidence; production probes test cleanup.
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::from(File::create(&stdout_path).unwrap()))
        .stderr(Stdio::from(File::create(&stderr_path).unwrap()))
        .spawn()
        .unwrap_or_else(|error| panic!("required subprocess {command:?}: {error}"));
    let mut refused = false;
    let status = loop {
        let overflow = [&stdout_path, &stderr_path]
            .iter()
            .any(|path| fs::metadata(path).unwrap().len() > CAPTURE as u64);
        if overflow || started.elapsed() > Duration::from_secs(seconds) {
            refused = true;
            let _ = child.kill();
            break child.wait().unwrap();
        }
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        thread::sleep(Duration::from_millis(20));
    };
    let read = |path: &Path| {
        let mut bytes = Vec::new();
        File::open(path)
            .unwrap()
            .take((CAPTURE + 1) as u64)
            .read_to_end(&mut bytes)
            .unwrap();
        bytes
    };
    let output = Captured {
        status,
        stdout: read(&stdout_path),
        stderr: read(&stderr_path),
    };
    assert!(
        !refused && output.stdout.len() <= CAPTURE && output.stderr.len() <= CAPTURE,
        "subprocess deadline/output cap: {command:?}\n{}",
        output.text()
    );
    eprintln!(
        "logos42 acceptance subprocess {:.2}s: {command:?}",
        started.elapsed().as_secs_f64()
    );
    output
}

fn control_hash(records: &Value) -> [u8; 32] {
    fn text(hash: &mut blake3::Hasher, value: &str) {
        hash.update(&(value.len() as u32).to_le_bytes());
        hash.update(value.as_bytes());
    }
    let records = records.as_array().unwrap();
    let mut hash = blake3::Hasher::new();
    hash.update(b"vesper.logos42.controls\0");
    hash.update(&1u16.to_le_bytes());
    hash.update(&(records.len() as u32).to_le_bytes());
    for (index, record) in records.iter().enumerate() {
        hash.update(&(index as u32).to_le_bytes());
        text(&mut hash, record["id"].as_str().unwrap());
        hash.update(&[match record["kind"].as_str().unwrap() {
            "raw_export" => 3,
            "raw_declaration" => 0,
            "checker_expr" => 1,
            "condition" => 2,
            _ => panic!("control kind"),
        }]);
        hash.update(&[
            u8::from(record["expected_accept"].as_bool().unwrap()),
            u8::from(record["actual_accept"].as_bool().unwrap()),
        ]);
        text(&mut hash, record["expected_reason"].as_str().unwrap());
        text(&mut hash, record["actual_reason"].as_str().unwrap());
        hash.update(&[u8::from(record["matched"].as_bool().unwrap())]);
    }
    *hash.finalize().as_bytes()
}
const VESPER_ROOT: &str = "VESPER_LOGOS42_ROOT";
const BINARY: &str = "VESPER_LOGOS_TEST";
const SUITE: &str = "logos";
const RECEIPT: &str = "setup-receipt.json";
const RECEIPT_LIMIT: usize = 4 * 1024 * 1024;
const PRODUCER_LIMIT: usize = 16 * 1024 * 1024;
const REPLAY_SECONDS: u64 = 2400;
const CLI_SECONDS: u64 = 10;
const FRAME_BYTES: usize = 512;
const STDERR_BYTES: usize = 1024;
const STALL_MS: u64 = 100;
const CANCEL_MS: u64 = 1500;
const TIMEOUT_MS: u64 = 5000;
const KNOWN_FIXES: &[u8] = include_bytes!("../../../../tools/logos42/known-fixes.json");

fn flags(trace: &mut Trace, values: &[bool]) {
    for value in values {
        trace.words(&[u64::from(*value)]);
    }
}

fn debug(trace: &mut Trace, value: impl std::fmt::Debug) {
    trace.bytes(format!("{value:?}").as_bytes());
}

fn error(trace: &mut Trace, failure: Option<Error>) {
    if let Some(failure) = failure {
        debug(trace, failure.kind);
        trace.bytes(failure.detail.as_bytes());
    } else {
        trace.bytes(&[]);
        trace.bytes(&[]);
    }
}

fn genuine_positive(binary: &Path, root: &Path, receipt: &[u8]) -> Value {
    let artifacts = Directory::new();
    let sentinel = artifacts.0.join("unrelated.txt");
    fs::write(&sentinel, b"preserve").unwrap();
    let before = hash_file(&root.join(RECEIPT));
    let output = execute(
        Command::new(binary)
            .arg("--tool-root")
            .arg(root)
            .arg("--artifacts")
            .arg(&artifacts.0),
        REPLAY_SECONDS,
    );
    if !output.status.success() {
        eprintln!("Logos replay {}\n{}", output.status, output.text());
    }
    let report = output.json();
    let encoded = serde_json::to_string(&report).unwrap();
    let mut t = Trace::default();
    flags(&mut t, &[output.status.success()]);
    t.words(&[Limits::default().report_bytes as u64]);
    t.bytes(encoded.as_bytes());
    t.bytes(receipt);
    t.bytes(&before);
    t.bytes(&hash_file(&root.join(RECEIPT)));
    t.bytes(std::env::consts::OS.as_bytes());
    t.bytes(std::env::consts::ARCH.as_bytes());
    t.bytes(KNOWN_FIXES);
    t.bytes(&control_hash(&report["controls"]));
    for fixture in [
        include_bytes!("../../../../tools/logos42/pins.json").as_slice(),
        KNOWN_FIXES,
        include_bytes!("../../../../tools/logos42/resource-source-manifest.json").as_slice(),
        include_bytes!("../../../../lean/RewriteWitness.lean").as_slice(),
        include_bytes!("../../../../lean/ArithmeticOracle.lean").as_slice(),
        include_bytes!("../../../../tools/resource-model42/KernelSnapshot.lean").as_slice(),
        include_bytes!("../../../../docs/rfcs/resource-model42-source-manifest.json").as_slice(),
    ] {
        t.words(&[fixture.len() as u64]);
        t.bytes(blake3::hash(fixture).as_bytes());
    }
    t.bytes(&fs::read(&sentinel).unwrap());
    inspect_artifacts(&mut t, &artifacts.0, &report);
    t.verdict("logos_report");
    println!("LOGOS42_REPORT {encoded}");
    report
}

fn inspect_artifacts(t: &mut Trace, parent: &Path, report: &Value) {
    let roots: Vec<_> = fs::read_dir(parent)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    t.words(&[roots.len() as u64]);
    let root = roots[0].canonicalize().unwrap();
    let parent = parent.canonicalize().unwrap();
    let publication = root.strip_prefix(&parent).expect("confined artifacts");
    t.words(&[publication.components().count() as u64]);
    t.bytes(publication.to_str().unwrap().as_bytes());
    let files = report["artifacts"].as_array().unwrap();
    t.words(&[Limits::default().artifact_files as u64]);
    for file in files {
        let relative = Path::new(file["path"].as_str().unwrap());
        // Constrain reads in the host even before Vesper checks the report.
        assert!(
            relative
                .components()
                .all(|c| matches!(c, Component::Normal(_)))
        );
        t.bytes(relative.file_name().unwrap().to_str().unwrap().as_bytes());
        let actual: Vec<_> = [root.join(relative), parent.join(relative)]
            .into_iter()
            .filter(|path| path.is_file())
            .collect();
        t.words(&[actual.len() as u64]);
        let path = actual[0].canonicalize().unwrap();
        assert!(path.starts_with(&root), "refuse an escaped artifact path");
        t.words(&[fs::metadata(&path).unwrap().len()]);
        t.bytes(&hash_file(&path));
    }
    t.bytes(include_bytes!(
        "../../../../tools/logos42/resource-source-manifest.json"
    ));
}

fn transport_faults(binary: &Path) {
    use driver::process::testing::{ProbeKind as P, probe};
    let limits = Limits {
        frame_bytes: FRAME_BYTES,
        stderr_bytes: STDERR_BYTES,
        ..Limits::default()
    };
    let mut t = Trace::default();
    for (mode, kind) in [
        ("malformed", P::Malformed),
        ("oversize", P::Oversize),
        ("truncated_header", P::TruncatedHeader),
        ("truncated_payload", P::TruncatedPayload),
        ("wrong_token", P::WrongToken),
        ("stall", P::Stall),
        ("stderr_flood", P::StderrFlood),
        ("crash", P::Crash),
        ("short_writes", P::ShortWrites),
        ("queue_pressure", P::QueuePressure),
        ("queue_cancel", P::QueueCancel),
    ] {
        let mut command = Command::new(binary);
        command.args(["--fault-peer", mode]);
        let timeout = match kind {
            P::Stall => STALL_MS,
            P::QueueCancel => CANCEL_MS,
            _ => TIMEOUT_MS,
        };
        let result = probe(command, kind, timeout, &limits).expect("production session probe");
        t.bytes(mode.as_bytes());
        debug(&mut t, kind);
        debug(&mut t, result.kind);
        debug(&mut t, result.observed);
        flags(
            &mut t,
            &[
                result.child_reaped,
                result.stdout_joined,
                result.stderr_joined,
                result.watcher_joined,
            ],
        );
        t.words(&[
            result.max_retained_frame as u64,
            result.stderr_retained as u64,
            result.max_queued_frames as u64,
            result.frames,
        ]);
    }
    let invalid = Limits {
        frame_bytes: 0,
        ..limits
    };
    error(
        &mut t,
        probe(Command::new(binary), P::Stall, 1, &invalid).err(),
    );
    t.verdict("logos_transport");
}
fn name(parts: &[&str]) -> Value {
    json!(
        parts
            .iter()
            .map(|part| json!([0, part]))
            .collect::<Vec<_>>()
    )
}
fn name_bytes(value: &Value) -> u64 {
    2 + value
        .as_array()
        .unwrap()
        .iter()
        .map(|part| {
            if part[0] == 0 {
                5 + part[1].as_str().unwrap().len() as u64
            } else {
                9
            }
        })
        .sum::<u64>()
}
fn refresh_header(frames: &mut [Value]) {
    let mut forms = [0u64; 8];
    let mut eligibility = [0u64; 4];
    let mut owned = [0u64; 4];
    let mut bytes = 0u64;
    for constant in frames.iter().filter(|frame| frame[1] == 3) {
        let form = constant[5].as_u64().unwrap() as usize;
        let skip = constant[6].as_u64().unwrap() as usize;
        forms[form] += 1;
        eligibility[skip] += 1;
        if constant[4] == 0 {
            owned[skip] += 1;
        }
        bytes += name_bytes(&constant[3]);
    }
    frames[0][3] = json!(forms);
    frames[0][4] = json!(eligibility);
    frames[0][5] = json!(owned);
    frames[0][6] = json!(bytes);
}
fn hello(mode: u8, target: u8) -> Value {
    json!([1, 0, TOKEN, mode, target, "4.35.0", "vesper.logos42/2"])
}
fn terminal(mode: u8, target: u8, counters: [u64; 14]) -> Value {
    let mut values = vec![json!(1), json!(9), json!(TOKEN), json!(mode), json!(target)];
    values.extend(counters.into_iter().map(|value| json!(value)));
    Value::Array(values)
}
fn feed(machine: &mut Machine<'_>, value: &Value) -> Result<(), Error> {
    machine.feed(&serde_json::to_vec(value).unwrap())
}

/// Source-only parser data for rejection tests. No candidate checks these
/// declarations, and no successful replay or run report is produced from them.
struct NegativeInventory {
    target: u8,
    frames: Vec<Value>,
    inventory: Inventory,
    inductive: u32,
    constructor: u32,
    recursor: u32,
    eq: u32,
    quotients: [u32; 4],
    unsafe_id: u32,
}
impl NegativeInventory {
    fn build(t: &mut Trace, target: u8, limits: &Limits) -> Self {
        let mut constants = Vec::new();
        let witness_module = if target == 0 { 0 } else { 1 };
        for root in ROOTS {
            constants.push(json!([
                1,
                3,
                constants.len(),
                name(&["Vesper", "RewriteWitness", root]),
                witness_module,
                2,
                0,
                []
            ]));
        }
        if target == 1 {
            for root in ["checkExpr", "checkProgram", "evalSteps", "processRequest"] {
                constants.push(json!([
                    1,
                    3,
                    constants.len(),
                    name(&["Vesper", "ArithmeticOracle", root]),
                    0,
                    1,
                    0,
                    []
                ]));
            }
        }
        if target == 3 {
            for root in [
                "validate",
                "checkProgram",
                "validateInvocation",
                "evalSteps",
            ] {
                constants.push(json!([
                    1,
                    3,
                    constants.len(),
                    name(&["Vesper", "ResourceModel42", root]),
                    0,
                    1,
                    0,
                    []
                ]));
            }
            constants.push(json!([
                1,
                3,
                constants.len(),
                name(&["ResourceKernelProofAliases", "realization_0"]),
                0,
                2,
                0,
                []
            ]));
        }
        let namespace = match target {
            0 => "RewriteWitness",
            1 => "ArithmeticOracle",
            3 => "ResourceModel42",
            _ => unreachable!(),
        };
        let inductive = constants.len() as u32;
        constants.push(json!([
            1,
            3,
            inductive,
            name(&["Vesper", namespace, "NegativeFixture"]),
            0,
            4,
            0,
            [inductive]
        ]));
        let constructor = constants.len() as u32;
        constants.push(json!([
            1,
            3,
            constructor,
            name(&["Vesper", namespace, "NegativeFixture", "mk"]),
            0,
            5,
            0,
            [inductive]
        ]));
        let recursor = constants.len() as u32;
        constants.push(json!([
            1,
            3,
            recursor,
            name(&["Vesper", namespace, "NegativeFixture", "rec"]),
            0,
            6,
            0,
            [inductive]
        ]));
        let init_module = if target == 0 { 1 } else { 2 };
        // These source-only data still have to model quotient prerequisites:
        // eligible inductive Eq, its self-owned group, and an earlier group event.
        let eq = constants.len() as u32;
        constants.push(json!([1, 3, eq, name(&["Eq"]), init_module, 4, 0, [eq]]));
        let first = constants.len() as u32;
        let quotients = [first, first + 1, first + 2, first + 3];
        for parts in [
            vec!["Quot"],
            vec!["Quot", "ind"],
            vec!["Quot", "lift"],
            vec!["Quot", "mk"],
        ] {
            constants.push(json!([
                1,
                3,
                constants.len(),
                name(&parts),
                init_module,
                7,
                0,
                quotients
            ]));
        }
        let unsafe_id = constants.len() as u32;
        constants.push(json!([
            1,
            3,
            unsafe_id,
            name(&["Init", "negativeUnsafe"]),
            init_module,
            1,
            1,
            []
        ]));
        let modules = match target {
            0 => vec!["RewriteWitness", "Init"],
            1 => vec!["ArithmeticOracle", "RewriteWitness", "Init"],
            3 => vec!["ResourceModel42Kernel", "RewriteWitness", "Init"],
            _ => unreachable!(),
        };
        let mut forms = [0u64; 8];
        let mut eligibility = [0u64; 4];
        let mut owned = [0u64; 4];
        let mut bytes = 0u64;
        for constant in &constants {
            let form = constant[5].as_u64().unwrap() as usize;
            let skip = constant[6].as_u64().unwrap() as usize;
            forms[form] += 1;
            eligibility[skip] += 1;
            if constant[4] == 0 {
                owned[skip] += 1;
            }
            bytes += name_bytes(&constant[3]);
        }
        let mut frames = vec![json!([
            1,
            1,
            modules.len(),
            forms,
            eligibility,
            owned,
            bytes
        ])];
        for (id, module) in modules.iter().enumerate() {
            frames.push(json!([
                1,
                2,
                id,
                name(&[module]),
                format!("/negative-only/{module}.olean")
            ]));
        }
        frames.extend(constants);
        frames.push(json!([1, 4]));
        let mut machine = Machine::new(0, target, TOKEN, limits, &[], None).unwrap();
        feed(&mut machine, &hello(0, target)).unwrap();
        for frame in &frames {
            feed(&mut machine, frame).expect("well-shaped source-only native inventory data");
        }
        let mut counts = [0u64; 14];
        counts[4] = 1;
        feed(&mut machine, &terminal(0, target, counts)).unwrap();
        let parsed = machine.finish().unwrap();
        flags(t, &[parsed.coverage.is_some()]);
        Self {
            target,
            frames,
            inventory: parsed.inventory.unwrap(),
            inductive,
            constructor,
            recursor,
            eq,
            quotients,
            unsafe_id,
        }
    }
    fn replay<'a>(&'a self, limits: &'a Limits, with_skip: bool) -> Machine<'a> {
        let mut machine =
            Machine::new(1, self.target, TOKEN, limits, &[], Some(&self.inventory)).unwrap();
        feed(&mut machine, &hello(1, self.target)).unwrap();
        for frame in &self.frames {
            feed(&mut machine, frame).unwrap();
        }
        if with_skip {
            feed(&mut machine, &json!([1, 6, self.unsafe_id, 1])).unwrap();
        }
        machine
    }
    fn coverage_prefix(&self, machine: &mut Machine<'_>) -> u64 {
        let mut sequence = 0;
        for id in 0..self.inductive {
            feed(machine, &json!([1, 5, sequence, 0, [id]])).unwrap();
            sequence += 1;
        }
        for (action, ids) in [
            (1, vec![self.inductive]),
            (3, vec![self.constructor]),
            (4, vec![self.recursor]),
            (1, vec![self.eq]),
            (2, self.quotients.to_vec()),
        ] {
            feed(machine, &json!([1, 5, sequence, action, ids])).unwrap();
            sequence += 1;
        }
        sequence
    }
}
fn finish(t: &mut Trace, machine: Machine<'_>, failure: Option<Error>) {
    error(t, failure);
    flags(t, &[machine.finish().is_ok()]);
}

fn coverage_refusals(limits: &Limits) {
    let mut t = Trace::default();
    for target in [0, 1, 3] {
        let fixture = NegativeInventory::build(&mut t, target, limits);
        for which in 0..12 {
            let mut machine = fixture.replay(limits, which != 8);
            let error = match which {
                0 => feed(&mut machine, &terminal(1, target, [0; 14])).err(),
                1 => feed(&mut machine, &json!([1, 5, 0, 0, [999999]])).err(),
                2 => {
                    feed(&mut machine, &json!([1, 5, 0, 0, [0]])).unwrap();
                    feed(&mut machine, &json!([1, 5, 1, 0, [0]])).err()
                }
                3 => feed(&mut machine, &json!([1, 5, 0, 3, [fixture.constructor]])).err(),
                4 => feed(&mut machine, &json!([1, 5, 0, 3, [fixture.recursor]])).err(),
                5 => feed(&mut machine, &json!([1, 5, 0, 1, [fixture.inductive, 0]])).err(),
                6 => {
                    feed(&mut machine, &json!([1, 5, 0, 1, [fixture.eq]])).unwrap();
                    feed(&mut machine, &json!([1, 5, 1, 2, &fixture.quotients[..3]])).err()
                }
                7 => feed(&mut machine, &json!([1, 6, fixture.unsafe_id, 2])).err(),
                8 => feed(&mut machine, &json!([1, 5, 0, 0, [0]])).err(),
                9 => feed(&mut machine, &json!([1, 5, 1, 0, [0]])).err(),
                10 => feed(&mut machine, &json!([1, 5, 0, 0, [fixture.unsafe_id]])).err(),
                11 => {
                    fixture.coverage_prefix(&mut machine);
                    // All ID claims are source-only parser data. Deliberately
                    // unresolved work prevents any synthetic completion.
                    let mut counters = [0; 14];
                    counters[0] = u64::from(fixture.inductive) + 3;
                    counters[1] = fixture.inventory.totals.eligibility[0];
                    counters[2] = 1;
                    counters[3] = 1;
                    counters[4] = 1;
                    counters[7] = fixture.inventory.totals.target_eligibility[0];
                    counters[8] = 1;
                    feed(&mut machine, &terminal(1, target, counters)).err()
                }
                _ => unreachable!(),
            };
            finish(&mut t, machine, error);
        }
        // Native/replay identity includes Name components, origin and every
        // ordinal, not a generic historical count or dotted pretty string.
        for which in 0..5 {
            let mut frames = fixture.frames.clone();
            let position = frames
                .iter()
                .position(|frame| frame[1] == 3 && frame[2] == 0)
                .unwrap();
            match which {
                0 => {
                    frames[position][3] =
                        name(&["Vesper", "RewriteWitness", "missing_required_root"])
                }
                1 => frames[position][3] = name(&["Vesper.RewriteWitness.r01_add_zero"]),
                2 => frames[position][4] = json!(if target == 0 { 1 } else { 2 }),
                3 => frames[position][6] = json!(1),
                4 => frames[position][2] = json!(1),
                _ => unreachable!(),
            }
            // Keep generic totals coherent so root/origin/eligibility failures
            // cannot be satisfied merely by a changed aggregate name length.
            refresh_header(&mut frames);
            for (mode, expected) in [
                (0, None),
                (0, Some(&fixture.inventory)),
                (1, Some(&fixture.inventory)),
            ] {
                if target == 3 && mode == 0 && expected.is_none() && which <= 3 {
                    continue;
                }
                let mut machine = Machine::new(mode, target, TOKEN, limits, &[], expected).unwrap();
                feed(&mut machine, &hello(mode, target)).unwrap();
                let error = frames
                    .iter()
                    .find_map(|frame| feed(&mut machine, frame).err());
                finish(&mut t, machine, error);
            }
        }
    }
    t.verdict("logos_coverage");
}

fn resource_route_and_skip_refusals(limits: &Limits, controls: &[ExpectedControl]) {
    let mut t = Trace::default();
    for mode in 0..=4 {
        for target in 0..=4 {
            let permitted = matches!((mode, target), (0, 0..=3) | (1, 0 | 1 | 3) | (2 | 3, 2));
            if !permitted {
                t.words(&[u64::from(mode), u64::from(target)]);
                error(
                    &mut t,
                    Machine::new(mode, target, TOKEN, limits, controls, None).err(),
                );
            }
        }
    }
    for (mode, target) in [(0, 3), (1, 3), (3, 2)] {
        for profile in ["vesper.lean4lean42/3", "vesper.logos42/1"] {
            let fixture = NegativeInventory::build(&mut t, 3, limits);
            let expected = (mode == 1).then_some(&fixture.inventory);
            let mut machine =
                Machine::new(mode, target, TOKEN, limits, controls, expected).unwrap();
            let mut old = hello(mode, target);
            old[6] = json!(profile);
            let error = feed(&mut machine, &old).err();
            finish(&mut t, machine, error);
        }
    }
    let fixture = NegativeInventory::build(&mut t, 3, limits);
    for skip in [1, 2, 3] {
        let mut frames = fixture.frames.clone();
        let owned = frames
            .iter()
            .position(|frame| frame[1] == 3 && frame[4] == 0 && frame[5] == 1)
            .unwrap();
        frames[owned][6] = json!(skip);
        refresh_header(&mut frames);
        let mut machine = Machine::new(0, 3, TOKEN, limits, controls, None).unwrap();
        feed(&mut machine, &hello(0, 3)).unwrap();
        let error = frames
            .iter()
            .find_map(|frame| feed(&mut machine, frame).err());
        finish(&mut t, machine, error);
    }
    t.verdict("logos_routes");
}

fn control_and_shape_refusals(limits: &Limits, expected: &[ExpectedControl]) {
    let mut t = Trace::default();
    for which in 0..5 {
        let mut machine = Machine::new(2, 2, TOKEN, limits, expected, None).unwrap();
        feed(&mut machine, &hello(2, 2)).unwrap();
        let error = if which == 0 {
            feed(&mut machine, &json!([1, 7, expected.len() - 1])).err()
        } else {
            feed(&mut machine, &json!([1, 7, expected.len()])).unwrap();
            let first = &expected[0];
            let mut frame = json!([
                1,
                8,
                0,
                first.id,
                u8::from(first.expected_accept),
                u8::from(first.expected_accept),
                first.expected_reason,
                first.expected_reason,
                1
            ]);
            match which {
                1 => frame[5] = json!(u8::from(!first.expected_accept)),
                2 => frame[4] = json!(u8::from(!first.expected_accept)),
                3 => frame[7] = json!("unrelated_fixture_error"),
                4 => {
                    feed(&mut machine, &frame).unwrap();
                }
                _ => unreachable!(),
            }
            feed(&mut machine, &frame).err()
        };
        finish(&mut t, machine, error);
    }
    for payload in [
        br#"[2,0,"00000000000000000000000000000000",3,2,"4.35.0","vesper.logos42/2"]"#.as_slice(),
        br#"[1,0,"00000000000000000000000000000001",3,2,"4.35.0","vesper.logos42/2"]"#.as_slice(),
        br#"[1,0,"00000000000000000000000000000000",3.0,2,"4.35.0","vesper.logos42/2"]"#.as_slice(),
        br#"[1,0,"00000000000000000000000000000000",3e0,2,"4.35.0","vesper.logos42/2"]"#.as_slice(),
        br#"[1,0,"00000000000000000000000000000000",3,true,"4.35.0","vesper.logos42/2"]"#
            .as_slice(),
        br#"[1,0,"00000000000000000000000000000000",3,2,"4.35.0","vesper.logos42/2",0]"#.as_slice(),
        b"{}".as_slice(),
        b"[".as_slice(),
    ] {
        let mut machine = Machine::new(3, 2, TOKEN, limits, &[], None).unwrap();
        let error = machine.feed(payload).err();
        finish(&mut t, machine, error);
    }
    let fixture = NegativeInventory::build(&mut t, 0, limits);
    for which in 0..5 {
        let mut frames = fixture.frames.clone();
        let id = frames.iter().position(|frame| frame[1] == 3).unwrap();
        match which {
            0 => frames[id][3] = json!([[1, "00"]]),
            1 => frames[id][3] = json!([[1, "18446744073709551616"]]),
            2 => frames[id][5] = json!(8),
            3 => frames[id][6] = json!(4),
            4 => frames[id][7] = json!([fixture.inductive]),
            _ => unreachable!(),
        }
        let mut machine = Machine::new(0, 0, TOKEN, limits, &[], None).unwrap();
        feed(&mut machine, &hello(0, 0)).unwrap();
        let error = frames
            .iter()
            .find_map(|frame| feed(&mut machine, frame).err());
        finish(&mut t, machine, error);
    }
    t.verdict("logos_shapes");
}

fn configuration(root: &Path, receipt: &Value) -> Config {
    Config {
        tool_root: root.to_path_buf(),
        lean: PathBuf::from(receipt["compiler_path"].as_str().unwrap()),
        artifacts: None,
        limits: Limits::default(),
    }
}
fn outcome(t: &mut Trace, config: &Config) {
    match driver::run(config) {
        Ok(report) => {
            t.bytes(&[]);
            t.bytes(&serde_json::to_vec(&report).unwrap());
        }
        Err(failure) => {
            debug(t, failure.error.kind);
            t.bytes(&serde_json::to_vec(&failure.partial).unwrap());
        }
    }
}

fn preflight_refusals(binary: &Path, root: &Path, receipt: &Value) {
    let mut t = Trace::default();
    for which in 0..8 {
        let mut config = configuration(root, receipt);
        match which {
            0 => config.limits.frame_bytes = 0,
            1 => config.limits.frame_bytes = 65537,
            2 => config.limits.declarations = 524289,
            3 => config.limits.name_bytes = 32 * 1024 * 1024 + 1,
            4 => config.limits.report_bytes = 1024 * 1024 + 1,
            5 => config.limits.compiler_runtime_files = 257,
            6 => config.limits.build_output_files = 16385,
            7 => config.limits.replay_timeout_ms = 1800001,
            _ => unreachable!(),
        }
        outcome(&mut t, &config);
    }
    let missing = Directory::new();
    outcome(&mut t, &configuration(&missing.0, receipt));
    let mut wrong = configuration(root, receipt);
    wrong.lean = binary.to_path_buf();
    outcome(&mut t, &wrong);
    for arguments in [
        vec!["--unknown"],
        vec!["--tool-root"],
        vec!["--module", "RewriteWitness"],
        vec!["--skip-missing"],
    ] {
        let output = execute(Command::new(binary).args(arguments), CLI_SECONDS);
        flags(&mut t, &[output.status.success()]);
        t.bytes(&output.stdout);
    }
    t.verdict("logos_preflight");
}

/// All ordinary source/build files remain regular. Hard links are used only
/// for unchanged bytes; every mutation replaces its directory entry atomically.
fn clone_candidate(source: &Path) -> Directory {
    let destination = Directory::new();
    let mut pending = vec![(source.to_path_buf(), destination.0.clone())];
    let mut files = 0usize;
    let mut bytes = 0u64;
    while let Some((from, to)) = pending.pop() {
        for entry in fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            if entry.file_name() == ".git" {
                continue;
            }
            let target = to.join(entry.file_name());
            let ty = entry.file_type().unwrap();
            assert!(
                !ty.is_symlink(),
                "genuine prepared source/build envelope contains only regular entries"
            );
            if ty.is_dir() {
                fs::create_dir(&target).unwrap();
                pending.push((entry.path(), target));
            } else {
                assert!(ty.is_file());
                files += 1;
                bytes = bytes.checked_add(entry.metadata().unwrap().len()).unwrap();
                assert!(
                    files <= 32768 && bytes <= 3 * 1024 * 1024 * 1024,
                    "bounded candidate copy"
                );
                if fs::hard_link(entry.path(), &target).is_err() {
                    fs::copy(entry.path(), &target).unwrap();
                }
            }
        }
    }
    destination
}
fn replace_from(source: &Path, destination: &Path, suffix: &[u8]) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let temporary = destination.parent().unwrap().join(format!(
        ".acceptance-replace-{}",
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let permissions = fs::metadata(source).unwrap().permissions();
    let mut input = File::open(source).unwrap();
    let mut output = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .unwrap();
    let mut buffer = [0; 65536];
    loop {
        let count = input.read(&mut buffer).unwrap();
        if count == 0 {
            break;
        }
        output.write_all(&buffer[..count]).unwrap();
    }
    output.write_all(suffix).unwrap();
    output.flush().unwrap();
    drop(input);
    drop(output);
    fs::set_permissions(&temporary, permissions).unwrap();
    fs::rename(temporary, destination).unwrap();
}
fn replace_json(path: &Path, value: &Value) {
    let scratch = Directory::new();
    let input = scratch.0.join("receipt.json");
    fs::write(&input, serde_json::to_vec(value).unwrap()).unwrap();
    replace_from(&input, path, &[]);
}
fn binding_refusals(root: &Path, receipt: &Value) {
    let mut t = Trace::default();
    let before = hash_file(&root.join(RECEIPT));
    let copy = clone_candidate(root);
    let baseline = driver::artifact::verify_sources(&copy.0)
        .expect("copied genuine source set retains its exact pinned identity");
    t.bytes(&baseline);
    t.bytes(&serde_json::to_vec(&receipt["source_manifest_blake3"]).unwrap());
    let source = receipt["source_manifest"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["path"].as_str().unwrap().ends_with(".lean"))
        .unwrap()["path"]
        .as_str()
        .unwrap();
    let output = receipt["build_output_manifest"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| {
            entry["path"]
                .as_str()
                .unwrap()
                .ends_with("LogosControls.olean")
        })
        .unwrap()["path"]
        .as_str()
        .unwrap();
    for relative in [
        source,
        output,
        receipt["kernel_relative_path"].as_str().unwrap(),
    ] {
        replace_from(&root.join(relative), &copy.0.join(relative), b"\n");
        outcome(&mut t, &configuration(&copy.0, receipt));
        replace_from(&root.join(relative), &copy.0.join(relative), &[]);
    }
    for relative in [
        "AcceptanceUnexpected.lean",
        ".lake/build/acceptance-unexpected.trace",
    ] {
        let path = copy.0.join(relative);
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap()
            .write_all(b"unexpected fixed acceptance input\n")
            .unwrap();
        outcome(&mut t, &configuration(&copy.0, receipt));
        fs::remove_file(path).unwrap();
    }
    for which in 0..10 {
        let mut altered = receipt.clone();
        match which {
            0 => altered["unrecognized_acceptance_field"] = json!(true),
            1 => {
                altered["control_inventory_blake3"][0] =
                    json!(altered["control_inventory_blake3"][0].as_u64().unwrap() ^ 1)
            }
            2 => {
                altered["controls"][0]["actual_accept"] =
                    json!(!altered["controls"][0]["actual_accept"].as_bool().unwrap());
                altered["controls"][0]["matched"] = json!(true);
            }
            3 => {
                altered["build_output_manifest_blake3"][0] =
                    json!(altered["build_output_manifest_blake3"][0].as_u64().unwrap() ^ 1)
            }
            4 => {
                altered["resource_bundle_blake3"][0] =
                    json!(altered["resource_bundle_blake3"][0].as_u64().unwrap() ^ 1)
            }
            5 => altered["schema"] = json!(1),
            6 => altered["profile"] = json!("vesper.lean4lean42/3"),
            7 => {
                altered["kernel_blake3"][0] =
                    json!(altered["kernel_blake3"][0].as_u64().unwrap() ^ 1)
            }
            8 => altered["cargo_build_argv"][2] = json!("--frozen"),
            9 => altered["profile"] = json!("vesper.logos42/1"),
            _ => unreachable!(),
        }
        replace_json(&copy.0.join(RECEIPT), &altered);
        outcome(&mut t, &configuration(&copy.0, receipt));
        replace_from(&root.join(RECEIPT), &copy.0.join(RECEIPT), &[]);
    }
    t.bytes(&driver::artifact::verify_sources(&copy.0).unwrap());
    t.bytes(&before);
    t.bytes(&hash_file(&root.join(RECEIPT)));
    t.verdict("logos_bindings");
}

fn resource_binding_and_inventory_refusals(root: &Path, receipt: &Value, positive: &Value) {
    use driver::protocol::Component;
    let mut t = Trace::default();
    let config = configuration(root, receipt);
    let prepared = driver::artifact::prepare_resource(&config).expect(
        "genuine fixed source compilation and projection, never a caller-created descriptor",
    );
    prepared.revalidate(&config.limits).unwrap();
    let association = serde_json::to_value(prepared.association()).unwrap();
    for digest in [
        &association["resource_bundle_blake3"],
        &receipt["resource_bundle_blake3"],
        &association["projection"]["blake3"],
        &positive["targets"][2]["resource"]["projection"]["blake3"],
    ] {
        t.bytes(&serde_json::to_vec(digest).unwrap());
    }
    let inventory = driver::artifact::resource_inventory(&config, &prepared)
        .expect("actual production native-inventory route on the newly prepared projection");
    prepared.validate_inventory(&inventory).unwrap();
    let owned_module = inventory
        .modules
        .iter()
        .find(|module| module.name.is(&["ResourceModel42Kernel"]))
        .expect("actual projected module")
        .id;
    let aliases = prepared.aliases();
    let catalog = prepared.catalog();
    t.words(&[aliases.len() as u64, catalog.len() as u64]);
    let alias_index = inventory
        .constants
        .iter()
        .position(|constant| {
            constant.module_id == owned_module
                && constant.name.resource_display().ok().as_deref() == Some(aliases[0].as_str())
        })
        .expect("real separately preserved alternate proof");
    let api_index = inventory
        .constants
        .iter()
        .position(|constant| {
            constant.module_id == owned_module
                && constant
                    .name
                    .is(&["Vesper", "ResourceModel42", "evalSteps"])
        })
        .expect("actual evaluator API definition");
    let ordinary_index = inventory
        .constants
        .iter()
        .position(|constant| {
            constant.module_id == owned_module
                && constant.form == 1
                && !constant
                    .name
                    .is(&["Vesper", "ResourceModel42", "evalSteps"])
        })
        .expect("ordinary retained declaration, beyond requested theorem roots");
    let number_index = inventory
        .constants
        .iter()
        .position(|constant| {
            constant.module_id == owned_module
                && constant
                    .name
                    .components
                    .iter()
                    .any(|component| matches!(component, Component::Number(_)))
        })
        .expect("actual private/generated name with numeric component");
    let module_index = inventory
        .modules
        .iter()
        .position(|module| module.id == owned_module)
        .unwrap();
    let producer_bytes = fs::read(prepared.report_path()).unwrap();
    assert!(producer_bytes.len() <= PRODUCER_LIMIT);
    let producer: Value = serde_json::from_slice(&producer_bytes).unwrap();
    let omission_parent = producer["omitted"][0]["parent"].as_str().unwrap();
    let parent_index = inventory
        .constants
        .iter()
        .position(|constant| {
            constant.module_id == owned_module
                && constant.name.resource_display().ok().as_deref() == Some(omission_parent)
        })
        .expect("actual retained definition justifying an implementation-helper omission");
    for which in 0..10 {
        let mut changed = inventory.clone();
        match which {
            0 => changed.constants[alias_index]
                .name
                .components
                .push(Component::String("AcceptanceMissingAlias".into())),
            1 => changed.constants[ordinary_index]
                .name
                .components
                .push(Component::String("AcceptanceUnexpectedDeclaration".into())),
            2 => changed.constants[alias_index].form = 1,
            3 => changed.constants[api_index].form = 2,
            4 => changed.constants[alias_index].skip = 1,
            5 => {
                changed.constants[ordinary_index].name = changed.constants[alias_index].name.clone()
            }
            6 => changed.modules[module_index].path.push_str(".substituted"),
            7 => changed.target = 0,
            8 => {
                changed.constants[alias_index].module_id = inventory
                    .modules
                    .iter()
                    .find(|module| module.id != owned_module)
                    .unwrap()
                    .id
            }
            9 => changed.constants[parent_index].form = 0,
            _ => unreachable!(),
        }
        error(&mut t, prepared.validate_inventory(&changed).err());
    }
    for unsupported in ["0", "a.b", "_@bad", "λ"] {
        let mut changed = inventory.clone();
        changed.constants[ordinary_index]
            .name
            .components
            .push(Component::String(unsupported.into()));
        error(&mut t, prepared.validate_inventory(&changed).err());
    }
    let mut number_as_string = inventory.clone();
    let component = number_as_string.constants[number_index]
        .name
        .components
        .iter_mut()
        .find(|component| matches!(component, Component::Number(_)))
        .unwrap();
    let Component::Number(number) = component else {
        unreachable!()
    };
    *component = Component::String(number.to_string());
    error(&mut t, prepared.validate_inventory(&number_as_string).err());
    // All mutations above operate on actual observed carrier metadata. They
    // are refusal evidence; none produces a successful external replay report.
    prepared.validate_inventory(&inventory).unwrap();

    for path in [
        prepared.source_path(),
        prepared.projection_path(),
        prepared.request_path(),
        prepared.report_path(),
        prepared.root().join("originals/MetatheoryFull.olean"),
        prepared.root().join("projector/KernelSnapshot.lean"),
    ] {
        let backup = Directory::new();
        let original = backup.0.join("actual-bound-bytes");
        fs::copy(&path, &original).unwrap();
        replace_from(&original, &path, b"\n");
        error(&mut t, prepared.revalidate(&config.limits).err());
        replace_from(&original, &path, &[]);
        prepared.revalidate(&config.limits).unwrap();
    }
    let report_path = prepared.report_path();
    let bytes = fs::read(&report_path).unwrap();
    assert!(bytes.len() <= PRODUCER_LIMIT);
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    for which in 0..3 {
        let mut altered = original.clone();
        match which {
            0 => {
                altered["proof_aliases"][0]["name"] =
                    json!("ResourceKernelProofAliases.substituted")
            }
            1 => altered["omitted"][0]["parent"] = json!("AcceptanceUnrelatedParent"),
            2 => altered["occurrences"][0]["module"] = json!("AcceptanceWrongOrigin"),
            _ => unreachable!(),
        }
        replace_json(&report_path, &altered);
        error(&mut t, prepared.revalidate(&config.limits).err());
        let backup = Directory::new();
        let file = backup.0.join("producer-report.json");
        fs::write(&file, &bytes).unwrap();
        replace_from(&file, &report_path, &[]);
    }
    for path in [
        prepared.projection_path(),
        prepared.root().join("originals/MetatheoryFull.olean"),
    ] {
        let backup = Directory::new();
        let file = backup.0.join("actual-object");
        fs::copy(&path, &file).unwrap();
        fs::remove_file(&path).unwrap();
        error(&mut t, prepared.revalidate(&config.limits).err());
        replace_from(&file, &path, &[]);
    }
    let sidecar = prepared.projection_path().with_extension("olean.private");
    fs::write(&sidecar, b"unbound projected sidecar").unwrap();
    error(&mut t, prepared.revalidate(&config.limits).err());
    fs::remove_file(sidecar).unwrap();
    prepared.revalidate(&config.limits).unwrap();
    prepared.validate_inventory(&inventory).unwrap();
    for limits in [
        Limits {
            artifact_files: 1,
            ..config.limits.clone()
        },
        Limits {
            artifact_bytes: 1,
            ..config.limits.clone()
        },
    ] {
        error(&mut t, prepared.revalidate(&limits).err());
    }
    let mut small_inventory = config.clone();
    small_inventory.limits.declarations = 1;
    error(
        &mut t,
        driver::artifact::resource_inventory(&small_inventory, &prepared).err(),
    );
    prepared.revalidate(&config.limits).unwrap();
    t.verdict("logos_projection");
}

#[test]
// Platform-neutral Lean replay; CI runs it on Linux only (docs/ci-platforms.md),
// and macOS skips it in BUILD.bazel. `cargo test -- --ignored` still runs it.
#[cfg_attr(
    windows,
    ignore = "long platform-neutral Lean replay; runs on Linux CI (docs/ci-platforms.md)"
)]
fn genuine_three_model_replay_and_independent_refusal_matrix() {
    let _serial = SERIAL.lock().unwrap_or_else(|poison| poison.into_inner());
    let started = Instant::now();
    let root=std::env::var_os(VESPER_ROOT).map(PathBuf::from)
        .expect("VESPER_LOGOS42_ROOT must name the genuinely prepared candidate; missing is HARDFAIL, never skip");
    let root = root
        .canonicalize()
        .expect("actual prepared candidate directory");
    assert!(root.is_dir());
    let receipt_bytes = fs::read(root.join(RECEIPT)).expect("genuine sealed setup receipt");
    assert!(receipt_bytes.len() <= RECEIPT_LIMIT);
    let receipt: Value = serde_json::from_slice(&receipt_bytes).unwrap();
    let expected = controls();
    let executable = binary();
    let limits = Limits::default();
    transport_faults(&executable);
    coverage_refusals(&limits);
    resource_route_and_skip_refusals(&limits, &expected);
    control_and_shape_refusals(&limits, &expected);
    preflight_refusals(&executable, &root, &receipt);
    let positive = genuine_positive(&executable, &root, &receipt_bytes);
    resource_binding_and_inventory_refusals(&root, &receipt, &positive);
    binding_refusals(&root, &receipt);
    eprintln!(
        "logos42 complete serial acceptance wall time {:.2}s",
        started.elapsed().as_secs_f64()
    );
}
