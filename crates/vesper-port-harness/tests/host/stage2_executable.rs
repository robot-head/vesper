//! Stage 2's native executables against `vesper build`: each fixture
//! package under tests/fixtures/stage2_executable is
//! built into an object by `vesper-exe-builder.wasm` (packages/vesper-exe-builder
//! built by Stage 2 and composed with the Cranelift component) under the
//! pinned wasmtime CLI, and linked as `vesper build` links one
//! (`cc <object> -o <path> -lm`). The reference compiler builds the same package
//! with `vesper build` and `vesper emit --emit object`. The objects must be
//! byte-identical, and the two executables must exit with the same status
//! and print the same output.
//!
//! Inputs: [`stage2::EXE_BUILDER_ENV`] (the composed component, from
//! `//:vesper-exe-builder.wasm`), the wasmtime CLI ([`stage2::wasmtime`])
//! and [`vesper_port_harness::COMPILER_ENV`] (the reference compiler). Bazel
//! passes all three. Without the builder or the compiler, the test says so
//! and passes outside Bazel and SH7 qualification.
//!
//! `VESPER_STAGE2_BACKEND=sh7` (the SH7 switch gate) drops the
//! byte comparison of `stage2_executables_match_rust`' objects, which the
//! Vesper backend can never reproduce, and keeps the behaviour comparison
//! of the linked executables; see [`Backend`].
pub mod decision;
pub mod support;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use vesper_port_harness::stage2::backend::Backend;
use vesper_port_harness::stage2::link_record::{
    ARGUMENT_SEPARATOR, COMPILE_FLAG, COMPILES_FILE, LINK_ARGS_FILE, LINK_OBJECT_FILE, OUTPUT_FLAG,
    RECORD_DIR_ENV,
};
use vesper_port_harness::stage2::{self, ExeLinkInput, elf_compare};

#[path = "../stage2_executable/compilers.rs"]
mod compilers;
#[path = "../stage2_executable/cross_runner.rs"]
mod cross_runner;
#[path = "../stage2_executable/foreign_object.rs"]
mod foreign_object;
#[path = "../stage2_executable/native_corpus.rs"]
mod native_corpus;
#[path = "../stage2_executable/observation.rs"]
mod observation;
#[path = "../stage2_executable/option_required.rs"]
mod option_required;
#[path = "../stage2_executable/package_jit.rs"]
mod package_jit;
#[path = "../stage2_executable/windows_unwind.rs"]
mod windows_unwind;

/// The fixtures, by directory under tests/fixtures/stage2_executable, and whether
/// their exit status is defined (a Unit `main` leaves the return register
/// as it is, so only its object is compared).
const FIXTURES: &[(&str, bool)] = &[
    ("hello", true),
    ("main_module", true),
    ("fib", true),
    ("float_remainders", true),
    ("wide_rotations", true),
    ("checked_element_write", true),
    ("checked_wide", true),
    ("checked_unsigned_product", true),
    ("mul_wide", true),
    ("checked_negation", true),
    ("checked_wide_negation", true),
    ("mixed_enum_words", true),
    ("truncate_owned", true),
    ("float_views", true),
    ("wide_seq", true),
    ("finish_sequence", true),
    ("slice_iteration", true),
    ("lent_iteration", true),
    ("guarded_drop", true),
    ("guarded_view", true),
    ("branch", true),
    ("structs", true),
    ("aggregate_text", true),
    ("owned_sequence_field", true),
    ("match_owned_sequence", true),
    ("replace_aggregate", true),
    ("split_sink_argument", true),
    ("sink_string", true),
    ("unit", false),
    ("unit_patterns", true),
    ("never_result", true),
    ("handler_lexical_return", true),
    ("unreached", true),
    ("entry_inline", true),
    ("entry_table", true),
    ("check_table", true),
    ("packed_enum_result", true),
    ("owned_string_result", true),
    ("constructor_join", true),
    ("loop_break_join", true),
    ("handlers", true),
    ("handler_owned_parameter", true),
    ("handler_field_views", true),
    ("aggregate_text_equality", true),
    ("nested_sequence_handles", true),
    ("nested_sequence_pop", true),
    ("sequence_last", true),
    ("sequence_truncate_drop", true),
    ("sequence_try_set_drop", true),
    ("sequence_extend_reversed", true),
    ("copy_sequence_temp", true),
    ("generic_inline", true),
];
/// Fixtures with `.vsys` operations: the exe builder's link plan names the
/// libraries and the package objects the executable links. `vesper
/// emit --emit object` does not take `.vsys` imports, so only the two
/// executables are compared.
const FOREIGN_FIXTURES: &[(&str, bool)] = &[
    ("vsys_argc", true),
    ("vsys_blake3", true),
    ("vsys_wide_result", true),
    ("vsys_cstr_list", true),
    ("vsys_cwstr", true),
    ("vsys_pinned", true),
    ("vsys_wire_enum", true),
    ("vsys_stdout", true),
];
/// The target both compilers build for (an explicit triple with no extra
/// CPU features, so objects do not depend on the machine).
const TRIPLE: &str = "x86_64-unknown-linux-gnu";
const BATCH_FIXTURE: &str = "vsys_blake3";
const BOX_EXIT_FIXTURE: &str = "box_fail_exit";
// Stage 2 specializes this scalar handler before native emission. Qualify
// its linked result against the reference compiler's general handler lowering.
const STATEFUL_FIXTURE: &str = "stateful_handlers";
/// `vesper build`'s linker on this target.
const LINKER: &str = "cc";
/// Why @vesper/exe-builder declines the object (`OBJECT_*`).
const OBJECT_DECLINES: &[&str] = &[
    "",
    "Stage 2's front end made no calls input",
    "native-lib answered with an error",
    "(no exe-builder reason)",
    "native-lib ran out of Stage 2's memory",
    "the program needs capability verifiers",
    "the program has foreign operations",
    "a phase parked its result (the next phase did not run)",
];

/// The fixture packages, from the crate directory.
const FIXTURES_FROM_CRATE: &str = "../../tests/fixtures/stage2_executable";

/// The crate directory: where Cargo runs the tests, or the package's runfiles
/// directory under Bazel. Paths such as `../../packages` start here.
fn crate_dir() -> PathBuf {
    for base in [
        Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf(),
        PathBuf::from("."),
    ] {
        if base.join(FIXTURES_FROM_CRATE).is_dir() {
            return std::fs::canonicalize(base).unwrap();
        }
    }
    panic!("no {FIXTURES_FROM_CRATE} beside the test")
}

fn fixtures() -> PathBuf {
    std::fs::canonicalize(crate_dir().join(FIXTURES_FROM_CRATE)).unwrap()
}

fn bazel() -> bool {
    std::env::var_os("TEST_SRCDIR").is_some()
}

/// A path from the environment, absolute (Bazel gives runfiles paths).
fn env_path(name: &str) -> Option<PathBuf> {
    let path = PathBuf::from(std::env::var_os(name).filter(|v| !v.is_empty())?);
    Some(std::fs::canonicalize(&path).unwrap_or(path))
}

/// A missing input must fail qualification even when Cargo runs outside Bazel.
fn qualification_inputs() -> Option<(PathBuf, PathBuf)> {
    component_and_reference(stage2::EXE_BUILDER_ENV)
}

fn component_and_reference(component: &str) -> Option<(PathBuf, PathBuf)> {
    let backend = Backend::from_environment().unwrap();
    let builder = env_path(component);
    let compiler = env_path(vesper_port_harness::COMPILER_ENV);
    if let (Some(builder), Some(compiler)) = (builder, compiler) {
        if backend == Backend::Sh7 {
            backend.verify_builder(&builder).unwrap();
            assert!(
                compiler.is_file(),
                "missing reference compiler {compiler:?}"
            );
            assert_ne!(compiler, builder, "the reference must be independent");
        }
        return Some((builder, compiler));
    }
    assert!(
        !bazel() && backend != Backend::Sh7,
        "{} and {} must be set for qualification",
        component,
        vesper_port_harness::COMPILER_ENV
    );
    eprintln!(
        "skipped: set {} and {}",
        component,
        vesper_port_harness::COMPILER_ENV
    );
    None
}

fn run(command: &mut Command) -> Result<std::process::Output, String> {
    command.env("VESPER_BUILD_UI", "simple");
    command.output().map_err(|e| format!("{command:?}: {e}"))
}

fn checked(command: &mut Command) -> Result<(), String> {
    let out = run(command)?;
    if out.status.success() {
        return Ok(());
    }
    Err(format!(
        "{command:?} failed ({}):\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    ))
}

/// An optimized checkpoint with one interned name and empty program and calls
/// sections. Names in this fixture are word-aligned.
fn checkpoint_with_name(name: &[u8]) -> Vec<u8> {
    const EMPTY_SECTION_WORDS: usize = 64;
    let mut wire = Vec::new();
    for word in [0, 1, 1, name.len() as u64] {
        wire.extend(word.to_le_bytes());
    }
    wire.extend(name);
    wire.extend([0; EMPTY_SECTION_WORDS * size_of::<u64>()]);
    wire
}

#[test]
fn inline_checkpoint_preserves_words_across_chunk_boundaries() {
    let backend = Backend::from_environment().unwrap();
    let Some(builder) = env_path(stage2::EXE_BUILDER_ENV) else {
        assert!(
            !bazel() && backend != Backend::Sh7,
            "{} is required for qualification",
            stage2::EXE_BUILDER_ENV
        );
        eprintln!(
            "skipped: set {} to the composed executable builder",
            stage2::EXE_BUILDER_ENV
        );
        return;
    };
    backend.verify_builder(&builder).unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let path = scratch.path().join("probe.o.walk");
    let words_path = scratch.path().join("probe.o.words");
    let pending = scratch.path().join("probe.o.walk.pending");
    std::fs::write(&words_path, []).unwrap();
    let apply = |input: &[u8], snapshot: &str| {
        std::fs::write(&path, input).unwrap();
        checked(
            stage2::builder_command(&stage2::builder_host().unwrap(), backend)
                .unwrap()
                .arg("--dir")
                .arg(format!("{}::.", scratch.path().display()))
                .args(["--argv0", "exe-builder"])
                .arg(&builder)
                .args(["fixture", TRIPLE, "probe.o", "status", "inline-apply"]),
        )
        .unwrap();
        let status = std::fs::read_to_string(scratch.path().join("status")).unwrap();
        let file = scratch.path().join(snapshot);
        std::fs::copy(&path, &file).unwrap();
        serde_json::json!({
            "status": status.trim(),
            "pending": pending.exists(),
            "image": file,
        })
    };
    // The encoder also interns built-in type names. Preserve that small
    // canonical output, changing only this variable-length name and its length.
    const MARKER: &[u8; 8] = b"markword";
    let small = apply(&checkpoint_with_name(MARKER), "small.walk");
    let canonical = std::fs::read(&path).unwrap();
    const NAME_BYTES: usize = 2 * 1024 * 1024;
    let large: Vec<_> = b"checkpoint-word-payload"
        .iter()
        .copied()
        .cycle()
        .take(NAME_BYTES)
        .collect();
    let large = apply(&checkpoint_with_name(&large), "large.walk");
    let malformed = apply(MARKER, "malformed.walk");
    // A missing input must preserve the last checkpoint and discard any
    // incomplete write left by an interrupted attempt.
    std::fs::remove_file(words_path).unwrap();
    std::fs::write(&pending, MARKER).unwrap();
    let interrupted = apply(&canonical, "interrupted.walk");
    let records = serde_json::json!({
        "small": small, "large": large, "malformed": malformed, "interrupted": interrupted,
    });
    observation::verdict(
        "inline_checkpoint_preserves_words_across_chunk_boundaries",
        &serde_json::to_vec(&records).unwrap(),
    );
}

/// `vesper build`'s link of `object` and the link plan's inputs
/// ([`stage2::link_executable`], which `//:vesper_shipped_stage2` uses too).
fn link(object: &Path, plan: &[ExeLinkInput], dir: &Path, exe: &Path) -> Result<(), String> {
    stage2::link_executable(object, plan, dir, exe)
}

/// Builds one fixture with both compilers; `Err` names what differed.
fn compare(
    builder: &Path,
    wasmtime: &Path,
    compiler: &Path,
    name: &str,
    (defined_status, compare_objects): (bool, bool),
    scratch: &Path,
) -> Result<(), String> {
    let package = fixtures().join(name);
    let dir = scratch.join(name);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let object = dir.join("stage2.o");
    let built = stage2::build_executable(&stage2::ExeRequest {
        builder,
        wasmtime,
        package: &package,
        target: TRIPLE,
        object: &object,
        scratch: &dir.join("scratch"),
    })?;
    if built.object != 0 {
        let why = OBJECT_DECLINES
            .get(built.object as usize)
            .copied()
            .unwrap_or("an unknown reason");
        return Err(format!("declined ({why}): {}", built.error.trim_end()));
    }
    let stage2_exe = dir.join("stage2");
    link(&object, &built.link, &dir, &stage2_exe)?;
    if name == BATCH_FIXTURE {
        let phased = dir.join("phased");
        stage2::build_shipped(
            builder,
            wasmtime,
            &package,
            TRIPLE,
            &dir.join("shipped"),
            &phased,
        )?;
        let phased_object = phased.join("shipped.o");
        if !decision::matches(
            "builder_files",
            serde_json::json!({"first": object, "second": phased_object}),
        ) {
            return Err("phased and monolithic Stage 2 objects differ".to_owned());
        }
    }
    let rust_object = dir.join("rust.o");
    // The SH7 backend's objects differ from Cranelift's by design: the two
    // executables' exit status and output are the check.
    let backend = Backend::from_environment()?;
    let compare_objects = compare_objects && backend.objects_equal_rust();
    if compare_objects {
        checked(
            Command::new(compiler)
                .args(["emit", "--emit", "object", "--target", TRIPLE])
                .arg(&package)
                .arg("-o")
                .arg(&rust_object),
        )?;
    }
    let rust_exe = dir.join("rust");
    checked(
        Command::new(compiler)
            .args(["build", "--target", TRIPLE])
            .arg(&package)
            .arg("-o")
            .arg(&rust_exe),
    )?;
    if compare_objects
        && !decision::matches(
            "builder_files",
            serde_json::json!({"first": object, "second": rust_object}),
        )
    {
        return Err(format!(
            "objects differ: {} {}",
            object.display(),
            rust_object.display()
        ));
    }
    let ours = run(&mut Command::new(&stage2_exe))?;
    let theirs = run(&mut Command::new(&rust_exe))?;
    if name == BOX_EXIT_FIXTURE {
        // A missing exceptional drop does not affect the ordinary return
        // code. Count and check the actual allocation lifetimes as well.
        let counted = dir.join("counted");
        checked(
            Command::new(LINKER)
                .arg(&object)
                .arg(package.join("count.c"))
                .arg("-Wl,--wrap=main,--wrap=calloc,--wrap=free")
                .arg("-o")
                .arg(&counted),
        )?;
        let run = run(&mut Command::new(&counted))?;
        observation::answers(observation::STDOUT, &run, &theirs)?;
        eprint!("{}", String::from_utf8_lossy(&run.stderr));
    }
    let case = if defined_status {
        observation::STDOUT
    } else {
        observation::STDOUT_UNIT
    };
    observation::answers(case, &ours, &theirs)
}

#[test]
fn stage2_executables_match_rust() {
    let Some((builder, compiler)) = qualification_inputs() else {
        return;
    };
    let wasmtime = stage2::builder_host().unwrap();
    let scratch = std::env::temp_dir().join(format!("vesper-stage2-exe-{}", std::process::id()));
    let mut failures = Vec::new();
    let check_boxes = Backend::from_environment().unwrap() == Backend::Sh7;
    let fixtures = FIXTURES
        .iter()
        .map(|&(name, status)| (name, (status, true)))
        .chain(
            FOREIGN_FIXTURES
                .iter()
                .map(|&(name, status)| (name, (status, false))),
        )
        .chain(std::iter::once((STATEFUL_FIXTURE, (true, false))))
        .chain(check_boxes.then_some((BOX_EXIT_FIXTURE, (true, false))));
    let mut compared = 0;
    for (name, checks) in fixtures {
        match compare(&builder, &wasmtime, &compiler, name, checks, &scratch) {
            Ok(()) => {
                compared += 1;
                eprintln!("{name}: identical");
            }
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    let _ = std::fs::remove_dir_all(&scratch);
    observation::summary(
        compared,
        FIXTURES.len() + FOREIGN_FIXTURES.len() + 1 + usize::from(check_boxes),
        &failures,
    );
    println!("flip-gate differential differences=0 cases={compared}");
}

/// A successful Wasm builder run says nothing about the code generated
/// by the native compiler it produced. In particular a lost packed write
/// in the compiler's symbol table broke all sequence runtime lookups.
#[test]
fn sh7_native_programs_match_rust() {
    if Backend::from_environment().unwrap() != Backend::Sh7 {
        return;
    }
    let (candidate, reference) = compilers::qualified_compilers();
    let scratch = tempfile::tempdir().unwrap();
    let fixtures = FIXTURES
        .iter()
        .chain(FOREIGN_FIXTURES)
        .copied()
        .chain([(STATEFUL_FIXTURE, true)]);
    let mut compared = 0;
    let mut failures = Vec::new();
    check_sim_host(candidate.as_path(), reference.as_path());
    for (name, defined) in fixtures {
        let dir = scratch.path().join(name);
        std::fs::create_dir(&dir).unwrap();
        let compile = |compiler: &Path, output: &str| {
            let exe = dir.join(output);
            checked(
                Command::new(compiler)
                    .args(["build", "--target", TRIPLE])
                    .arg(self::fixtures().join(name))
                    .arg("-o")
                    .arg(&exe),
            )?;
            run(&mut Command::new(exe))
        };
        match (compile(reference, "rust"), compile(candidate, "candidate")) {
            (Ok(expected), Ok(actual))
                if observation::answers(
                    if defined {
                        observation::MAIN
                    } else {
                        observation::UNIT
                    },
                    &actual,
                    &expected,
                )
                .is_ok() =>
            {
                compared += 1;
                eprintln!("{name}: matched");
            }
            (expected, actual) => {
                failures.push(format!("{name}: Rust {expected:?}, SH7 {actual:?}"))
            }
        }
    }
    observation::summary(
        compared,
        FIXTURES.len() + FOREIGN_FIXTURES.len() + 1,
        &failures,
    );
    compared += option_required::compare_objects(candidate, reference);
    println!("flip-gate differential differences=0 cases={compared}");
}

/// Qualify object emission by the freshly linked CLI itself on every
/// required standalone Stage 2 source, including non-host targets.
#[test]
fn sh7_cli_emits_required_native_corpus() {
    if Backend::from_environment().unwrap() != Backend::Sh7 {
        return;
    }
    let (candidate, reference) = compilers::qualified_compilers();
    let cases = native_corpus::check(candidate, reference);
    println!("flip-gate differential differences=0 cases={cases}");
}

/// Programs of `vesper ebpf check --load`: raw instruction slots as
/// 16 hex digits in memory byte order (`r0 = 0; exit`, and `exit` alone,
/// which the pre-flight verifier rejects for the unset `r0`).
const EBPF_LOAD_PROGRAMS: &[(&str, &str)] = &[
    ("accepted.hex", "b700000000000000\n9500000000000000\n"),
    ("rejected.hex", "9500000000000000\n"),
    ("malformed.hex", "b7000000\n"),
];
/// The options after each program: the listing, a stack budget the report
/// must honor, and the options in either order.
const EBPF_LOAD_ARGUMENTS: &[&[&str]] = &[
    &["--load"],
    &["--load", "--disassemble"],
    &["--load", "--stack-budget", "8"],
    &["--stack-budget", "8", "--load"],
];

/// `vesper ebpf check --load`: the native Stage 2 `vesper` loads
/// into the running kernel through `@vesper/ebpf-load`, or reports that
/// `bpf(2)` is unavailable, as the reference compiler's `kernel_load` does.
fn check_ebpf_load(exe: &Path, compiler: &Path, scratch: &Path) {
    let dir = scratch.join("ebpf-load");
    std::fs::create_dir_all(&dir).unwrap();
    let mut cases: Vec<Vec<String>> = Vec::new();
    for (name, text) in EBPF_LOAD_PROGRAMS {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        let path = path.to_str().unwrap().to_string();
        for arguments in EBPF_LOAD_ARGUMENTS {
            let mut case = vec!["ebpf".to_string(), "check".to_string(), path.clone()];
            case.extend(arguments.iter().map(|a| a.to_string()));
            cases.push(case);
        }
    }
    cases.push(
        ["ebpf", "check", "--load", "missing.hex"]
            .iter()
            .map(|a| a.to_string())
            .collect(),
    );
    for case in &cases {
        let ours = run(Command::new(exe).args(case).current_dir(&dir)).unwrap();
        let theirs = run(Command::new(compiler).args(case).current_dir(&dir)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {case:?} answers differently: {error}"));
    }
}

/// The sources of `vesper verify --extract`: a program with a
/// contract, a program with structs and its Lean proofs, and sources with
/// syntax and type errors. SH7 must match the full rejection documents.
const EXTRACT_CONTRACT: &str = "fn answer() -> u64 { 7 }\nfn ensures_answer(r: u64) -> bool { r == 7 }\nfn main() -> u64 { answer() }\n";
const EXTRACT_STRUCTS: &str = include_str!("../../../../tests/fixtures/lean_extract/structs.ves");
const EXTRACT_STRUCTS_PROOFS: &str =
    include_str!("../../../../tests/fixtures/lean_extract/structs.proofs.lean");
const EXTRACT_CONTRACT_PROOFS: &str = "theorem answer_ok : True := trivial\ntheorem answer_input : Vesper.\u{ab}answer$admissible\u{bb} := trivial\n";

/// The Lean the extraction replays through: `VESPER_LEAN`, else `lean`.
const LEAN_ENV: &str = "VESPER_LEAN";
const LEAN_VERSION_TEXT: &str = "version 4.35.0,";

/// The Lean 4.35.0 binary to hand `--lean`, when one is installed.
fn extract_lean() -> Option<String> {
    let selected = std::env::var(LEAN_ENV).unwrap_or_else(|_| "lean".to_string());
    let out = Command::new(&selected).arg("--version").output().ok()?;
    (out.status.success() && String::from_utf8_lossy(&out.stdout).contains(LEAN_VERSION_TEXT))
        .then_some(selected)
}

/// `vesper verify SOURCE --extract`: the native Stage 2 `vesper`
/// extracts, compiles, replays and audits through Lean as the reference compiler
/// does, in text, `--json` and `--emit-lean`, with proofs, selected theorems
/// and contract bindings; the failures that need no Lean always compare.
fn check_verify_extract(exe: &Path, compiler: &Path, scratch: &Path) {
    let dir = scratch.join("verify-extract");
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, text: &str| -> String {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_string()
    };
    let contract = write("contract.ves", EXTRACT_CONTRACT);
    let structs = write("structs.ves", EXTRACT_STRUCTS);
    let faulty = write("faulty.ves", "fn main( -> u64 { 1 }\n");
    let typing = write("typing.ves", "fn main() -> u64 { true }\n");
    let structs_proofs = write("structs.proofs.lean", EXTRACT_STRUCTS_PROOFS);
    let contract_proofs = write("contract.proofs.lean", EXTRACT_CONTRACT_PROOFS);
    let strs = |a: &[&str]| -> Vec<String> { a.iter().map(|s| s.to_string()).collect() };
    let mut cases: Vec<Vec<String>> = Vec::new();
    let missing_lean = ["--lean", "missing-lean"];
    for json in [None, Some("--json")] {
        let mut tail: Vec<&str> = missing_lean.to_vec();
        tail.extend(json);
        for source in [&contract, &structs, &faulty, &typing] {
            let mut case = strs(&["verify", source, "--extract"]);
            case.extend(strs(&tail));
            cases.push(case);
        }
    }
    cases.push(strs(&["verify", "absent.ves", "--extract", "--json"]));
    cases.push(strs(&[
        "verify",
        &contract,
        "--extract",
        "--proofs",
        "absent.lean",
        "--json",
    ]));
    cases.push(strs(&[
        "verify",
        &contract,
        "--extract",
        "--contract-proof",
        "missing=Proof.ok",
        "--lean",
        "missing-lean",
        "--json",
    ]));
    cases.push(strs(&[
        "verify",
        &contract,
        "--extract",
        "--contract-proof",
        "answer=Proof.ok",
        "--lean",
        "missing-lean",
        "--json",
    ]));
    let lean = extract_lean();
    assert!(
        lean.is_some() || Backend::from_environment().unwrap() != Backend::Sh7,
        "SH7 verification needs Lean {LEAN_VERSION_TEXT} set {LEAN_ENV}"
    );
    if let Some(lean) = lean {
        let lean = lean.as_str();
        for json in [&[][..], &["--json"][..], &["--emit-lean"][..]] {
            let mut witness = strs(&["verify", &contract, "--extract", "--lean", lean]);
            witness.extend(strs(json));
            cases.push(witness);
            let mut proofs = strs(&[
                "verify",
                &structs,
                "--extract",
                "--proofs",
                &structs_proofs,
                "--lean",
                lean,
            ]);
            proofs.extend(strs(json));
            cases.push(proofs);
            let mut selected = strs(&[
                "verify",
                &structs,
                "--extract",
                "--proofs",
                &structs_proofs,
                "--theorem",
                "VesperProofs.Structs.main_value",
                "--lean",
                lean,
            ]);
            selected.extend(strs(json));
            cases.push(selected);
            let mut bound = strs(&[
                "verify",
                &contract,
                "--extract",
                "--proofs",
                &contract_proofs,
                "--contract-proof",
                "answer=answer_ok",
                "--contract-witness",
                "answer=answer_input",
                "--allow-axiom",
                "propext",
                "--allow-axiom",
                "Classical.choice",
                "--allow-axiom",
                "Quot.sound",
                "--lean",
                lean,
            ]);
            bound.extend(strs(json));
            cases.push(bound);
        }
    }
    let mut compared = 0;
    for case in &cases {
        let ours = run(Command::new(exe).args(case).current_dir(&dir)).unwrap();
        if observation::declined(&ours, observation::VERIFY) {
            continue;
        }
        let theirs = run(Command::new(compiler).args(case).current_dir(&dir)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {case:?} answers differently: {error}"));
        compared += 1;
    }
    observation::count(observation::VERIFY, compared, cases.len());
}
/// Targets `.vsys` libraries support (`VSYS_TARGETS`), built with the
/// recording linker instead of the host's, which cannot link the others:
/// the Linux x86-64 host's own (so the fixtures also compare there) and the
/// targets that are not the host's, with the fixtures built for each. riscv64
/// has the fixtures that need no per-target `std` descriptor (none exist for
/// it: the reference refuses `vsys_argc` and `vsys_stdout` there too).
const CROSS_TARGETS: &[(&str, &[&str])] = &[
    (TRIPLE, ALL_FOREIGN_FIXTURES),
    (foreign_object::ARM_LINUX, ALL_FOREIGN_FIXTURES),
    ("aarch64-apple-darwin", ALL_FOREIGN_FIXTURES),
    (foreign_object::RISCV_LINUX, RISCV64_FIXTURES),
];
/// The `.vsys` fixtures that do not import `std`'s fs or env.
const RISCV64_FIXTURES: &[&str] = &[
    "vsys_blake3",
    "vsys_wide_result",
    "vsys_cstr_list",
    "vsys_cwstr",
    "vsys_pinned",
    "vsys_wire_enum",
];
/// Every `.vsys` fixture, by name.
const ALL_FOREIGN_FIXTURES: &[&str] = &[
    "vsys_argc",
    "vsys_blake3",
    "vsys_wide_result",
    "vsys_cstr_list",
    "vsys_cwstr",
    "vsys_pinned",
    "vsys_wire_enum",
    "vsys_stdout",
];
/// The linker that records its inputs (src/bin/vesper-link-record.rs).
const RECORDING_LINKER: &str = env!("CARGO_BIN_EXE_vesper-link-record");
/// The linker's closing library and the output flag.
const LINK_MATH: &str = "-lm";
/// The extension of a package object that needs no compiling.
const PREBUILT_EXTENSION: &str = "o";

/// The file names of the sources `vesper build` compiled, in order.
fn recorded_compiles(record: &Path) -> Vec<String> {
    let text = std::fs::read_to_string(record.join(COMPILES_FILE)).unwrap_or_default();
    text.lines()
        .filter_map(|line| {
            let args: Vec<&str> = line.split(ARGUMENT_SEPARATOR).collect();
            let source = args.get(args.iter().position(|a| *a == COMPILE_FLAG)? + 1)?;
            Some(file_name(Path::new(source)))
        })
        .collect()
}

fn file_name(path: &Path) -> String {
    path.file_name().unwrap().to_string_lossy().into_owned()
}

/// Compare the two compilers' objects, package sources and linker arguments.
/// SH7 compares the objects' link interfaces on foreign targets. The host
/// fixtures also execute under `stage2_executables_match_rust`.
fn compare_cross(
    builder: &Path,
    wasmtime: &Path,
    compiler: &Path,
    (name, triple): (&str, &str),
    scratch: &Path,
    runner: Option<&cross_runner::Tools>,
) -> Result<(), String> {
    let package = fixtures().join(name);
    let dir = scratch.join(format!("{name}-{triple}"));
    let record = dir.join("record");
    std::fs::create_dir_all(&record).map_err(|e| format!("{}: {e}", record.display()))?;
    let object = dir.join("stage2.o");
    let built = stage2::build_executable(&stage2::ExeRequest {
        builder,
        wasmtime,
        package: &package,
        target: triple,
        object: &object,
        scratch: &dir.join("scratch"),
    })?;
    if built.object != 0 {
        let why = OBJECT_DECLINES
            .get(built.object as usize)
            .copied()
            .unwrap_or("an unknown reason");
        return Err(format!("declined ({why}): {}", built.error.trim_end()));
    }
    checked(
        Command::new(compiler)
            .env(RECORD_DIR_ENV, &record)
            .args(["build", "--target", triple, "--linker", RECORDING_LINKER])
            .arg(&package)
            .arg(OUTPUT_FLAG)
            .arg(dir.join("rust")),
    )?;
    let ours = std::fs::read(&object).map_err(|e| format!("{}: {e}", object.display()))?;
    let theirs = std::fs::read(record.join(LINK_OBJECT_FILE)).map_err(|e| format!("{e}"))?;
    // An ELF executable's functions each get a section from the reference
    // compiler (`function_sections`) and share one `.text` in Stage 2's.
    if Backend::from_environment()? == Backend::Sh7 {
        foreign_object::compare(triple, &ours, &theirs)?;
    } else if ours != theirs {
        elf_compare::same_code(&ours, &theirs).map_err(|e| {
            format!(
                "objects differ ({} bytes from Stage 2, {} from Rust): {e}",
                ours.len(),
                theirs.len()
            )
        })?;
    }
    let sources: Vec<String> = built
        .link
        .iter()
        .filter_map(|input| match input {
            ExeLinkInput::Object(file)
                if file.extension().and_then(|e| e.to_str()) != Some(PREBUILT_EXTENSION) =>
            {
                Some(file_name(file))
            }
            _ => None,
        })
        .collect();
    // After the object and the package objects: `-o <exe>`, then the
    // libraries, `-lpthread -ldl` and `-lm`.
    let recorded =
        std::fs::read_to_string(record.join(LINK_ARGS_FILE)).map_err(|e| e.to_string())?;
    let args: Vec<&str> = recorded.lines().collect();
    let output_at = args.iter().position(|a| *a == OUTPUT_FLAG).ok_or("no -o")?;
    let objects = built
        .link
        .iter()
        .filter(|input| matches!(input, ExeLinkInput::Object(_)))
        .count();
    let mut expected = Command::new(RECORDING_LINKER);
    stage2::unix_libraries(&mut expected, &built.link, &[], cfg!(target_os = "macos"));
    let mut expected: Vec<String> = expected
        .get_args()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    expected.push(LINK_MATH.to_owned());
    let actual: Vec<String> = args[output_at + 2..]
        .iter()
        .map(|a| (*a).to_owned())
        .collect();
    if !observation::matches(
        "command_link",
        serde_json::json!({
            "sources": sources,
            "recorded": recorded_compiles(&record),
            "output_at": output_at,
            "objects": objects,
            "expected": expected,
            "actual": actual,
        }),
    ) {
        return Err(format!(
            "link invocation differs: {sources:?}, {objects} objects, planned {expected:?}, actual {actual:?}"
        ));
    }
    if let Some(tools) = runner {
        tools.compare(&dir, &object, &record.join(LINK_OBJECT_FILE), &built.link)?;
    }
    Ok(())
}

#[test]
fn stage2_cross_target_vsys_builds_match_rust() {
    let Some((builder, compiler)) = qualification_inputs() else {
        return;
    };
    let wasmtime = stage2::builder_host().unwrap();
    let runners = cross_runner::configured().expect("cross-target execution tools");
    let scratch =
        std::env::temp_dir().join(format!("vesper-stage2-cross-vsys-{}", std::process::id()));
    let mut failures = Vec::new();
    let mut builds = 0;
    for &(triple, names) in CROSS_TARGETS {
        for &name in names {
            builds += 1;
            match compare_cross(
                &builder,
                &wasmtime,
                &compiler,
                (name, triple),
                &scratch,
                runners.get(triple),
            ) {
                Ok(()) => eprintln!("{name} for {triple}: matched"),
                Err(e) => failures.push(format!("{name} for {triple}: {e}")),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&scratch);
    observation::summary(builds - failures.len(), builds, &failures);
    println!("flip-gate differential differences=0 cases={builds}");
}

/// The Stage 2 `vesper` (packages/vesper-cli), relative to this crate.
/// The repository's examples, from the crate directory.
const EXAMPLES: &str = "../../examples";
const CLI_PACKAGE: &str = "../../packages/vesper-cli";
const SH7_CLI_PACKAGE: &str = "../../target/sh7/packages/vesper-cli";
const SH7_CLI_OUTPUT: &str = "../../target/flip-gate/vesper-sh7";
const EXPORT_SH7: &str = "VESPER_SH7_EXPORT_CLI";
/// The arguments both `vesper`s must answer byte for byte.
const CLI_ANSWERS: &[&[&str]] = &[&[], &["--help"], &["-h"], &["--version"], &["-V"]];

/// Dependency-free scripts: exit status, output and the launcher's
/// errors match the reference compiler's.
const SCRIPT_FIXTURES: &[(&str, &[u8])] = &[
    ("seven.ves", b"fn main() -> i64 { 7 }\n"),
    ("wide.ves", b"fn main() -> i64 { 300 }\n"),
    (
        "shebang.ves",
        b"#!/usr/bin/env -S vesper --jit\nfn main() -> i64 { 3 }\n",
    ),
    ("unit.ves", b"fn main() -> () { }\n"),
    ("takes.ves", b"fn main(x: i64) -> i64 { x }\n"),
    ("nomain.ves", b"fn helper() -> i64 { 1 }\n"),
    ("broken.ves", b"fn main( -> i64 { 1 }\n"),
    // The loom fence: the keys a dependency-free script uses...
    (
        "fence.ves",
        b"//! ```loom\n//! edition = \"2026\"\n//! ```\nfn main() -> i64 { 5 }\n",
    ),
    (
        "fence_jit.ves",
        b"#!/usr/bin/env vesper\n//! ```loom\n//! [script]\n//! tier = \"jit\"\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_sandbox.ves",
        b"//! ```loom\n//! [script]\n//! tier = \"sandbox\"\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_ceiling.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Alloc\"]\n//! ```\nfn main() -> i64 { 8 }\n",
    ),
    (
        "fence_empty.ves",
        b"//! ```loom\n//! capability_ceiling = []\n//! forbid_unsafe_ffi = true\n//! [dependencies]\n//! ```\nfn main() -> i64 { 9 }\n",
    ),
    (
        "fence_crlf.ves",
        b"//! ```loom\r\n//! edition = \"2026\"\r\n//! ```\r\nfn main() -> i64 { 3 }\r\n",
    ),
    // ...its errors, and what it leaves to the reference launcher.
    (
        "fence_edition.ves",
        b"//! ```loom\n//! edition = \"2025\"\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_open.ves",
        b"//! ```loom\n//! edition = \"2026\"\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_twice.ves",
        b"//! ```loom\n//! ```\n//! ```loom\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_toml.ves",
        b"//! ```loom\n//! edition = \n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_unknown.ves",
        b"//! ```loom\n//! bogus = 1\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "fence_dependency.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/y\" = { path = \"y\" }\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    ("doc_late.ves", b"fn main() -> i64 { 6 }\n//! late\n"),
    ("doc_header.ves", b"//! plain header doc\nfn main() -> i64 { 4 }\n"),
    ("not_utf8.ves", b"fn main() -> i64 { 6 }\n// \xff\n"),
    ("lock.ves", b"fn main() -> i64 { 2 }\n"),
    ("lock.ves.lock", b"x"),
    // Path dependencies: a chain of two libraries, one with a
    // capability ceiling, and scripts that use them.
    (
        "deps/lib1/Loom.toml",
        b"[package]\nname = \"@x/one\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[dependencies]\n\"@x/two\" = { version = \"0.1.0\", path = \"../lib2\" }\n",
    ),
    (
        "deps/lib1/src/lib.ves",
        b"use @x/two::{two};\npub fn one() -> i64 { two() }\n",
    ),
    (
        "deps/lib2/Loom.toml",
        b"[package]\nname = \"@x/two\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    ),
    ("deps/lib2/src/lib.ves", b"pub fn two() -> i64 { 42 }\n"),
    (
        "deps/ceil/Loom.toml",
        b"[package]\nname = \"@x/ceil\"\nversion = \"0.1.0\"\nedition = \"2026\"\ncapability_ceiling = [\"Alloc\"]\n",
    ),
    ("deps/ceil/src/lib.ves", b"pub fn c() -> i64 { 1 }\n"),
    (
        "dep1.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "dep_unused.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/two\" = { version = \"0.1.0\", path = \"deps/lib2\" }\n//! ```\nfn main() -> i64 { 4 }\n",
    ),
    (
        "sub/dep_sub.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/two\" = { version = \"^0.1\", path = \"../deps/lib2\" }\n//! ```\nuse @x/two::{two};\nfn main() -> i64 { two() }\n",
    ),
    (
        "dep_ceil.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/ceil\" = { version = \"0.1.0\", path = \"deps/ceil\" }\n//! ```\nuse @x/ceil::{c};\nfn main() -> i64 { c() }\n",
    ),
    (
        "dep_missing.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/none\" = { version = \"0.1.0\", path = \"none\" }\n//! ```\nfn main() -> i64 { 1 }\n",
    ),
    (
        "dep_undeclared.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/two::{two};\nfn main() -> i64 { two() }\n",
    ),
    // Locks: inline and companion, by source digest (the
    // interface digest of a lock that `resolve --embed` writes is left to
    // the reference launcher).
    (
        "lock_nomif.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"inline\"\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "lock_src_bad.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"inline\"\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"b2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "lock_short.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"inline\"\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "lock_name.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"other.lock\"\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "comp.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "comp.ves.lock",
        b"[lock.\"@x/one\"]\nsource_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n\n[lock.\"@x/two\"]\nsource_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n",
    ),
    (
        "comp_bad.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "comp_bad.ves.lock",
        b"[lock.\"@x/one\"]\nsource_blake3 = \"b2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n\n[lock.\"@x/two\"]\nsource_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n",
    ),
    (
        "comp_both.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"comp_both.ves.lock\"\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "comp_both.ves.lock",
        b"[lock.\"@x/one\"]\nsource_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n\n[lock.\"@x/two\"]\nsource_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n",
    ),
    (
        "lock_embed.ves",
        b"//! ```loom\n//! [dependencies.\"@x/one\"]\n//! version = \"^0.1.0\"\n//! effects = []\n//! optional = false\n//! features = []\n//! path = \"deps/lib1\"\n//!\n//! [script]\n//! lock = \"inline\"\n//!\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! interface_mif = \"mif:blake3:1e098a0fd36497a2d94b8b6e526fd4c2ef8cb1e4501e6cf18b1ba18b7edb664b\"\n//!\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! interface_mif = \"mif:blake3:e36d0509380f51237296245342564117addfc4a13cf19eaf9b2211dde0b63680\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "deps/lib3/Loom.toml",
        b"[package]\nname = \"@x/rich\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    ),
    (
        "deps/lib3/src/lib.ves",
        b"use self::shapes::{area};\n\npub struct Point { pub x: i64, pub y: i64 }\npub enum Shape { Dot(Point), Box(Point, Point), Empty }\npub struct Pair[T] { pub left: T, pub right: T }\n\npub fn origin() -> Point { Point { x: 0, y: 0 } }\n\npub fn size(s: Shape) -> i64 {\n    match s {\n        Shape::Dot(_) => 1,\n        Shape::Box(a, b) => area(wrapping_sub(b.x, a.x), wrapping_sub(b.y, a.y)),\n        Shape::Empty => 0,\n    }\n}\n\npub fn clamp(v: i64, lo: i64, hi: i64) -> i64 {\n    if v < lo { lo } else if v > hi { hi } else { v }\n}\n\nfn hidden() -> i64 { 3 }\n",
    ),
    (
        "deps/lib3/src/shapes.ves",
        b"pub fn area(w: i64, h: i64) -> i64 { wrapping_mul(w, h) }\npub fn secret() -> i64 { 9 }\n",
    ),
    (
        "lock_rich.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/rich\" = { version = \"0.1.0\", path = \"lib3\" }\n//! [script]\n//! lock = \"inline\"\n//! [lock.\"@x/rich\"]\n//! source_blake3 = \"0759256bacf90aecd0a19e068e2f6c2685e808dd0493f8c838173ae0c143c96e\"\n//! interface_mif = \"mif:blake3:d0c43599f91cf6d3a5e7923dcd6a29bc59c7e85c4a71f752435131d73fc15a43\"\n//! ```\nuse @x/rich::{origin, Point, Shape, size, clamp};\nfn main() -> i64 { wrapping_add(size(Shape::Box(origin(), Point { x: 3, y: 4 })), clamp(100, 0, 30)) }\n",
    ),
    (
        "lock_mif_bad.ves",
        b"//! ```loom\n//! [dependencies.\"@x/one\"]\n//! version = \"^0.1.0\"\n//! effects = []\n//! optional = false\n//! features = []\n//! path = \"lib1\"\n//!\n//! [script]\n//! lock = \"inline\"\n//!\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! interface_mif = \"mif:blake3:1e088a0fd36497a2d94b8b6e526fd4c2ef8cb1e4501e6cf18b1ba18b7edb664b\"\n//!\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! interface_mif = \"mif:blake3:e36d0509380f51237296245342564117addfc4a13cf19eaf9b2211dde0b63680\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "lock_mif_bad2.ves",
        b"//! ```loom\n//! [dependencies.\"@x/one\"]\n//! version = \"^0.1.0\"\n//! effects = []\n//! optional = false\n//! features = []\n//! path = \"lib1\"\n//!\n//! [script]\n//! lock = \"inline\"\n//!\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! interface_mif = \"mif:blake3:1e098a0fd36497a2d94b8b6e526fd4c2ef8cb1e4501e6cf18b1ba18b7edb664b\"\n//!\n//! [lock.\"@x/two\"]\n//! source_blake3 = \"87e5e53979e11e329cec63f4ddb9a092bb2ada39e992e6c8f7a5fe1cf9354267\"\n//! interface_mif = \"mif:blake3:e36e0509380f51237296245342564117addfc4a13cf19eaf9b2211dde0b63680\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "lock_nodep.ves",
        b"//! ```loom\n//! [lock.\"@x/one\"]\n//! source_blake3 = \"a2e9cdc2ed91901d2b21cd52dcd409860550d1d78f78ea00df2f6d0300fa2d43\"\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "dep_effect.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/two\" = { version = \"0.1.0\", path = \"deps/lib2\" }\n//! ```\nuse @x/two::{two};\nfn main() -> i64 eff [Alloc] { two() }\n",
    ),
];
/// Launcher argument lists over `SCRIPT_FIXTURES`.
const SCRIPT_CASES: &[&[&str]] = &[
    &["seven.ves"],
    &["--aot", "seven.ves"],
    &["--jit", "seven.ves"],
    &["--sandbox", "seven.ves"],
    &["run", "seven.ves"],
    &["run", "--jit", "seven.ves"],
    &["run", "--aot", "seven.ves"],
    &["run", "--sandbox", "seven.ves"],
    &["run", "--jit", "seven.ves", "--", "x", "y"],
    &["run", "--jit", "--fuel", "5", "seven.ves"],
    &["run", "--jit", "--allow-read", "x", "seven.ves"],
    &["run", "--jit", "--aot", "seven.ves"],
    &["run", "--help", "--jit", "seven.ves"],
    &["wide.ves"],
    &["shebang.ves"],
    &["run", "shebang.ves"],
    &["unit.ves"],
    &["takes.ves"],
    &["nomain.ves"],
    &["broken.ves"],
    &["absent.ves"],
    &["run", "absent.ves"],
    &["--jit"],
    &["fence.ves"],
    &["fence_jit.ves"],
    &["run", "fence_jit.ves"],
    &["--aot", "fence_jit.ves"],
    &["run", "--aot", "--fuel", "3", "fence_jit.ves"],
    &["fence_sandbox.ves"],
    &["fence_ceiling.ves"],
    &[
        "run",
        "--jit",
        "--capability-ceiling",
        "Alloc",
        "fence_ceiling.ves",
    ],
    &["fence_empty.ves"],
    &[
        "run",
        "--jit",
        "--capability-ceiling",
        "Alloc",
        "fence_empty.ves",
    ],
    &["fence_crlf.ves"],
    &["fence_edition.ves"],
    &["fence_open.ves"],
    &["fence_twice.ves"],
    &["fence_toml.ves"],
    &["fence_unknown.ves"],
    &["fence_dependency.ves"],
    &["doc_late.ves"],
    &["doc_header.ves"],
    &["not_utf8.ves"],
    &["lock.ves"],
    &["run", "--locked", "seven.ves"],
    &["dep1.ves"],
    &["run", "--jit", "dep1.ves"],
    &["--aot", "dep1.ves"],
    &["--jit", "dep1.ves"],
    &["run", "dep1.ves", "--", "x"],
    &["run", "--locked", "dep1.ves"],
    &["dep_unused.ves"],
    &["sub/dep_sub.ves"],
    &["dep_ceil.ves"],
    &["dep_missing.ves"],
    &["dep_undeclared.ves"],
    &["run", "--locked", "dep_undeclared.ves"],
    &["dep_effect.ves"],
    &["lock_nomif.ves"],
    &["lock_src_bad.ves"],
    &["lock_short.ves"],
    &["lock_name.ves"],
    &["comp.ves"],
    &["comp_bad.ves"],
    &["comp_both.ves"],
    &["lock_embed.ves"],
    &["lock_rich.ves"],
    &["lock_mif_bad.ves"],
    &["lock_mif_bad2.ves"],
    &["run", "--locked", "lock_rich.ves"],
    &["lock_nodep.ves"],
    &["run", "--locked", "comp.ves"],
    &["run", "--locked", "lock_nomif.ves"],
    &["run", "--locked", "lock_short.ves"],
    &["run", "--locked", "dep_unused.ves"],
];

/// Sources for `vesper jit FILE`: `main` values of each kind, an entry
/// that takes arguments, a missing entry, a named entry, and a fault.
const JIT_FIXTURES: &[(&str, &[u8])] = &[
    ("jit_seven.ves", b"fn main() -> i64 { 7 }\n"),
    ("jit_wide.ves", b"fn main() -> i64 { 300 }\n"),
    ("jit_unit.ves", b"fn main() -> () { }\n"),
    ("jit_bool.ves", b"fn main() -> bool { true }\n"),
    ("jit_takes.ves", b"fn main(x: i64) -> i64 { x }\n"),
    ("jit_nomain.ves", b"fn helper() -> i64 { 1 }\n"),
    (
        "jit_entry.ves",
        b"fn other() -> i64 { 11 }\nfn main() -> i64 { 1 }\n",
    ),
    ("jit_div.ves", b"fn main() -> i64 { 1 / 0 }\n"),
    ("jit_broken.ves", b"fn main( -> i64 { 1 }\n"),
];
/// `vesper jit` argument lists over `JIT_FIXTURES`.
const JIT_CASES: &[&[&str]] = &[
    &["jit", "jit_seven.ves"],
    &["jit", "jit_wide.ves"],
    &["jit", "jit_unit.ves"],
    &["jit", "jit_bool.ves"],
    &["jit", "jit_takes.ves"],
    &["jit", "jit_nomain.ves"],
    &["jit", "jit_div.ves"],
    &["jit", "jit_broken.ves"],
    &["jit", "--entry", "other", "jit_entry.ves"],
    &["jit", "--fuel", "5", "jit_seven.ves"],
    &["jit", "--no-opt", "jit_seven.ves"],
    &["jit", "jit_absent.ves"],
    &["jit", "jit_seven.ves", "jit_wide.ves"],
    &["jit"],
];
/// `vesper jit SOURCE.ves`: the native Stage 2 `vesper` runs a
/// source file on the evaluator and prints the value as the reference compiler's
/// JIT does, with its entry errors. SH7 must answer every case.
fn check_jit_source(exe: &Path, compiler: &Path, scratch: &Path) {
    let dir = scratch.join("jit-source");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in JIT_FIXTURES {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let mut compared = 0;
    for case in JIT_CASES {
        let ours = run(Command::new(exe).args(*case).current_dir(&dir)).unwrap();
        if observation::declined(&ours, observation::SCRIPT) {
            continue;
        }
        let theirs = run(Command::new(compiler).args(*case).current_dir(&dir)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {case:?} answers differently: {error}"));
        compared += 1;
    }
    observation::count(observation::JIT, compared, JIT_CASES.len());
}

/// Scripts for `vesper resolve --embed`, run over the dependency
/// packages of `SCRIPT_FIXTURES`: the fence the reference launcher writes, byte
/// for byte, for line endings, shebangs, doc headers, and dependency forms.
const EMBED_FIXTURES: &[(&str, &[u8])] = &[
    ("e_plain.ves", b"fn main() -> i64 { 7 }\n"),
    (
        "e_shebang.ves",
        b"#!/usr/bin/env vesper\n// hi\nfn main() -> i64 { 7 }\n",
    ),
    ("e_doc.ves", b"//! A doc.\n\nfn main() -> i64 { 7 }\n"),
    ("e_crlf.ves", b"fn main() -> i64 { 7 }\r\n"),
    ("e_bom.ves", b"\xef\xbb\xbffn main() -> i64 { 7 }\n"),
    ("e_nonl.ves", b"//! A doc.\nfn main() -> i64 { 7 }\n"),
    (
        "e_empty_ceiling.ves",
        b"//! ```loom\n//! capability_ceiling = []\n//! forbid_unsafe_ffi = true\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "e_single_ceiling.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Fail\"]\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "e_restricted_ceiling.ves",
        b"//! ```loom\r\n//! capability_ceiling = [\"Ffi[StdFs]\", \"Fail\", \"Alloc\", \"Fail\"]\r\n//! forbid_unsafe_ffi = false\r\n//! ```\r\nfn main() -> i64 { 7 }\r\n",
    ),
    (
        "e_ceiling_deps.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Alloc\"]\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "e_edition.ves",
        b"//! ```loom\n//! edition = \"2026\"\n//! # comment\n//! [script]\n//! tier = \"jit\"\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "e_aot.ves",
        b"#!/usr/bin/env vesper\n//! ```loom\n//! [script]\n//! tier = \"aot\"\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "e_dep.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\n//! [script]\n//! lock = \"inline\"\n//! ```\nuse @x/one::{one};\nfn main() -> i64 { one() }\n",
    ),
    (
        "e_dep_crlf.ves",
        b"//! ```loom\r\n//! [dependencies]\r\n//! \"@x/one\" = { version = \"0.1.0\", path = \"deps/lib1\" }\r\n//! ```\r\nuse @x/one::{one};\r\nfn main() -> i64 { one() }\r\n",
    ),
    (
        "e_rich.ves",
        b"//! Rich.\n//! ```loom\n//! [dependencies]\n//! \"@x/rich\" = { version = \"~0.1\", path = \"deps/lib3\" }\n//! \"@x/one\" = { version = \"=0.1.0\", path = \"deps/lib1\" }\n//! ```\nuse @x/rich::{origin, Point, Shape, size, clamp};\nuse @x/one::{one};\nfn main() -> i64 { wrapping_add(wrapping_add(size(Shape::Box(origin(), Point { x: 3, y: 4 })), clamp(100, 0, 30)), one()) }\n",
    ),
];
/// `vesper resolve --embed SCRIPT.ves`: the native Stage 2 `vesper`
/// rewrites each script as the reference compiler does (a decline is skipped).
fn check_embed(exe: &Path, compiler: &Path, scratch: &Path) {
    let make = |name: &str| {
        let dir = scratch.join(name);
        for (file, text) in SCRIPT_FIXTURES.iter().chain(EMBED_FIXTURES) {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    };
    let (ours_dir, theirs_dir) = (make("embed-ours"), make("embed-theirs"));
    let mut compared = 0;
    for (name, _) in EMBED_FIXTURES {
        for round in 0..2 {
            let args = ["resolve", "--embed", name];
            let ours = run(Command::new(exe).args(args).current_dir(&ours_dir)).unwrap();
            if observation::declined(&ours, observation::SCRIPT) {
                // The default fence of a script with none carries a ceiling,
                // which a second pass declines.
                break;
            }
            let theirs = run(Command::new(compiler).args(args).current_dir(&theirs_dir)).unwrap();
            observation::answers(observation::COMPARE, &ours, &theirs).unwrap_or_else(|error| {
                panic!("vesper resolve --embed {name} (round {round}) answers differently: {error}")
            });
            observation::contents(
                observation::EMBED,
                &std::fs::read(ours_dir.join(name)).unwrap(),
                &std::fs::read(theirs_dir.join(name)).unwrap(),
            );
            if round == 0 {
                compared += 1;
            }
        }
    }
    for args in [
        &["resolve", "--embed"][..],
        &["resolve", "--embed", "missing.ves"],
        &["resolve", "--embed", "e_plain.ves", "extra"],
    ] {
        let ours = run(Command::new(exe).args(args).current_dir(&ours_dir)).unwrap();
        if observation::declined(&ours, observation::SCRIPT) {
            continue;
        }
        let theirs = run(Command::new(compiler).args(args).current_dir(&theirs_dir)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {args:?} answers differently: {error}"));
    }
    observation::count(observation::EMBED, compared, EMBED_FIXTURES.len());
}

/// `vesper [--aot|--jit|--sandbox] SCRIPT.ves` and `run|jit` of a script: the
/// native Stage 2 `vesper` answers as the reference compiler does. Some of the
/// inputs select the sandbox through the manifest alone.
fn check_script(exe: &Path, compiler: &Path, scratch: &Path) {
    let dir = scratch.join("script");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in SCRIPT_FIXTURES {
        let file = dir.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let path = sandbox_path(scratch);
    let mut compared = 0;
    for case in SCRIPT_CASES {
        let invoke = |program: &Path| {
            let mut command = Command::new(program);
            if let Some(path) = &path {
                command.env("PATH", path);
            }
            run(command.args(*case).current_dir(&dir)).unwrap()
        };
        let ours = invoke(exe);
        if observation::declined(&ours, observation::SCRIPT) {
            continue;
        }
        let theirs = invoke(compiler);
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {case:?} answers differently: {error}"));
        compared += 1;
    }
    observation::count(observation::SCRIPT, compared, SCRIPT_CASES.len());
}

/// Scripts of `check_std_script`: standard scripting imports,
/// which the Stage 2 `vesper` builds natively and runs.
const STD_SCRIPT_FIXTURES: &[(&str, &[u8])] = &[
    (
        "hello.ves",
        b"use @vesper-std/fs::{IoError, write_stdout};\nuse @vesper-std/env::{arg_count};\n\nfn main() -> i64 eff [Ffi[StdFs], Ffi[StdEnv]] {\n    handle Fail[IoError] in {\n        write_stdout(\"hello from a script\\n\".as_bytes());\n        wrapping_i64(wrapping_add(arg_count(), 40))\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
    (
        "args.ves",
        b"use @vesper-std/fs::{IoError, write_stdout};\nuse @vesper-std/env::{arg_bytes, arg_count};\n\nfn main() -> i64 eff [Ffi[StdFs], Ffi[StdEnv]] {\n    handle Fail[IoError] in {\n        let mut i: u64 = 0;\n        loop {\n            if i >= arg_count() {\n                break;\n            }\n            match arg_bytes(i) {\n                Option::Some(a) => {\n                    write_stdout(a.as_slice());\n                    write_stdout(\"\\n\".as_bytes());\n                },\n                Option::None => {},\n            }\n            i = wrapping_add(i, 1);\n        }\n        wrapping_i64(arg_count())\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
    (
        "exit7.ves",
        b"use @vesper-std/process::{exit};\n\nfn main() -> i64 eff [Ffi[StdProcess]] {\n    exit(7);\n    0\n}\n",
    ),
    (
        "bad.ves",
        b"use @vesper-std/fs::{write_stdout};\n\nfn main() -> i64 {\n    nope\n}\n",
    ),
    (
        "fence_fs.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"]\n//! [dependencies]\n//! \"@vesper-std/fs\" = { version = \"^0.1\", effects = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"] }\n//! ```\nuse @vesper-std/fs::{IoError, write_stdout};\nfn main() -> i64 eff [Ffi[StdFs]] { handle Fail[IoError] in { write_stdout(\"x\\n\".as_bytes()); 3 } with { return v => v, raise(_e, _) => 1, } }\n",
    ),
    (
        "fence_forbid.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"]\n//! forbid_unsafe_ffi = false\n//! [dependencies]\n//! \"@vesper-std/fs\" = { version = \"^0.1\", effects = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"] }\n//! ```\nuse @vesper-std/fs::{IoError, write_stdout};\nfn main() -> i64 eff [Ffi[StdFs]] { handle Fail[IoError] in { write_stdout(\"x\\n\".as_bytes()); 3 } with { return v => v, raise(_e, _) => 1, } }\n",
    ),
    (
        "fence_env.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Alloc\", \"Ffi[StdEnv]\", \"Ffi[StdFs]\"]\n//! [dependencies]\n//! \"@vesper-std/env\" = { version = \"^0.1\", effects = [\"Fail\", \"Alloc\", \"Ffi[StdEnv]\", \"Ffi[StdFs]\"] }\n//! ```\nuse @vesper-std/env::{arg_count};\nfn main() -> i64 eff [Ffi[StdEnv]] { wrapping_i64(arg_count()) }\n",
    ),
    (
        "fence_short.ves",
        b"//! ```loom\n//! [dependencies]\n//! \"@vesper-std/fs\" = { version = \"^0.1\", effects = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"] }\n//! ```\nuse @vesper-std/fs::{IoError, write_stdout};\nfn main() -> i64 eff [Ffi[StdFs]] { handle Fail[IoError] in { write_stdout(\"x\\n\".as_bytes()); 3 } with { return v => v, raise(_e, _) => 1, } }\n",
    ),
    (
        "fence_nocap.ves",
        b"//! ```loom\n//! capability_ceiling = [\"Fail\", \"Alloc\"]\n//! [dependencies]\n//! \"@vesper-std/fs\" = { version = \"^0.1\", effects = [\"Fail\", \"Alloc\", \"Ffi[StdFs]\"] }\n//! ```\nuse @vesper-std/fs::{IoError, write_stdout};\nfn main() -> i64 eff [Ffi[StdFs]] { handle Fail[IoError] in { write_stdout(\"x\\n\".as_bytes()); 3 } with { return v => v, raise(_e, _) => 1, } }\n",
    ),
    (
        "cmd_basic.ves",
        b"use @vesper-std/fs::{IoError, write_stdout};\nuse @vesper-std/process::{output, success};\n\nfn main() -> i64 eff [Ffi[StdProcess], Ffi[StdFs]] {\n    handle Fail[IoError] in {\n        let result = output(cmd\"/usr/bin/printf '%s|%s' hello 'two words'\");\n        write_stdout(result.stdout.as_slice());\n        if success(result.status) { 0 } else { 3 }\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
    (
        "cmd_args.ves",
        b"use @vesper-std/fs::{IoError, write_stdout};\nuse @vesper-std/process::{output};\nuse @vesper-std/script::{OsStr, os_text};\n\nfn main() -> i64 eff [Ffi[StdProcess], Ffi[StdFs]] {\n    handle Fail[IoError] in {\n        let value = \";two words|\";\n        let count: i64 = 7;\n        let mut more = ChunkSeq::new[OsStr]();\n        more.push(os_text(in \"one two\"));\n        more.push(os_text(in \"three\"));\n        let result = output(cmd\"/usr/bin/printf '<%s>' {value} --label={value} *{more.as_slice()} '' {{tag}} {count}\");\n        write_stdout(result.stdout.as_slice());\n        0\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
    (
        "cmd_fail.ves",
        b"#!/usr/bin/env vesper\n//! A script whose command fails.\nuse @vesper-std/fs::IoError;\nuse @vesper-std/process::{output, success};\n\nfn main() -> i64 eff [Ffi[StdProcess]] {\n    handle Fail[IoError] in {\n        let result = output(cmd\"/usr/bin/false\");\n        if success(result.status) { 0 } else { 5 }\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
    (
        "cmd_empty.ves",
        b"use @vesper-std/process::{output};\n\nfn main() -> i64 eff [Ffi[StdProcess]] {\n    let _c = cmd\"\";\n    0\n}\n",
    ),
    (
        "cmd_pipe.ves",
        b"use @vesper-std/fs::{IoError, write_stdout};\nuse @vesper-std/process::{pipeline, run_checked};\n\nfn main() -> i64 eff [Ffi[StdProcess], Ffi[StdFs]] {\n    handle Fail[IoError] in {\n        let both = cmd\"/usr/bin/printf abc\" | cmd\"/usr/bin/wc -c\";\n        match run_checked(sink both) {\n            Result::Ok(result) => { write_stdout(result.stdout.as_slice()); 0 },\n            Result::Err(_e) => 2,\n        }\n    } with {\n        return v => v,\n        raise(_e, _) => 1,\n    }\n}\n",
    ),
];

/// Launcher argument lists over `STD_SCRIPT_FIXTURES`.
const STD_SCRIPT_CASES: &[&[&str]] = &[
    &["hello.ves"],
    &["hello.ves", "a", "b"],
    &["--aot", "hello.ves", "q"],
    &["run", "hello.ves", "--", "x"],
    &["run", "--aot", "args.ves", "--", "p", "q r"],
    &["args.ves", "x", "y z"],
    &["args.ves"],
    &["exit7.ves"],
    &["bad.ves"],
    &["run", "--locked", "hello.ves"],
    &["fence_fs.ves"],
    &["fence_forbid.ves", "a"],
    &["fence_env.ves", "a", "b"],
    &["run", "fence_fs.ves", "--", "z"],
    &["fence_short.ves"],
    &["fence_nocap.ves"],
    &["cmd_basic.ves"],
    &["cmd_args.ves"],
    &["--aot", "cmd_args.ves"],
    &["cmd_fail.ves"],
    &["cmd_empty.ves"],
    &["cmd_pipe.ves"],
];
/// Scripts that import the standard scripting libraries: the native
/// Stage 2 `vesper` builds and runs them with the script's path as its
/// program name, as the reference compiler's default tier does.
fn check_std_script(exe: &Path, compiler: &Path, scratch: &Path) {
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/vesper-std");
    if !std_dir.join("fs/Loom.toml").is_file() {
        assert_ne!(
            Backend::from_environment().unwrap(),
            Backend::Sh7,
            "missing vesper-std"
        );
        eprintln!("skipped the standard-import scripts: no packages/vesper-std");
        return;
    }
    let dir = scratch.join("std-script");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in STD_SCRIPT_FIXTURES {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let cache = scratch.join("std-script-cache");
    let mut compared = 0;
    for case in STD_SCRIPT_CASES {
        let mut ours = Command::new(exe);
        ours.args(*case).current_dir(&dir);
        let mut theirs = Command::new(compiler);
        theirs.args(*case).current_dir(&dir);
        for command in [&mut ours, &mut theirs] {
            command
                .env("VESPER_STD_PATH", &std_dir)
                .env("VESPER_SCRIPT_CACHE", &cache);
        }
        let ours = run(&mut ours).unwrap();
        if observation::declined(&ours, observation::SCRIPT) {
            continue;
        }
        let theirs = run(&mut theirs).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {case:?} answers differently: {error}"));
        compared += 1;
    }
    observation::count(observation::STD, compared, STD_SCRIPT_CASES.len());
}

/// The Rust Wasmtime host the sandbox tier runs scripts with (the Rust shim
/// `vesper-script-sandbox` of crates/vesper-loom-sandbox).
const SANDBOX_HOST_ENV: &str = "VESPER_SCRIPT_SANDBOX_HOST";

/// Pure scripts of `check_sandbox_script`.
const SANDBOX_FIXTURES: &[(&str, &[u8])] = &[
    ("sb_seven.ves", b"fn main() -> i64 { 5 }\n"),
    ("sb_unit.ves", b"fn main() {}\n"),
    ("sb_big.ves", b"fn main() -> i64 { 300 }\n"),
    ("sb_neg.ves", b"fn main() -> i64 { 0 - 1 }\n"),
    (
        "sb_shebang.ves",
        b"#!/usr/bin/env vesper\nfn main() -> i64 { 9 }\n",
    ),
    ("sb_badmain.ves", b"fn main(x: i64) -> i64 { x }\n"),
    ("sb_nomain.ves", b"fn other() -> i64 { 1 }\n"),
    ("sb_bad.ves", b"fn main() -> i64 { nope }\n"),
    (
        "sb_fed.ves",
        b"//! ```loom\n//! edition = \"2026\"\n//! ```\nfn main() -> i64 { 5 }\n",
    ),
    (
        "sb_fts.ves",
        b"#!/usr/bin/env vesper\n//! ```loom\n//! [script]\n//! tier = \"sandbox\"\n//! ```\nfn main() -> i64 { 6 }\n",
    ),
    (
        "sb_fempty.ves",
        b"//! ```loom\n//! capability_ceiling = []\n//! forbid_unsafe_ffi = true\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
    (
        "sb_fbad.ves",
        b"//! ```loom\n//! edition = \"2099\"\n//! ```\nfn main() -> i64 { 7 }\n",
    ),
];

/// Launcher argument lists over `SANDBOX_FIXTURES`, and whether agent mode
/// is on.
const SANDBOX_CASES: &[(&[&str], bool)] = &[
    (&["--sandbox", "sb_seven.ves"], false),
    (&["--sandbox", "sb_seven.ves", "a", "b"], false),
    (&["run", "--sandbox", "sb_seven.ves"], false),
    (&["run", "--sandbox", "sb_big.ves", "--", "x"], false),
    (&["--sandbox", "sb_unit.ves"], false),
    (&["--sandbox", "sb_neg.ves"], false),
    (&["--sandbox", "sb_shebang.ves"], false),
    (
        &["run", "--sandbox", "--fuel", "100000000", "sb_seven.ves"],
        false,
    ),
    (
        &[
            "run",
            "--sandbox",
            "--allow-read",
            "/tmp",
            "--allow-write=/tmp",
            "--allow-env",
            "HOME",
            "sb_seven.ves",
        ],
        false,
    ),
    (&["jit", "--sandbox", "sb_seven.ves"], false),
    (&["--sandbox", "sb_badmain.ves"], false),
    (&["--sandbox", "sb_nomain.ves"], false),
    (&["--sandbox", "sb_bad.ves"], false),
    (&["sb_seven.ves"], true),
    (&["run", "sb_big.ves", "--", "x"], true),
    (&["--aot", "sb_seven.ves"], true),
    (&["--jit", "sb_seven.ves"], true),
    (&["run", "--allow-env", "HOME", "sb_seven.ves"], true),
    (&["--sandbox", "sb_fed.ves"], false),
    (&["sb_fts.ves"], false),
    (&["--sandbox", "sb_fempty.ves"], false),
    (&["--sandbox", "sb_fbad.ves"], false),
    (&["run", "--sandbox", "--locked", "sb_fed.ves"], false),
    (&["sb_fed.ves"], true),
];
/// Install the same host for both compilers, including the ordinary launcher
/// tests. The host is found beside the compiler or on PATH under its own name.
fn sandbox_path(scratch: &Path) -> Option<std::ffi::OsString> {
    let Some(host) = env_path(SANDBOX_HOST_ENV) else {
        assert_ne!(
            Backend::from_environment().unwrap(),
            Backend::Sh7,
            "missing {SANDBOX_HOST_ENV}"
        );
        return None;
    };
    let bin = scratch.join("sandbox-bin");
    if !bin.exists() {
        std::fs::create_dir(&bin).unwrap();
        std::fs::copy(&host, bin.join("vesper-script-sandbox")).unwrap();
    }
    Some(
        std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
            &std::env::var_os("PATH").unwrap_or_default(),
        )))
        .unwrap(),
    )
}

/// The sandbox tier and agent mode. Run the same component host as the reference.
fn check_sandbox_script(exe: &Path, compiler: &Path, scratch: &Path) {
    let Some(path) = sandbox_path(scratch) else {
        eprintln!("skipped the sandbox scripts: set {SANDBOX_HOST_ENV}");
        return;
    };
    let dir = scratch.join("sandbox-script");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in SANDBOX_FIXTURES {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let cache = scratch.join("sandbox-script-cache");
    let mut compared = 0;
    for (case, agent) in SANDBOX_CASES {
        let command = |binary: &Path| {
            let mut command = Command::new(binary);
            command
                .args(*case)
                .current_dir(&dir)
                .env("PATH", &path)
                .env("VESPER_SCRIPT_CACHE", &cache)
                .env_remove("VESPER_AGENT_MODE");
            if *agent {
                command.env("VESPER_AGENT_MODE", "1");
            }
            command
        };
        let ours = run(&mut command(exe)).unwrap();
        if observation::declined(&ours, observation::SCRIPT) {
            continue;
        }
        let theirs = run(&mut command(compiler)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs).unwrap_or_else(|error| {
            panic!("vesper {case:?} (agent mode {agent}) answers differently: {error}")
        });
        compared += 1;
    }
    observation::count(observation::SANDBOX, compared, SANDBOX_CASES.len());
}

const SIM_HOST_LOAD: &str = r#"{"load":{"source":"linear effect Net { fn fill(inout slot: u64) -> bool; }\nfn main() -> u64 eff [Net] { let mut slot: u64 = 1; let ok = Net::fill(inout slot); if ok { slot } else { 0 } }"}}
"#;

/// A complete external operation, including a write to an inout argument
/// and a resume after drop. Sim sessions request both optimization modes.
fn sim_host_session(optimize: bool) -> String {
    let mut stream = String::from(SIM_HOST_LOAD);
    writeln!(stream, r#"{{"begin":{{"machine":3,"entry":"main","arguments":[],"fuel":100000,"optimize":{optimize}}}}}"#).unwrap();
    stream.push_str(
        r#"{"write":{"machine":3,"index":0,"value":{"u":[41,64]}}}
{"resume":{"machine":3,"value":{"b":true}}}
{"drop":{"machine":3}}
{"resume":{"machine":3,"value":{"b":true}}}
"#,
    );
    stream
}

/// The request streams `vesper sim-host` serves in `check_sim_host`: a
/// program, the protocol's errors, malformed lines and framing.
const SIM_HOST_STREAMS: &[&str] = &[
    SIM_HOST_LOAD,
    "{\"load\":{\"source\":\"fn main() -> u64 { nope }\"}}\n{\"load\":{\"source\":\"fn main() -> u64 { 7 }\"}}\n",
    "{\"load\":{\"source\":\"fn main( {\"}}\n",
    "{\"begin\":{\"machine\":1,\"entry\":\"main\",\"arguments\":[]}}\n{\"zz\":1}\n[]\n{}\n",
    "\n  \n{\"drop\":{\"machine\":1}}\r\n{\"write\":{\"machine\":1,\"index\":0,\"value\":{\"u\":[1,64]}}}\r\n",
    "{\"resume\":{\"machine\":1,\"value\":{\"d\":[\"T\",\"C\",{},true]}}}\n{\"resume\":{\"machine\":1,\"value\":{\"q\":1}}}",
    "{\"zz\":1}\nnot json\n{\"zz\":2}\n",
    "",
];

/// Runs `command` with `stream` on its standard input.
fn run_with_input(command: &mut Command, stream: &str) -> Result<std::process::Output, String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{command:?}: {e}"))?;
    let mut input = child.stdin.take().ok_or("no standard input")?;
    input
        .write_all(stream.as_bytes())
        .map_err(|e| format!("{command:?}: {e}"))?;
    drop(input);
    child
        .wait_with_output()
        .map_err(|e| format!("{command:?}: {e}"))
}

/// `vesper sim-host`: the native Stage 2 `vesper` reads its
/// requests from standard input and must answer every stream like the reference.
fn check_sim_host(exe: &Path, compiler: &Path) {
    let mut compared = 0;
    let sessions = [sim_host_session(true), sim_host_session(false)];
    for stream in SIM_HOST_STREAMS
        .iter()
        .copied()
        .chain(sessions.iter().map(String::as_str))
    {
        let ours = run_with_input(Command::new(exe).arg("sim-host"), stream).unwrap();

        let theirs = run_with_input(Command::new(compiler).arg("sim-host"), stream).unwrap();

        observation::answers(observation::SIM, &ours, &theirs).unwrap_or_else(|error| {
            panic!("vesper sim-host answers {stream:?} differently: {error}")
        });
        compared += 1;
    }
    observation::count(
        observation::SIM,
        compared,
        SIM_HOST_STREAMS.len() + sessions.len(),
    );
    eprintln!("sim-host matched {compared} request streams");
}

#[test]
fn stage2_builds_the_rust_free_vesper() {
    let Some((builder, compiler)) = qualification_inputs() else {
        return;
    };
    let wasmtime = stage2::builder_host().unwrap();
    let sh7 = Backend::from_environment().unwrap() == Backend::Sh7;
    let root = crate_dir();
    let package = root.join(if sh7 { SH7_CLI_PACKAGE } else { CLI_PACKAGE });
    let package = std::fs::canonicalize(&package)
        .unwrap_or_else(|e| panic!("cannot find CLI sources {}: {e}", package.display()));
    let scratch_dir = tempfile::Builder::new()
        .prefix("vesper-stage2-cli-")
        .tempdir()
        .unwrap();
    let scratch = scratch_dir.path();
    // On this compiler-sized graph, a Windows-specific function set fills
    // the checker's retained-row slab during trait planning. A bad rollover
    // would corrupt an earlier generic caller and trap before parking.
    let windows = scratch.join("windows-request");
    let windows_object = windows.join("vesper.o");
    let parked = stage2::park_executable_request(&stage2::ExeRequest {
        builder: &builder,
        wasmtime: &wasmtime,
        package: &package,
        target: "x86_64-pc-windows-msvc",
        object: &windows_object,
        scratch: &windows,
    })
    .expect("park the Windows CLI request");
    observation::verdict(
        "command_parked",
        &serde_json::to_vec(&serde_json::json!({
            "actual": parked.object,
            "expected": stage2::EXE_OBJECT_PARKED,
            "bytes": std::fs::metadata(&windows_object).unwrap().len(),
            "diagnostic": parked.error,
        }))
        .unwrap(),
    );
    // Release the large request before running the Linux object phases below.
    std::fs::remove_dir_all(windows).unwrap();
    let exe = scratch.join("vesper");
    stage2::build_shipped(&builder, &wasmtime, &package, TRIPLE, &exe, scratch)
        .unwrap_or_else(|e| panic!("the Rust-free vesper build failed: {e}"));
    for args in CLI_ANSWERS {
        let ours = run(Command::new(&exe).args(*args)).unwrap();
        let theirs = run(Command::new(&compiler).args(*args)).unwrap();
        observation::answers(observation::COMPARE, &ours, &theirs)
            .unwrap_or_else(|error| panic!("vesper {args:?} answers differently: {error}"));
    }
    check_script(&exe, &compiler, scratch);
    check_embed(&exe, &compiler, scratch);
    check_std_script(&exe, &compiler, scratch);
    check_sandbox_script(&exe, &compiler, scratch);
    check_jit_source(&exe, &compiler, scratch);
    package_jit::check(&exe, &compiler);
    let hello = fixtures().join("hello");
    for command in ["check", "run", "jit"] {
        let ours = run(Command::new(&exe).arg(command).arg(&hello)).unwrap();
        let theirs = run(Command::new(&compiler).arg(command).arg(&hello)).unwrap();

        observation::answers(observation::SUCCESS, &ours, &theirs).unwrap_or_else(|error| {
            panic!("vesper {command} answers differently for the hello package: {error}")
        });
    }
    check_ebpf_load(&exe, &compiler, scratch);
    check_verify_extract(&exe, &compiler, scratch);
    check_sim_host(&exe, &compiler);
    let input = scratch.join("usage-mode.ves");
    let source = "fn id[T: mod copy](value: T) -> T { value }\n";
    std::fs::write(&input, source).unwrap();
    let migrate = |binary: &Path, path: &Path, write: bool| {
        let mut command = Command::new(binary);
        command.args(["migrate", "--usage-modes"]).arg(path);
        if write {
            command.arg("--write");
        }
        run(&mut command).unwrap()
    };
    let ours = migrate(&exe, &input, false);
    let theirs = migrate(&compiler, &input, false);
    observation::answers(observation::SUCCESS, &ours, &theirs).unwrap();
    observation::contents(
        "preview",
        &std::fs::read(&input).unwrap(),
        source.as_bytes(),
    );
    let candidate = theirs.stdout;
    let oracle_input = scratch.join("usage-mode-oracle.ves");
    std::fs::write(&oracle_input, source).unwrap();
    #[cfg(unix)]
    const SOURCE_MODE: u32 = 0o640;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&input, std::fs::Permissions::from_mode(SOURCE_MODE)).unwrap();
    }
    let ours = migrate(&exe, &input, true);
    let theirs = migrate(&compiler, &oracle_input, true);
    observation::answers(observation::SUCCESS, &ours, &theirs).unwrap();
    observation::contents("migration", &std::fs::read(&input).unwrap(), &candidate);
    observation::contents(
        "oracle",
        &std::fs::read(&input).unwrap(),
        &std::fs::read(oracle_input).unwrap(),
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        const PERMISSIONS: u32 = 0o777;
        observation::verdict(
            "command_permissions",
            &serde_json::to_vec(&serde_json::json!({
                "actual": std::fs::metadata(&input).unwrap().permissions().mode() & PERMISSIONS,
                "expected": SOURCE_MODE,
            }))
            .unwrap(),
        );
    }
    // Publish only after all behavioral comparisons pass. The port ABI
    // tests must exercise this exact executable as well as the reference.
    if sh7 && std::env::var_os(EXPORT_SH7).is_some() {
        let output = root.join(SH7_CLI_OUTPUT);
        let staged = output.with_extension("pending");
        std::fs::copy(&exe, &staged).unwrap();
        std::fs::rename(staged, output).unwrap();
    }
    println!("flip-gate differential differences=0 cases=1");
}

/// The Stage 2 `vesper` built for wasm32-wasip2. SH7 requires the raw
/// component without Cranelift, independently of the native CLI.
const STAGE2_CLI_ENV: &str = "VESPER_STAGE2_CLI";
/// Where the scratch directory is preopened in the guest.
const GUEST_ROOT: &str = "/w";

/// The fixture packages `rust_free_run_matches_reference` runs.
const RUN_FIXTURES: [&str; 3] = ["hello", "fib", "unit"];
/// Where the Stage 2 `vesper` writes the package of a single source file
/// (its `TMPDIR`), under the scratch directory, since only that is preopened.
const GUEST_TEMP: &str = "tmp";
/// `vesper build`'s object beside the executable (`with_extension`).
const OBJECT_EXTENSION: &str = "vesper.o";
/// A capability verifier the reference CLI runs (`Realtime`). The Stage 2
/// `vesper build` reports a diagnostic and leaves no object.
const DECLINED: &str = "declined_realtime";
/// `.vsys` fixtures whose object the Stage 2 `vesper build` writes: the
/// link plan is the host's, so `build` ends at the missing process (a
/// native linker, or the compiler for a package's C objects).
const VSYS_FIXTURES: &[(&str, &str)] = &[
    ("vsys_argc", observation::FOREIGN),
    ("vsys_blake3", observation::ASSEMBLE),
    ("vsys_stdout", observation::FOREIGN),
];
/// `build` arguments both `vesper`s refuse before reading any file, with
/// the same message and status.
const BUILD_ARGUMENT_ERRORS: &[&[&str]] = &[
    &["build"],
    &["build", "--bogus"],
    &["build", "-o"],
    &["build", "a", "b"],
    &["build", "--target"],
    &["build", "--emit", "ir", "--tee"],
];

/// `vesper <args>` from the Stage 2 `vesper` under wasmtime, with
/// `scratch` preopened as [`GUEST_ROOT`].
fn stage2_cli(
    wasmtime: &Path,
    cli: &Path,
    scratch: &Path,
    args: &[&str],
) -> Result<std::process::Output, String> {
    run(Command::new(wasmtime)
        .arg("run")
        .arg("--dir")
        .arg(format!("{}::{GUEST_ROOT}", scratch.display()))
        .arg("--env")
        .arg(format!("TMPDIR={GUEST_ROOT}/{GUEST_TEMP}"))
        .args(["--env", "VESPER_BUILD_UI=simple"])
        .args(["--argv0", "vesper"])
        .arg(cli)
        .args(args))
}

/// The reference backend still requires byte equality. SH7 may choose
/// different instructions, but must retain the target and link interface.
fn compare_cli_object(target: &str, candidate: &Path, reference: &Path) -> Result<(), String> {
    if Backend::from_environment()? != Backend::Sh7 {
        return observation::same_files(candidate, reference);
    }
    let read = |path: &Path| std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
    foreign_object::compare(target, &read(candidate)?, &read(reference)?)
}

fn compare_executables(
    candidate: &Path,
    reference: &Path,
    defined_status: bool,
) -> Result<(), String> {
    let ours = run(&mut Command::new(candidate))?;
    let theirs = run(&mut Command::new(reference))?;
    let case = if defined_status {
        observation::MAIN
    } else {
        observation::UNIT
    };
    observation::answers(case, &ours, &theirs)
}

/// The host can link `emit` outputs with a valid integer main. Check their
/// behavior too, including when independent optimization flags were used.
fn compare_emitted_main(candidate: &Path, reference: &Path) -> Result<(), String> {
    compare_cli_object(TRIPLE, candidate, reference)?;
    if Backend::from_environment()? == Backend::Sh7 {
        let executable = |object: &Path| -> Result<PathBuf, String> {
            let exe = object.with_extension("exe");
            checked(
                Command::new(LINKER)
                    .arg(object)
                    .arg("-o")
                    .arg(&exe)
                    .arg(LINK_MATH),
            )?;
            Ok(exe)
        };
        compare_executables(&executable(candidate)?, &executable(reference)?, true)?;
    }
    Ok(())
}

/// The fission pass has two independent lowering implementations. Compare
/// the diagnostics, evaluator result and linked behavior of both exits.
#[test]
fn continuation_fission_matches_reference() {
    let Some((cli, compiler)) =
        env_path(STAGE2_CLI_ENV).zip(env_path(vesper_port_harness::COMPILER_ENV))
    else {
        assert!(!bazel(), "missing Stage 2 CLI or reference compiler");
        eprintln!("skipped: set {STAGE2_CLI_ENV} and the reference compiler");
        return;
    };
    let wasmtime = stage2::wasmtime();
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    std::fs::create_dir(root.join(GUEST_TEMP)).unwrap();
    let input = root.join("fission.ves");
    let guest = format!("{GUEST_ROOT}/fission.ves");
    let source =
        std::fs::read_to_string(crate_dir().join(EXAMPLES).join("continuation_fission.ves"))
            .unwrap();
    let batch = std::fs::read_to_string(
        crate_dir()
            .join(EXAMPLES)
            .join("continuation_fission_batch.ves"),
    )
    .unwrap();
    let stateful = batch
        .replace(
            "handle Checkpoint in {",
            "handle Checkpoint state counter = 0u64 in {",
        )
        .replace(
            "return value => value",
            "return (value, counter) => value +% counter",
        )
        .replace("poll(abort, k)", "poll(abort, counter, k)")
        .replace("k.resume(35u64)", "k.resume(33u64, counter +% 1u64)");
    let forwarded = r#"
        effect Stop { fn stop() -> u64; }
        linear struct Tx {
            id: u64,
            reap(sink self) { let Tx { id } = self; }
        }
        fn work() -> u64 eff [Stop] {
            let tx = Tx { id: 8 };
            let answer = Stop::stop();
            let Tx { id } = tx;
            answer
        }
        fn relay() -> u64 eff [Stop] { work() }
        fn main() -> u64 {
            handle Stop in { relay() } with {
                return x => x,
                stop(k) => { k.reap(); 42u64 },
            }
        }
    "#;
    for (label, fixture) in [
        (
            "frozen",
            source.replace("let value =", "let read = page; let value ="),
        ),
        (
            "shadow",
            source.replace("let value =", "let page = 9u64; let value ="),
        ),
        (
            "grade",
            source.replace("EscrowMem @<= 8", "EscrowMem @<= 7"),
        ),
        (
            "parameter",
            source.replace(" = self;", " = self; let read = page;"),
        ),
        (
            "repeated projection",
            source.replace("k.reap();", "k.reap(); k.reap();"),
        ),
        ("partial projection", source.replace("k.reap();", "")),
        (
            "claim",
            source.replace(
                "claim(sink ticket, escrow page)",
                "claim(sink ticket, escrow value)",
            ),
        ),
        (
            "unmarked",
            source.replace("submit(escrow page)", "submit(page)"),
        ),
        ("forwarded linearity", forwarded.replace("k.reap();", "")),
        ("sink without its loan", source.replace("fn example(",
            "fn end(sink t: Ticket) -> u64 { let Ticket { id } = t; id } fn example(")
            .replace("claim(sink ticket, escrow page) +%", "end(sink ticket) +%")),
        ("ordinary sinks", String::from(r#"
            linear struct Tx { id: u64, reap(sink self) { let Tx { id } = self; } }
            fn end(sink a: Tx, sink b: Tx) -> u64 {
                let Tx { id } = a;
                let Tx { id: j } = b;
                id +% j
            }
            fn main() -> u64 {
                let a = Tx { id: 12 };
                let b = Tx { id: 30 };
                end(sink a, sink b)
            }
        "#)),
        (
            "unconsumed in suffix",
            forwarded.replace("let Tx { id } = tx;", ""),
        ),
        (
            "ill-typed suffix",
            forwarded.replace(
                "let Tx { id } = tx;",
                "let Tx { id } = tx; let n: u64 = false;",
            ),
        ),
        (
            "continuation escape",
            forwarded.replace("k.reap();", "let f = k; k.reap();"),
        ),
        (
            "shadowed continuation",
            forwarded.replace("k.reap();", "let k = 0u64; k.reap();"),
        ),
        (
            "empty slice",
            String::from(
                r#"
            effect Stop { fn stop() -> u64; }
            fn main() -> u64 {
                handle Stop in {
                    let value = Stop::stop();
                    value
                } with {
                    return x => x,
                    stop(k) => { k.reap(); 42u64 },
                }
            }
        "#,
            ),
        ),
        (
            "projection match",
            forwarded.replace(
                "{ k.reap(); 42u64 }",
                "match true { true => { k.reap(); 42u64 }, false => k.resume(0u64), }",
            ),
        ),
        (
            "moved ticket",
            source.replace("let value =", "let Ticket { id } = ticket; let value ="),
        ),
        (
            "reaper type",
            source.replace("self, escrow page: u64", "self, escrow page: bool"),
        ),
        (
            "no applicable reaper",
            String::from(
                r#"
            effect Stop { fn stop() -> u64; }
            linear struct Tx { id: u64 }
            fn main() -> u64 {
                handle Stop in {
                    let tx = Tx { id: 1 };
                    let answer = Stop::stop();
                    let Tx { id } = tx;
                    answer
                } with {
                    return x => x,
                    stop(k) => { k.reap(); 0u64 },
                }
            }
        "#,
            ),
        ),
        (
            "escape",
            source
                .replace("let page = 0u64;", "")
                .replace("handle Checkpoint", "let page = 0u64; handle Checkpoint"),
        ),
        ("forwarded reap", forwarded.to_owned()),
        (
            "forwarded resume",
            forwarded.replace("{ k.reap(); 42u64 }", "k.resume(42u64)"),
        ),
        (
            "two tickets",
            source
                .replace(
                    "let value =",
                    "let second = 1u64; let z = submit(escrow second); let value =",
                )
                .replace(
                    "claim(sink ticket, escrow page)",
                    "claim(sink z, escrow second); claim(sink ticket, escrow page)",
                )
                .replace(
                    "IoReap @<= 1, EscrowMem @<= 8",
                    "IoReap @<= 2, EscrowMem @<= 16",
                ),
        ),
        (
            "sequential tickets",
            source.replace(
                "let ticket =",
                "let first = submit(escrow page); Checkpoint::poll(); claim(sink first, escrow page); let ticket =",
            ),
        ),
        (
            "unused operation result",
            source.replace("let value = Checkpoint::poll();", "Checkpoint::poll(); let value = 35u64;"),
        ),
        ("stateful", stateful),
        ("batch", batch),
        ("valid", source),
    ] {
        std::fs::write(&input, &fixture).unwrap();
        let ours = stage2_cli(&wasmtime, &cli, root, &["check", &guest, "--json"]).unwrap();
        let reference = run(Command::new(&compiler)
            .arg("check")
            .arg(&input)
            .arg("--json"))
        .unwrap();
        if observation::fission(label, &ours, &reference) {
            let ours = stage2_cli(&wasmtime, &cli, root, &["run", &guest]).unwrap();
            let reference = run(Command::new(&compiler).arg("run").arg(&input)).unwrap();
            observation::answers(observation::FISSION, &ours, &reference)
                .unwrap_or_else(|error| panic!("{label}: {error}"));
        }
        if matches!(label, "valid" | "batch" | "stateful") {
            compare_fission_image(&wasmtime, &cli, &compiler, root, &input, &guest, label);
        }
    }
}

fn compare_fission_image(
    wasmtime: &Path,
    cli: &Path,
    compiler: &Path,
    root: &Path,
    input: &Path,
    guest: &str,
    label: &str,
) {
    let output = format!("{GUEST_ROOT}/{label}");
    let built = stage2_cli(
        wasmtime,
        cli,
        root,
        &["build", guest, "-o", &output, "--target", TRIPLE],
    )
    .unwrap();
    observation::build(observation::CHECK, &built, &[], None).unwrap();
    let exe = root.join(label);
    checked(
        Command::new(LINKER)
            .arg(exe.with_extension(OBJECT_EXTENSION))
            .arg("-o")
            .arg(&exe)
            .arg(LINK_MATH),
    )
    .unwrap();
    let reference = root.join(format!("reference-{label}"));
    checked(
        Command::new(compiler)
            .arg("build")
            .arg(input)
            .arg("-o")
            .arg(&reference),
    )
    .unwrap();
    let expected = run(&mut Command::new(reference)).unwrap();
    let actual = run(&mut Command::new(exe)).unwrap();
    observation::answers(observation::IMAGE, &actual, &expected).unwrap();
}

fn wasm_cli(cli: &Path, compiler: &Path, dir: &Path) -> Command {
    let runtime = stage2::wasmtime();
    let wasmtime = if runtime.components().count() > 1 {
        runtime
    } else {
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
            .map(|dir| dir.join(&runtime))
            .find(|candidate| candidate.is_file())
            .expect("Wasmtime on PATH")
    };
    let mut command = observation::command();
    command
        .env("VESPER_HARNESS_CANDIDATE", cli)
        .env("VESPER_HARNESS_REFERENCE", compiler)
        .env("VESPER_HARNESS_OUTPUT", std::fs::canonicalize(dir).unwrap())
        .env(
            "VESPER_HARNESS_WASMTIME",
            std::fs::canonicalize(wasmtime).unwrap(),
        );
    command
}

#[test]
fn rust_free_run_matches_reference() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    // The Stage 2 vesper reads its input through a WASI preopen, which
    // refuses the absolute symlinks of Bazel's runfiles: run copies.
    let inputs = tempfile::Builder::new()
        .prefix("vesper-stage2-run-")
        .tempdir()
        .unwrap();
    let root = inputs.path();
    for name in RUN_FIXTURES {
        vesper_port_harness::copy_package(&fixtures().join(name), &root.join(name)).unwrap();
    }
    observation::runner::check(
        wasm_cli(&cli, &compiler, root),
        "rust_free_run_matches_reference",
        &[],
    );
}

/// `main`s whose shape only `build` checks (no arguments, an integer or Unit
/// result): `emit --emit object|clif` compiles them all.
const EMIT_MAINS: [(&str, &str); 4] = [
    ("float", "fn main() -> f64 { 7.5 % 2.0 }\n"),
    ("argument", "fn main(x: i64) -> i64 { x }\n"),
    ("tuple", "fn main() -> (i64, i64) { (1, 2) }\n"),
    (INTEGER_MAIN, "fn main() -> i64 { 3 }\n"),
];
const EMIT_OBJECT: &str = "object";
const EMIT_CLIF: &str = "clif";
const EMIT_FORMATS: [&str; 2] = [EMIT_OBJECT, EMIT_CLIF];
const INTEGER_MAIN: &str = "integer";

#[test]
fn rust_free_emit_compiles_any_main() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    std::fs::create_dir(root.join(GUEST_TEMP)).unwrap();
    let wasmtime = stage2::wasmtime();
    for (name, source) in EMIT_MAINS {
        let file = format!("{name}.ves");
        std::fs::write(root.join(&file), source).unwrap();
        for format in EMIT_FORMATS {
            let expected = root.join(format!("{name}.rust.{format}"));
            let actual = root.join(format!("{name}.stage2.{format}"));
            let reference = run(Command::new(&compiler)
                .current_dir(root)
                .args(["emit", &file, "--emit", format, "--target", TRIPLE, "-o"])
                .arg(&expected))
            .unwrap();

            let candidate = stage2_cli(
                &wasmtime,
                &cli,
                root,
                &[
                    "emit",
                    &format!("{GUEST_ROOT}/{file}"),
                    "--emit",
                    format,
                    "--target",
                    TRIPLE,
                    "-o",
                    &format!("{GUEST_ROOT}/{name}.stage2.{format}"),
                ],
            )
            .unwrap();
            observation::verdict(
                "command_emit",
                &serde_json::to_vec(&serde_json::json!({
                    "actual": candidate.status.code(), "reference": reference.status.code(),
                    "fixture": name, "format": format,
                }))
                .unwrap(),
            );
            if format == EMIT_OBJECT {
                if name == INTEGER_MAIN {
                    compare_emitted_main(&actual, &expected).unwrap();
                } else {
                    compare_cli_object(TRIPLE, &actual, &expected).unwrap();
                }
            } else {
                observation::same_files(&actual, &expected).unwrap();
            }
        }
        // `build` still refuses a `main` of the wrong shape, as the reference does.
        if name == INTEGER_MAIN {
            continue;
        }
        let candidate = stage2_cli(
            &wasmtime,
            &cli,
            root,
            &[
                "build",
                &format!("{GUEST_ROOT}/{file}"),
                "-o",
                &format!("{GUEST_ROOT}/{name}.out"),
            ],
        )
        .unwrap();
        observation::build(observation::INVALID, &candidate, &[], None).unwrap();
    }
}

#[test]
fn rust_free_check_localizes_large_qualified_name_sets() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let inputs = tempfile::tempdir().unwrap();
    let root = inputs.path();
    observation::runner::check(
        wasm_cli(&cli, &compiler, root),
        "rust_free_check_localizes_large_qualified_name_sets",
        &[],
    );
}

#[test]
fn usage_mode_preview_matches_rust_under_wasi() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let inputs = tempfile::tempdir().unwrap();
    let root = inputs.path();
    observation::runner::check(
        wasm_cli(&cli, &compiler, root),
        "usage_mode_preview_matches_rust_under_wasi",
        &[],
    );
}

/// Runs the Stage 2 `vesper build` on a fixture it declines.
fn cli_declines(
    wasmtime: &Path,
    cli: &Path,
    name: &str,
    case: &str,
    scratch: &Path,
) -> Result<(), String> {
    let dir = scratch.join(name);
    let package = vesper_port_harness::copy_package(&fixtures().join(name), &dir.join("input"))?;
    let rel = package
        .strip_prefix(scratch)
        .map_err(|_| format!("{} is not under {}", package.display(), scratch.display()))?
        .to_str()
        .ok_or("a fixture path is not UTF-8")?
        .to_string();
    let out = format!("{GUEST_ROOT}/{name}/stage2");
    let guest_package = format!("{GUEST_ROOT}/{rel}");
    let built = stage2_cli(
        wasmtime,
        cli,
        scratch,
        &["build", &guest_package, "-o", &out, "--target", TRIPLE],
    )?;
    let object = dir.join(format!("stage2.{OBJECT_EXTENSION}"));
    observation::build(case, &built, &[], Some(&object))
}

/// Builds and links one fixture with the Stage 2 `vesper build`.
fn cli_executable(
    wasmtime: &Path,
    cli: &Path,
    name: &str,
    scratch: &Path,
    verification: &[u8],
) -> Result<(PathBuf, PathBuf), String> {
    let dir = scratch.join(name);
    let package = vesper_port_harness::copy_package(&fixtures().join(name), &dir.join("input"))?;
    let package = package
        .strip_prefix(scratch)
        .map_err(|_| format!("{} is not under {}", package.display(), scratch.display()))?
        .to_str()
        .ok_or("a fixture path is not UTF-8")?
        .to_string();
    let out = format!("{GUEST_ROOT}/{name}/stage2");
    let guest_package = format!("{GUEST_ROOT}/{package}");
    let built = stage2_cli(
        wasmtime,
        cli,
        scratch,
        &["build", &guest_package, "-o", &out, "--target", TRIPLE],
    )?;
    observation::build(observation::LINK, &built, verification, None)?;
    let object = dir.join(format!("stage2.{OBJECT_EXTENSION}"));
    let stage2_exe = dir.join("stage2");
    checked(
        Command::new(LINKER)
            .arg(&object)
            .arg("-o")
            .arg(&stage2_exe)
            .arg("-lm"),
    )?;
    Ok((object, stage2_exe))
}

/// Compares the object and executable with the reference compiler's.
fn cli_compare(
    wasmtime: &Path,
    cli: &Path,
    compiler: &Path,
    name: &str,
    defined_status: bool,
    scratch: &Path,
) -> Result<(), String> {
    let dir = scratch.join(name);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let rust_object = dir.join("rust.o");
    let host_package = fixtures().join(name);
    let emitted = run(Command::new(compiler)
        .args(["emit", "--emit", "object", "--target", TRIPLE])
        .arg(&host_package)
        .arg("-o")
        .arg(&rust_object))?;
    if !emitted.status.success() {
        return Err(format!("reference emit failed: {emitted:?}"));
    }
    let verification = if name == DECLINED {
        if emitted.stderr.is_empty() {
            return Err("no reference realtime verifier verdict".into());
        }
        emitted.stderr.as_slice()
    } else {
        &[]
    };
    let (object, stage2_exe) = cli_executable(wasmtime, cli, name, scratch, verification)?;
    let rust_exe = dir.join("rust");
    checked(
        Command::new(compiler)
            .args(["build", "--target", TRIPLE])
            .arg(&host_package)
            .arg("-o")
            .arg(&rust_exe),
    )?;
    compare_cli_object(TRIPLE, &object, &rust_object)?;
    compare_executables(&stage2_exe, &rust_exe, defined_status)
}

/// Report the completed primary comparisons after all assertions pass.
/// Supplemental error cases cannot qualify an empty fixture list.
fn report_cli_comparisons(cases: usize, failures: &[String]) {
    for error in failures {
        eprintln!("{error}");
    }
    observation::verdict(
        "command_finished",
        &serde_json::to_vec(&serde_json::json!({
            "cases": cases, "failures": failures.len(),
        }))
        .unwrap(),
    );
    println!("flip-gate differential differences=0 cases={cases}");
}

#[test]
fn rust_free_vesper_build_matches_rust() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let wasmtime = stage2::wasmtime();
    let scratch =
        std::env::temp_dir().join(format!("vesper-stage2-cli-build-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let scratch = std::fs::canonicalize(&scratch).unwrap();
    let mut failures = Vec::new();
    for args in BUILD_ARGUMENT_ERRORS {
        let ours = stage2_cli(&wasmtime, &cli, &scratch, args).unwrap();
        let theirs = run(Command::new(&compiler).args(*args)).unwrap();
        if let Err(error) = observation::answers(observation::ARGUMENTS, &ours, &theirs) {
            failures.push(format!("vesper {args:?}: {error}"));
        }
    }
    let realtime = if Backend::from_environment().unwrap() == Backend::Sh7 {
        cli_compare(&wasmtime, &cli, &compiler, DECLINED, true, &scratch)
    } else {
        cli_declines(&wasmtime, &cli, DECLINED, observation::DECLINE, &scratch)
    };
    if let Err(e) = realtime {
        failures.push(format!("{DECLINED}: {e}"));
    }
    for &(name, expected) in VSYS_FIXTURES {
        if let Err(e) = cli_declines(&wasmtime, &cli, name, expected, &scratch) {
            failures.push(format!("{name}: {e}"));
        }
    }
    for &(name, defined_status) in FIXTURES {
        match cli_compare(&wasmtime, &cli, &compiler, name, defined_status, &scratch) {
            Ok(()) => eprintln!("{name}: matched"),
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    for name in [
        "wide_surface",
        "word_surface",
        "cast_surface",
        "let_else_surface",
        "text_literal_surface",
        "byte_literal_surface",
        "option_required_surface",
        "option_required_effect",
        "projected_borrow_surface",
    ] {
        if let Err(error) = cli_executable(&wasmtime, &cli, name, &scratch, &[])
            .and_then(|(_, exe)| run(&mut Command::new(exe)))
            .and_then(|out| observation::build(observation::SURFACE, &out, &[], None))
        {
            failures.push(format!("{name}: {error}"));
        }
    }
    let search_out = format!("{GUEST_ROOT}/wide_surface/stage2_link_search");
    let search_pkg = format!("{GUEST_ROOT}/wide_surface/input");
    let built = stage2_cli(
        &wasmtime,
        &cli,
        &scratch,
        &[
            "build",
            &search_pkg,
            "-o",
            &search_out,
            "--target",
            TRIPLE,
            "--link-search",
            GUEST_ROOT,
        ],
    )
    .unwrap();
    if let Err(error) = observation::build(observation::LINK, &built, &[], None) {
        failures.push(format!("build --link-search: {error}"));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    report_cli_comparisons(FIXTURES.len(), &failures);
}

/// Single source files under tests/fixtures/stage2_executable/single that the Stage 2
/// `vesper build` builds, and whether their exit status is defined
/// (a Unit `main` leaves the return register as it is, so only its object is
/// compared).
const SINGLE_FILES: &[(&str, bool)] = &[
    ("fibonacci", true),
    ("enum_payloads", true),
    ("recursion", true),
    ("unit_main", false),
];
/// Single source files both `vesper`s refuse with the same message and
/// status (no `main`, a `main` with a parameter).
const SINGLE_FILE_ERRORS: &[&str] = &["no_main", "main_with_argument"];
/// How a program the Stage 2 `vesper`'s checker cannot decide yet is
/// declined: its answer contains this, and no object is left behind.
const SINGLE_FILE_DECLINE: &str = "not yet in the Rust-free vesper";
/// The package a single source file is built as is written under `TMPDIR`
/// and removed again.
const SINGLE_PACKAGE_PREFIX: &str = "vesper-single-";

/// Copies the single source fixture `name` into the scratch directory and
/// returns its guest path and its host path.
fn single_input(name: &str, scratch: &Path) -> Result<(String, PathBuf), String> {
    let source = fixtures().join("single").join(format!("{name}.ves"));
    let dir = scratch.join(name);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let host = dir.join("input.ves");
    std::fs::copy(&source, &host).map_err(|e| format!("{}: {e}", source.display()))?;
    Ok((format!("{GUEST_ROOT}/{name}/input.ves"), host))
}

/// Builds the single source fixture and compares its object and execution.
fn cli_single_compare(
    wasmtime: &Path,
    cli: &Path,
    compiler: &Path,
    (name, defined_status): (&str, bool),
    scratch: &Path,
) -> Result<(), String> {
    let (guest, host) = single_input(name, scratch)?;
    let dir = scratch.join(name);
    let out = format!("{GUEST_ROOT}/{name}/stage2");
    let built = stage2_cli(
        wasmtime,
        cli,
        scratch,
        &["build", &guest, "-o", &out, "--target", TRIPLE],
    )?;
    observation::build(observation::LINK, &built, &[], None)?;
    let object = dir.join(format!("stage2.{OBJECT_EXTENSION}"));
    let rust_object = dir.join("rust.o");
    checked(
        Command::new(compiler)
            .args(["emit", "--emit", "object", "--target", TRIPLE])
            .arg(&host)
            .arg("-o")
            .arg(&rust_object),
    )?;
    compare_cli_object(TRIPLE, &object, &rust_object)?;
    let stage2_exe = dir.join("stage2");
    checked(
        Command::new(LINKER)
            .arg(&object)
            .arg("-o")
            .arg(&stage2_exe)
            .arg("-lm"),
    )?;
    let rust_exe = dir.join("rust");
    checked(
        Command::new(compiler)
            .args(["build", "--target", TRIPLE])
            .arg(&host)
            .arg("-o")
            .arg(&rust_exe),
    )?;
    compare_executables(&stage2_exe, &rust_exe, defined_status)
}

/// A single source file both `vesper`s refuse: the same message and status,
/// and no object left behind.
fn cli_single_error(
    wasmtime: &Path,
    cli: &Path,
    compiler: &Path,
    name: &str,
    scratch: &Path,
) -> Result<(), String> {
    let (guest, host) = single_input(name, scratch)?;
    let out = format!("{GUEST_ROOT}/{name}/stage2");
    let ours = stage2_cli(
        wasmtime,
        cli,
        scratch,
        &["build", &guest, "-o", &out, "--target", TRIPLE],
    )?;
    let theirs = run(Command::new(compiler)
        .args(["build", "--target", TRIPLE])
        .arg(&host)
        .arg("-o")
        .arg(scratch.join(name).join("rust")))?;
    if Backend::from_environment()? != Backend::Sh7
        && String::from_utf8_lossy(&ours.stderr).contains(SINGLE_FILE_DECLINE)
    {
        return Ok(());
    }
    if (&ours.stdout, &ours.stderr, ours.status.code())
        != (&theirs.stdout, &theirs.stderr, theirs.status.code())
    {
        return Err(format!(
            "ours {:?} {:?}, Rust's {:?} {:?}",
            ours.status.code(),
            String::from_utf8_lossy(&ours.stderr),
            theirs.status.code(),
            String::from_utf8_lossy(&theirs.stderr)
        ));
    }
    let object = scratch
        .join(name)
        .join(format!("stage2.{OBJECT_EXTENSION}"));
    if object.exists() {
        return Err(format!("{} was left behind", object.display()));
    }
    Ok(())
}

#[test]
fn rust_free_vesper_builds_single_files_like_rust() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let wasmtime = stage2::wasmtime();
    let scratch =
        std::env::temp_dir().join(format!("vesper-stage2-cli-single-{}", std::process::id()));
    std::fs::create_dir_all(scratch.join(GUEST_TEMP)).unwrap();
    let scratch = std::fs::canonicalize(&scratch).unwrap();
    let mut failures = Vec::new();
    for &single in SINGLE_FILES {
        match cli_single_compare(&wasmtime, &cli, &compiler, single, &scratch) {
            Ok(()) => eprintln!("{}: identical", single.0),
            Err(e) => failures.push(format!("{}: {e}", single.0)),
        }
    }
    for name in SINGLE_FILE_ERRORS {
        if let Err(e) = cli_single_error(&wasmtime, &cli, &compiler, name, &scratch) {
            failures.push(format!("{name}: {e}"));
        }
    }
    // The one-module package of each build is removed again.
    let leftovers: Vec<_> = std::fs::read_dir(scratch.join(GUEST_TEMP))
        .map(|entries| {
            entries
                .flatten()
                .filter(|e| {
                    e.file_name()
                        .to_string_lossy()
                        .starts_with(SINGLE_PACKAGE_PREFIX)
                })
                .map(|e| e.path())
                .collect()
        })
        .unwrap_or_default();
    if !leftovers.is_empty() {
        failures.push(format!("scratch packages left behind: {leftovers:?}"));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    report_cli_comparisons(SINGLE_FILES.len() + SINGLE_FILE_ERRORS.len(), &failures);
}

/// Library fixtures for `vesper build --lib`: one ABI v1 library
/// and one ABI v2 library (structs and slices).
const LIB_FIXTURES: &[&str] = &["lib_scalar", "lib_aggregates"];
/// The three outputs of `vesper build --lib`, by file name.
const LIB_OUTPUTS: &[&str] = &["lib.o", "lib.json", "lib.rs"];

/// `vesper build --lib` of one fixture with both `vesper`s: the object,
/// interface and binding must be byte-identical, and the summary lines
/// must match up to the object's path.
fn cli_lib_compare(
    wasmtime: &Path,
    cli: &Path,
    compiler: &Path,
    name: &str,
    scratch: &Path,
) -> Result<(), String> {
    let dir = scratch.join(name);
    let package =
        vesper_port_harness::copy_package(&fixtures().join(name), &dir.join("input").join(name))?;
    let rel = package
        .strip_prefix(scratch)
        .map_err(|_| format!("{} is not under {}", package.display(), scratch.display()))?
        .to_str()
        .ok_or("a fixture path is not UTF-8")?
        .to_string();
    let ours_dir = dir.join("ours");
    let theirs_dir = dir.join("theirs");
    for d in [&ours_dir, &theirs_dir] {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let guest = |file: &str| format!("{GUEST_ROOT}/{name}/ours/{file}");
    let (object, interface, binding) = (
        guest(LIB_OUTPUTS[0]),
        guest(LIB_OUTPUTS[1]),
        guest(LIB_OUTPUTS[2]),
    );
    let guest_package = format!("{GUEST_ROOT}/{rel}");
    let ours = stage2_cli(
        wasmtime,
        cli,
        scratch,
        &[
            "build",
            "--lib",
            &guest_package,
            "-o",
            &object,
            "--interface",
            &interface,
            "--rust-binding",
            &binding,
            "--target",
            TRIPLE,
        ],
    )?;
    let theirs = run(Command::new(compiler)
        .args(["build", "--lib"])
        .arg(fixtures().join(name))
        .arg("-o")
        .arg(theirs_dir.join(LIB_OUTPUTS[0]))
        .arg("--interface")
        .arg(theirs_dir.join(LIB_OUTPUTS[1]))
        .arg("--rust-binding")
        .arg(theirs_dir.join(LIB_OUTPUTS[2]))
        .args(["--target", TRIPLE]))?;
    let summary = |out: &std::process::Output, path: &str| {
        String::from_utf8_lossy(&out.stdout).replacen(path, "<object>", 1)
    };
    let ours_line = summary(&ours, &object);
    let theirs_line = summary(
        &theirs,
        &theirs_dir.join(LIB_OUTPUTS[0]).display().to_string(),
    );
    observation::library(
        "library",
        &ours,
        &theirs,
        &ours_line,
        &theirs_line,
        &ours_dir.join(LIB_OUTPUTS[0]),
    )?;
    for file in LIB_OUTPUTS {
        if *file == LIB_OUTPUTS[0] {
            compare_cli_object(TRIPLE, &ours_dir.join(file), &theirs_dir.join(file))?;
            continue;
        }
        observation::same_files(&ours_dir.join(file), &theirs_dir.join(file))?;
    }
    Ok(())
}

/// A library whose `pub fn` opens a stateful handler: `build --lib --no-opt`
/// lowers it flat, so its object is not the reference's, but the build must
/// succeed and answer the interface and summary the reference does.
const HANDLER_LIBRARY: &str = "pub linear effect Counter {\n    fn next() -> i64;\n}\n\nfn tick(n: i64) -> i64 eff [c: Counter] {\n    wrapping_add(c.next(), n)\n}\n\npub fn count_once() -> i64 {\n    handle c: Counter state k = 0 in {\n        tick(5)\n    } with {\n        return (value, k) => wrapping_add(value, k),\n        next(k, resume) => resume(k, wrapping_add(k, 1)),\n    }\n}\n";

#[test]
fn rust_free_vesper_build_lib_no_opt_handler_builds() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let wasmtime = stage2::wasmtime();
    let scratch = std::env::temp_dir().join(format!(
        "vesper-stage2-cli-lib-handler-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(scratch.join(GUEST_TEMP)).unwrap();
    let scratch = std::fs::canonicalize(&scratch).unwrap();
    let dir = scratch.join("handler");
    std::fs::create_dir_all(&dir).unwrap();
    let host = dir.join("handler.ves");
    std::fs::write(&host, HANDLER_LIBRARY).unwrap();
    let guest = |file: &str| format!("{GUEST_ROOT}/handler/{file}");
    let ours = stage2_cli(
        &wasmtime,
        &cli,
        &scratch,
        &[
            "build",
            "--lib",
            &guest("handler.ves"),
            "--no-opt",
            "-o",
            &guest("ours.o"),
            "--interface",
            &guest("ours.json"),
            "--target",
            TRIPLE,
        ],
    )
    .unwrap();
    let theirs = run(Command::new(&compiler)
        .args(["build", "--lib", "--no-opt"])
        .arg(&host)
        .arg("-o")
        .arg(dir.join("theirs.o"))
        .arg("--interface")
        .arg(dir.join("theirs.json"))
        .args(["--target", TRIPLE]))
    .unwrap();
    observation::library("handler", &ours, &theirs, "", "", &dir.join("ours.o")).unwrap();
    if Backend::from_environment().unwrap() == Backend::Sh7 {
        compare_cli_object(TRIPLE, &dir.join("ours.o"), &dir.join("theirs.o")).unwrap();
    }
    observation::contents(
        "handler",
        &std::fs::read(dir.join("ours.json")).unwrap(),
        &std::fs::read(dir.join("theirs.json")).unwrap(),
    );
    let _ = std::fs::remove_dir_all(&scratch);
    report_cli_comparisons(1, &[]);
}

#[test]
fn rust_free_vesper_build_lib_matches_rust() {
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let wasmtime = stage2::wasmtime();
    let scratch =
        std::env::temp_dir().join(format!("vesper-stage2-cli-lib-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let scratch = std::fs::canonicalize(&scratch).unwrap();
    let mut failures = Vec::new();
    for name in LIB_FIXTURES {
        match cli_lib_compare(&wasmtime, &cli, &compiler, name, &scratch) {
            Ok(()) => eprintln!("{name}: identical"),
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    // `build --lib` of a package without `-o` says so as the reference CLI does.
    let name = LIB_FIXTURES[0];
    let package = vesper_port_harness::copy_package(
        &fixtures().join(name),
        &scratch.join("no-output").join(name),
    )
    .unwrap();
    let guest_package = format!("{GUEST_ROOT}/no-output/{name}");
    let ours = stage2_cli(
        &wasmtime,
        &cli,
        &scratch,
        &["build", "--lib", &guest_package],
    )
    .unwrap();
    let package_arg = package.to_str().unwrap();
    let theirs = run(Command::new(&compiler).args(["build", "--lib", package_arg])).unwrap();
    let ours_err = String::from_utf8_lossy(&ours.stderr).replace(&guest_package, "<package>");
    let theirs_err = String::from_utf8_lossy(&theirs.stderr).replace(package_arg, "<package>");
    if ours_err != theirs_err {
        failures.push(format!(
            "build --lib without -o: ours {ours_err:?}, Rust's {theirs_err:?}"
        ));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    report_cli_comparisons(LIB_FIXTURES.len(), &failures);
}

const STAGE2_OBJECT: &str = "stage2.o";
const REFERENCE_OBJECT: &str = "native.o";

/// The Vesper test owns invocation, refusal checks and artifact comparison.
/// Expose the same outputs to the native object reader and cross runners.
fn emission(
    case: &str,
    cli: &Path,
    compiler: &Path,
    target: &str,
    optimizer: &str,
) -> tempfile::TempDir {
    let work = tempfile::tempdir().unwrap();
    let source = fixtures()
        .join("single")
        .join(format!("{}.ves", SINGLE_FILES[0].0));
    let mut command = wasm_cli(cli, compiler, work.path());
    command
        .env(
            "VESPER_HARNESS_SOURCE",
            std::fs::canonicalize(source).unwrap(),
        )
        .env("VESPER_HARNESS_TARGET", target)
        .env("VESPER_HARNESS_OPTIMIZER", optimizer)
        .env(
            "VESPER_HARNESS_BACKEND",
            Backend::from_environment().unwrap().name(),
        );
    observation::runner::check(command, case, &[]);
    work
}

#[test]
fn rust_free_vesper_emit_object_matches_rust() {
    const CASE: &str = "rust_free_vesper_emit_object_matches_rust";
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let dir = emission(CASE, &cli, &compiler, TRIPLE, "");
    compare_emitted_main(
        &dir.path().join(STAGE2_OBJECT),
        &dir.path().join(REFERENCE_OBJECT),
    )
    .unwrap();
    report_cli_comparisons(1, &[]);
}

/// Unlike a freestanding image, `emit` produces a hosted object for an
/// explicit ELF triple. Exercise the compatible Linux ABI on configured
/// cross runners. Without an object format, construction must fail.
const BARE_METAL_TRIPLES: &[(&str, Option<&str>)] = &[
    (
        foreign_object::RISCV_BARE,
        Some(foreign_object::RISCV_LINUX),
    ),
    (foreign_object::ARM_ELF, Some(foreign_object::ARM_LINUX)),
    (foreign_object::ARM_BARE, None),
];

#[test]
fn rust_free_vesper_emit_bare_metal_triples_match_rust() {
    const CASE: &str = "rust_free_vesper_emit_bare_metal_triples_match_rust";
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    let runners = cross_runner::configured().expect("cross-target execution tools");
    let mut cases = 0;
    for &(triple, abi) in BARE_METAL_TRIPLES {
        let work = emission(CASE, &cli, &compiler, triple, "");
        if let Some(target) = abi {
            let ours = work.path().join(STAGE2_OBJECT);
            let theirs = work.path().join(REFERENCE_OBJECT);
            compare_cli_object(triple, &ours, &theirs).unwrap();
            if let Some(runner) = runners.get(target) {
                let dir = work.path().join(triple);
                std::fs::create_dir(&dir).unwrap();
                runner.compare(&dir, &ours, &theirs, &[]).unwrap();
            }
        }
        cases += EMIT_FORMATS.len();
    }
    report_cli_comparisons(cases, &[]);
}

/// The optimizer flag sets `emit --emit object|clif` takes (`build` refuses
/// the split flags): the default, the AST optimizer off, the IR optimizer
/// off, and both off. The Stage 2 object path never runs the AST optimizer,
/// so only the IR optimizer's setting changes its output.
const OPTIMIZER_FLAGS: &[&[&str]] = &[&[], &["--no-ast-opt"], &["--no-ir-opt"], &["--no-opt"]];

/// `emit --emit object` and `--emit clif` under each [`OPTIMIZER_FLAGS`] set
/// must match the reference. Only reference-mode runs may decline
/// unoptimized CLIF.
#[test]
fn rust_free_vesper_emit_split_optimizer_flags_match_rust() {
    const CASE: &str = "rust_free_vesper_emit_split_optimizer_flags_match_rust";
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    for flag in OPTIMIZER_FLAGS {
        let dir = emission(CASE, &cli, &compiler, TRIPLE, &flag.join(" "));
        compare_emitted_main(
            &dir.path().join(STAGE2_OBJECT),
            &dir.path().join(REFERENCE_OBJECT),
        )
        .unwrap();
    }
    report_cli_comparisons(OPTIMIZER_FLAGS.len(), &[]);
}

#[test]
fn rust_free_vesper_emit_clif_matches_rust() {
    const CASE: &str = "rust_free_vesper_emit_clif_matches_rust";
    let Some((cli, compiler)) = component_and_reference(STAGE2_CLI_ENV) else {
        return;
    };
    emission(CASE, &cli, &compiler, TRIPLE, "");
    report_cli_comparisons(1, &[]);
}
