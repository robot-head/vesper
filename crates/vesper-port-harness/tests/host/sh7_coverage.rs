//! Runtime differential for the SH7 coverage objects.
//!
//! On Linux x86-64, run `aspect bootstrap sh7 -- coverage` from the coverage
//! builder tree, followed by `cargo test -p vesper-port-harness --test
//! sh7_coverage -- --ignored --exact sh7_coverage_matches_rust --nocapture`.
//! VESPER_SH7_COVERAGE_DIR selects the object directory. When qualifying
//! a separate builder checkout, set VESPER_SH7_COVERAGE_SOURCE to its
//! *original* case/src/lib.ves. Staging overwrites the copy with a wrapper.
//! VESPER_PORT_COMPILER must name the independent Rust compiler.

//! Cargo provides ELF, native linking and the independent BLAKE3 XOF.
//! Vesper drives both processes, selects draws and compares all outcomes.

pub mod support;
use object::{Object, ObjectSymbol};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use vesper_port_harness::COMPILER_ENV;

const SOURCE_ENV: &str = "VESPER_SH7_COVERAGE_SOURCE";
const OBJECT_DIR_ENV: &str = "VESPER_SH7_COVERAGE_DIR";
const BUFFER: &str = "__vesper_fuzz_buffer";
const ENTRY: &str = "__vesper_fuzz_case";
const GENERATED_DRAWS: usize = 128;
const WORDS_PER_DRAW: usize = 5;

fn input(root: &Path, key: &str, default: &str) -> PathBuf {
    let path = root.join(std::env::var_os(key).unwrap_or_else(|| default.into()));
    path.canonicalize()
        .unwrap_or_else(|e| panic!("{key}: {}: {e}", path.display()))
}

fn link(object: &Path, exe: &Path) {
    let bytes = fs::read(object).unwrap_or_else(|e| panic!("{}: {e}", object.display()));
    let file = object::File::parse(&*bytes).expect("invalid coverage object");
    let entry = file.symbol_by_name(ENTRY);
    let buffer = file.symbol_by_name(BUFFER);
    let layout = format!(
        "{:?}\n{:?}\n{:?}\n{}\n{}\n",
        file.format(),
        file.architecture(),
        file.kind(),
        entry.is_some_and(|s| s.is_definition()),
        buffer.as_ref().is_some_and(|s| s.is_definition())
    );
    support::verdict("sh7_coverage_object", layout.as_bytes());
    let size = buffer.expect("validated coverage buffer").size();
    let driver = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sh7_coverage/runner.c");
    let status = Command::new("cc")
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-no-pie",
            "-Wl,-z,noexecstack",
        ])
        .arg(format!("-DBUFFER_BYTES={size}"))
        .arg(driver)
        .arg(object)
        .args(["-lm", "-o"])
        .arg(exe)
        .status()
        .expect("link native coverage runner");
    assert!(status.success(), "link {}: {status}", object.display());
}

fn random_words() -> Vec<u8> {
    let mut hash = blake3::Hasher::new();
    hash.update(b"SH7 coverage differential draws");
    let mut stream = hash.finalize_xof();
    let mut words = Vec::new();
    for _ in 0..(GENERATED_DRAWS * WORDS_PER_DRAW) {
        let mut bytes = [0; size_of::<u64>()];
        stream.fill(&mut bytes);
        writeln!(words, "{}", u64::from_le_bytes(bytes)).unwrap();
    }
    words
}

#[test]
#[ignore = "requires the SH7 coverage objects and independent Rust fuzz-serve"]
fn sh7_coverage_matches_rust() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        panic!("the SH7 coverage probe emits Linux x86-64 objects");
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let reference = input(&root, COMPILER_ENV, "target/port-compiler/vesper");
    let source = input(&root, SOURCE_ENV, "tests/sh7-coverage/case/src/lib.ves");
    let objects = input(&root, OBJECT_DIR_ENV, "target/sh7-check");
    let scratch = tempfile::tempdir().unwrap();
    for (name, object) in [
        ("Math::positive", "positive.o"),
        ("clamp", "coverage.o"),
        ("midpoint", "midpoint.o"),
        ("choose", "choose.o"),
    ] {
        link(&objects.join(object), &scratch.path().join(name));
    }
    let mut command = support::command();
    command
        .env(COMPILER_ENV, reference)
        .env("VESPER_HARNESS_SOURCE", source)
        .env(
            "VESPER_HARNESS_OUTPUT",
            scratch.path().canonicalize().unwrap(),
        );
    support::runner::check(command, "sh7_coverage_matches_rust", &random_words());
    // Forward the receipt through libtest's --show-output capture.
    let receipt = fs::read_to_string(scratch.path().join("evidence")).expect("Anvil evidence");
    println!("{receipt}");
}
