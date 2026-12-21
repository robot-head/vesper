//! Independent Unicode reference observations. The Vesper test checks
//! versions, report fields, all column invariants and both generated files.
#[path = "../common/mod.rs"]
mod common;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;
use trace::Trace;
use unicode_normalization::UnicodeNormalization;

const BINARY: &str = "VESPER_ORACLES_TEST";
const SUITE: &str = "oracles";
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const SAMPLE_END: u64 = 0xff;
const ACUTE: char = '\u{301}';
const SIGMA: char = '\u{3a3}';
const CONFORMANCE: &str = "packages/vesper-std/unicode/conformance";
const CORPUS: &str = "tests/fixtures/ucd/NormalizationTest.txt";
const UCD: &str = "VESPER_UCD_DIR";
const TABLES: [&str; 2] = ["data_norm.ves", "data_case.ves"];
const PACKAGE_SRC: &str = "packages/vesper-std/unicode/src";
const COLUMNS: usize = 5;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(CORPUS)
}

fn samples(c: char) -> [String; 5] {
    [
        c.to_string(),
        format!("{c}{ACUTE}"),
        format!("a{c}"),
        format!("{c}{SIGMA}"),
        format!("{SIGMA}{c}"),
    ]
}

fn scalar_hash(transform: impl Fn(&str) -> String) -> u64 {
    let mut h = FNV_OFFSET;
    let mut fold = |b: u64| h = (h ^ b).wrapping_mul(FNV_PRIME);
    for c in (0..=char::MAX as u32).filter_map(char::from_u32) {
        for s in samples(c) {
            transform(&s).bytes().for_each(|b| fold(u64::from(b)));
            fold(SAMPLE_END);
        }
    }
    h
}

// Use the compiler under test. Both callers observe exactly the same run.
fn report() -> Trace {
    static OUTPUT: OnceLock<Output> = OnceLock::new();
    let output = OUTPUT.get_or_init(|| {
        let dir = tempfile::tempdir().expect("conformance runner directory");
        let exe = dir.path().join("unicode-conformance");
        let built = Command::new(common::vesper())
            .current_dir(root())
            .args(["build", CONFORMANCE, "-o"])
            .arg(&exe)
            .output()
            .expect("run vesper build");
        if !built.status.success() {
            return built;
        }
        Command::new(exe)
            .arg(corpus())
            .output()
            .expect("run unicode-conformance")
    });
    if !output.status.success() {
        eprintln!("{}", String::from_utf8_lossy(&output.stderr));
    }
    let mut trace = Trace::default();
    trace.words(&[u64::from(output.status.success())]);
    trace.bytes(&output.stdout);
    trace
}

#[test]
fn unicode_versions_are_pinned() {
    let mut trace = Trace::default();
    for (major, minor, patch) in [
        unicode_normalization::UNICODE_VERSION,
        char::UNICODE_VERSION,
    ] {
        trace.bytes(&[major, minor, patch]);
    }
    trace.verdict("unicode_versions_are_pinned");
}

#[test]
fn scalar_sweep_matches_rust() {
    let mut trace = report();
    trace.words(&[
        scalar_hash(|s| s.nfc().collect()),
        scalar_hash(|s| s.nfd().collect()),
        scalar_hash(str::to_lowercase),
        scalar_hash(str::to_uppercase),
    ]);
    trace.verdict("scalar_sweep_matches_rust");
}

#[test]
fn normalization_corpus_conforms() {
    let mut trace = report();
    trace.bytes(&std::fs::read(corpus()).unwrap());
    trace.verdict("normalization_corpus_conforms");
}

#[test]
fn rust_conforms_to_the_corpus() {
    let text = std::fs::read_to_string(corpus()).unwrap();
    let mut trace = Trace::default();
    trace.bytes(text.as_bytes());
    for line in text
        .lines()
        .filter(|l| l.starts_with(|c: char| c.is_ascii_hexdigit()))
    {
        for field in line.split(';').take(COLUMNS) {
            let sample: String = field
                .split_whitespace()
                .map(|s| char::from_u32(u32::from_str_radix(s, 16).unwrap()).unwrap())
                .collect();
            trace.bytes(sample.as_bytes());
            trace.bytes(sample.nfc().collect::<String>().as_bytes());
            trace.bytes(sample.nfd().collect::<String>().as_bytes());
        }
    }
    trace.verdict("rust_conforms_to_the_corpus");
}

#[test]
fn unicode_tables_are_generated() {
    let Some(ucd) = std::env::var_os(UCD) else {
        eprintln!("Set {UCD} to check table freshness");
        return;
    };
    let output = tempfile::tempdir().unwrap();
    let status = Command::new(env!("CARGO_BIN_EXE_unicode_tables"))
        .arg(ucd)
        .arg(output.path())
        .status()
        .expect("run unicode_tables");
    let mut trace = Trace::default();
    trace.words(&[u64::from(status.success())]);
    for table in TABLES {
        trace.bytes(&std::fs::read(root().join(PACKAGE_SRC).join(table)).unwrap());
        trace.bytes(&std::fs::read(output.path().join(table)).unwrap());
    }
    trace.verdict("unicode_tables_are_generated");
}
