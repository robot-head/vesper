//! Resolve Cargo/Bazel inputs. Vesper assembles the scanner, invokes the
//! checked-facts provider, generates the certificate and replays Lean.
#[path = "../common/mod.rs"]
mod common;
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

use std::path::{Path, PathBuf};

const BINARY: &str = "VESPER_SCANNER_TEST";
const SUITE: &str = "scanner";
const GENERATOR: &str = env!("CARGO_BIN_EXE_scanner_vc");
const COMPILER: &str = "VESPER_COMPILER";
const LEAN: &str = "VESPER_LEAN";
const REPOSITORY: &str = "VESPER_REPO";
const TOOL: &str = "VESPER_SCANNER_GENERATOR";

fn executable(path: &Path) -> PathBuf {
    if path.components().count() == 1
        && let Some(found) = common::which(path)
    {
        return std::path::absolute(found).unwrap();
    }
    std::path::absolute(path).unwrap()
}

fn scanner(test: &str) {
    let mut command = runner::command(BINARY, SUITE);
    let compiler = std::env::var_os(COMPILER)
        .or_else(|| std::env::var_os("VESPER_PORT_COMPILER"))
        .map(PathBuf::from)
        .unwrap_or_else(runner::compiler);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    command
        .env(REPOSITORY, std::fs::canonicalize(root).unwrap())
        .env(COMPILER, executable(&compiler))
        .env(TOOL, executable(Path::new(GENERATOR)));
    if let Some(path) = std::env::var_os(LEAN) {
        command.env(LEAN, executable(Path::new(&path)));
    }
    runner::check(command, test, &[]);
}

#[test]
fn scanner_bounds_and_eof_follow_from_the_typed_package() {
    scanner("scanner_bounds_and_eof_follow_from_the_typed_package");
}

#[test]
fn changing_punctuation_to_overrun_the_source_is_rejected() {
    scanner("changing_punctuation_to_overrun_the_source_is_rejected");
}
