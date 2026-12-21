//! Keep binary command output in temporary files. The Vesper side opens
//! each file and checks the two exit codes and complete byte streams.
use super::{Backend, decision};
use serde_json::{Value, json};
use std::process::{Command, Output};

pub use super::support::runner;

pub const SURFACE: &str = "surface";
pub const OPTION: &str = "required";
pub const LINK: &str = "link";
pub const INVALID: &str = "invalid";
pub const CHECK: &str = "checkpoint";
pub const FOREIGN: &str = "foreign";
pub const ASSEMBLE: &str = "assemble";
pub const DECLINE: &str = "decline";
pub const FISSION: &str = "fission";
pub const IMAGE: &str = "image";
pub const ARGUMENTS: &str = "arguments";

pub const VERIFY: &str = "verify";
pub const SCRIPT: &str = "script";
pub const JIT: &str = "jit";
pub const EMBED: &str = "embed";
pub const STD: &str = "standard";
pub const SANDBOX: &str = "sandbox";
pub const SIM: &str = "sim";
pub const SUCCESS: &str = "success";
pub const CORPUS: &str = "corpus";
pub const COMPARE: &str = "compare";
pub const STDOUT: &str = "stdout";
pub const STDOUT_UNIT: &str = "stdout_unit";
pub const MAIN: &str = "main";
pub const UNIT: &str = "unit";

pub fn command() -> Command {
    static EXE: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
    runner::command_for("VESPER_EXECUTABLE_TEST", "port-executable", &EXE)
}

pub fn verdict(name: &str, data: &[u8]) {
    runner::check(command(), name, data);
}

pub fn matches(name: &str, data: Value) -> bool {
    decision::comparison(name, decision::request(command(), name, data))
}

pub fn declined(output: &Output, case: &str) -> bool {
    matches(
        "command_decline",
        json!({
            "case": case, "backend": Backend::from_environment().unwrap().name(),
            "message": String::from_utf8_lossy(&output.stderr),
        }),
    )
}

pub fn count(case: &str, compared: usize, total: usize) {
    verdict(
        "command_count",
        &serde_json::to_vec(&json!({
            "case": case, "compared": compared, "total": total,
        }))
        .unwrap(),
    );
}

pub fn answers(case: &str, actual: &Output, reference: &Output) -> Result<(), String> {
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let save = |name: &str, data: &[u8]| {
        let path = temp.path().join(name);
        std::fs::write(&path, data).map_err(|e| e.to_string())?;
        Ok::<_, String>(path)
    };
    if matches(
        "command_answers",
        json!({
            "case": case,
            "actual": actual.status.code(),
            "reference": reference.status.code(),
            "out": save("actual.out", &actual.stdout)?,
            "err": save("actual.err", &actual.stderr)?,
            "expected_out": save("reference.out", &reference.stdout)?,
            "expected_err": save("reference.err", &reference.stderr)?,
        }),
    ) {
        Ok(())
    } else {
        Err(format!(
            "{case}: candidate {actual:?}, reference {reference:?}"
        ))
    }
}

pub fn contents(case: &str, actual: &[u8], reference: &[u8]) {
    let temp = tempfile::tempdir().unwrap();
    let first = temp.path().join("first");
    let second = temp.path().join("second");
    std::fs::write(&first, actual).unwrap();
    std::fs::write(&second, reference).unwrap();
    verdict(
        "command_contents",
        &serde_json::to_vec(&json!({
            "case": case, "first": first, "second": second,
        }))
        .unwrap(),
    );
}

pub fn summary(compared: usize, total: usize, failures: &[String]) {
    for failure in failures {
        eprintln!("{failure}");
    }
    verdict(
        "command_summary",
        &serde_json::to_vec(&json!({
            "compared": compared, "total": total, "failures": failures.len(),
        }))
        .unwrap(),
    );
}

pub fn build(
    case: &str,
    output: &Output,
    prefix: &[u8],
    object: Option<&std::path::Path>,
) -> Result<(), String> {
    if matches(
        "command_build",
        json!({
            "case": case,
            "status": output.status.code(),
            "stdout": String::from_utf8_lossy(&output.stdout),
            "stderr": String::from_utf8_lossy(&output.stderr),
            "verification": String::from_utf8_lossy(prefix),
            "object": object,
        }),
    ) {
        Ok(())
    } else {
        Err(format!("unexpected {case} build outcome: {output:?}"))
    }
}

pub fn library(
    case: &str,
    actual: &Output,
    reference: &Output,
    stdout: &str,
    expected: &str,
    object: &std::path::Path,
) -> Result<(), String> {
    let bytes = std::fs::metadata(object).map_err(|e| e.to_string())?.len();
    if matches(
        "command_build",
        json!({
            "case": case,
            "status": actual.status.code(),
            "reference": reference.status.code(),
            "stdout": stdout,
            "expected": expected,
            "stderr": String::from_utf8_lossy(&actual.stderr),
            "bytes": bytes,
        }),
    ) {
        Ok(())
    } else {
        Err(format!(
            "library build: {actual:?}, reference {reference:?}"
        ))
    }
}

pub fn fission(label: &str, actual: &Output, reference: &Output) -> bool {
    matches(
        "command_fission",
        json!({
            "label": label, "actual": actual.status.code(), "reference": reference.status.code(),
            "output": String::from_utf8_lossy(&actual.stdout),
            "expected": String::from_utf8_lossy(&reference.stdout),
        }),
    )
}

pub fn same_files(actual: &std::path::Path, reference: &std::path::Path) -> Result<(), String> {
    if decision::matches("builder_files", json!({"first":actual,"second":reference})) {
        Ok(())
    } else {
        Err(format!(
            "different or empty files: {} and {}",
            actual.display(),
            reference.display()
        ))
    }
}
