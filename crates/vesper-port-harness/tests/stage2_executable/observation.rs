//! Keep binary command output in temporary files. The Vesper side opens
//! each file and checks the two exit codes and complete byte streams.
use super::decision;
use serde_json::{Value, json};
use std::process::{Command, Output};

pub use super::support::runner;

pub const CHECK: &str = "checkpoint";
pub const FISSION: &str = "fission";
pub const IMAGE: &str = "image";
pub const SUCCESS: &str = "success";
pub const COMPARE: &str = "compare";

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
