//! Pass the two compiler paths and fixture tree to Anvil.
use super::{Backend, crate_dir, observation};
use std::path::Path;

pub(super) fn check(exe: &Path, compiler: &Path) {
    const FIXTURES: &str = "../../tests/fixtures";
    let scratch = tempfile::tempdir().unwrap();
    let mut command = observation::command();
    command
        .env("VESPER_HARNESS_CANDIDATE", exe)
        .env("VESPER_HARNESS_REFERENCE", compiler)
        .env(
            "VESPER_HARNESS_OUTPUT",
            std::fs::canonicalize(scratch.path()).unwrap(),
        )
        .env(
            "VESPER_HARNESS_FIXTURES",
            std::fs::canonicalize(crate_dir().join(FIXTURES)).unwrap(),
        )
        .env(
            "VESPER_HARNESS_BACKEND",
            Backend::from_environment().unwrap().name(),
        );
    observation::runner::check(command, "package_jit", &[]);
}
