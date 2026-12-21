//! Cargo and Bazel run the same Vesper program on the native observations.
#[path = "../../../../tests/integration/host/trace.rs"]
pub(crate) mod trace;

use std::fs;
use std::path::{Path, PathBuf};
pub use trace::Trace;

const BINARY: &str = "VESPER_TEMPEST_VERDICT";
const SUITE: &str = "tempest";
const REPLICA_NAME: &str = env!("CARGO_BIN_EXE_vesper-tempest");

/// The replica executable's path. Under Bazel the name has no directory and
/// is found on `PATH`, which the Vesper coordinator does not search.
pub fn replica() -> PathBuf {
    let name = Path::new(REPLICA_NAME);
    if name.components().count() > 1 {
        return fs::canonicalize(name).unwrap();
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap())
        .map(|dir| dir.join(name))
        .find(|candidate| candidate.is_file())
        .map(|path| fs::canonicalize(path).unwrap())
        .unwrap_or_else(|| panic!("no {REPLICA_NAME} on PATH"))
}
