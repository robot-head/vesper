//! Rust exposes the public highlighter API. Vesper checks each observation
//! under the corresponding libtest case name.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const PREBUILT: &str = "VESPER_HIGHLIGHT_TEST";
const SUITE: &str = "highlight";

pub fn check(name: &str, trace: &[u8]) {
    runner::check(runner::command(PREBUILT, SUITE), name, trace);
}
