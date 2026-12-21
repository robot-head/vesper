//! Preserve libtest's selectors while sending the observed runner output
//! to the Vesper suite for comparison.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const PREBUILT: &str = "VESPER_STAGE2_RUNNER_TEST";
const SUITE: &str = "stage2-runner";

pub fn check(name: &str, observations: &[u8]) {
    runner::check(runner::command(PREBUILT, SUITE), name, observations);
}
