#[path = "../../../../tests/integration/host/runner.rs"]
pub mod runner;

pub fn command() -> std::process::Command {
    runner::command("VESPER_HARNESS_TEST", "port-harness")
}

pub fn verdict(name: &str, data: &[u8]) {
    runner::check(command(), name, data);
}
