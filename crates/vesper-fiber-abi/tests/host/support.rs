#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

pub fn verdict(name: &str, observations: &str) {
    bytes(name, observations.as_bytes());
}

pub fn bytes(name: &str, observations: &[u8]) {
    let command = runner::command("VESPER_FIBER_TEST", "fiber-host");
    runner::check(command, name, observations);
}
