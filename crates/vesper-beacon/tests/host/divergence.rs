//! Keep libtest selectors stable while Anvil launches the edited binaries.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const BINARY: &str = "VESPER_BEACON_TEST";

#[test]
fn each_divergent_module_fails_its_tests() {
    let mut command = runner::command(BINARY, "beacon");
    let executable = command.get_program().to_owned();
    command.env(BINARY, executable);
    if std::env::var_os("TEST_TMPDIR").is_none() {
        command.env("TEST_TMPDIR", std::env::temp_dir());
    }
    runner::check(command, "divergence", &[]);
}
