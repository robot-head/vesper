//! Keep libtest selectors stable while Anvil launches the edited binaries.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const BINARY: &str = "VESPER_WHEEL_TEST";

fn check(key: &str) {
    let mut command = runner::command(BINARY, "wheel");
    let executable = command.get_program().to_owned();
    command.env(BINARY, executable);
    if std::env::var_os("TEST_TMPDIR").is_none() {
        command.env("TEST_TMPDIR", std::env::temp_dir());
    }
    runner::check(command, key, &[]);
}

#[test]
fn divergent_clock_is_detected() {
    check("VESPER_WHEEL_DIVERGENT_WHEEL_TEST");
}

#[test]
fn divergent_wheel_is_detected() {
    check("VESPER_WHEEL_DIVERGENT_MODEL_TEST");
}

#[test]
fn divergent_leases_and_edt_are_detected() {
    check("VESPER_WHEEL_DIVERGENT_LAYERS_TEST");
}
