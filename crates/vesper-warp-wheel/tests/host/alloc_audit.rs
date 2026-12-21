//! Provide the exact Vesper source linked by the wheel build. Anvil
//! checks allocations and reachability using the Vesper lexer.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

const BINARY: &str = "VESPER_WHEEL_TEST";
const SUITE: &str = "wheel";

fn audit(case: &str) {
    let parts = [
        include_str!("../../vesper/src/types.ves"),
        include_str!("../../vesper/src/util.ves"),
        include_str!("../../vesper/src/wheel.ves"),
        include_str!("../../vesper/src/wheel_lists.ves"),
        include_str!("../../vesper/src/wheel_api.ves"),
        include_str!("../../vesper/src/leases.ves"),
        include_str!("../../vesper/src/edt.ves"),
        include_str!("../../vesper/src/clock.ves"),
    ];
    runner::check(
        runner::command(BINARY, SUITE),
        case,
        parts.join("\n").as_bytes(),
    );
}

#[test]
fn steady_state_vesper_paths_never_allocate() {
    audit("steady");
}

#[test]
fn the_audit_flags_the_allocating_functions() {
    audit("allocates");
}
