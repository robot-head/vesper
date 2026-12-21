//! Bazel half of the dependency guard (see BUILD.bazel and
//! tests/integration/port-harness/src/closure_guard.ves). Each file lists the
//! `vesper_port_object` targets a `genquery` finds in a dependency closure.
fn ports(var: &str) -> Vec<String> {
    let path = std::env::var(var).unwrap_or_else(|_| panic!("{var} is not set"));
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{path}: {e}"))
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect()
}

#[test]
fn linked_rust_and_verified_backend_link_no_port_object() {
    for var in ["PORTS_IN_NATIVE_LINK", "PORTS_IN_CODEGEN_VERIFIED"] {
        assert_eq!(
            ports(var),
            Vec::<String>::new(),
            "{var}: unexpected port object in the dependency closure"
        );
    }
}

#[test]
fn the_fiber_abi_links_exactly_the_pulse_objects() {
    let mut fiber = ports("PORTS_IN_FIBER_ABI");
    let mut pulse = ports("PORTS_IN_PULSE");
    let package = "//crates/vesper-pulse:";
    assert!(pulse.iter().all(|label| label.starts_with(package)));
    assert!(
        pulse
            .iter()
            .any(|label| label == "//crates/vesper-pulse:pulse_vesper")
    );
    pulse.sort();
    fiber.sort();
    assert_eq!(fiber, pulse);
}

#[test]
fn the_query_finds_a_port_outside_the_closure() {
    let mut found = ports("PORTS_IN_BEACON_ARROW");
    found.sort();
    assert_eq!(
        found,
        [
            "//crates/vesper-beacon-arrow:beacon_arrow_vesper",
            "//crates/vesper-beacon:beacon_vesper",
        ]
    );
}
