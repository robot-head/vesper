//! Exercise generated Rust bindings against the real package object.
//! Cargo and Bazel use the same Vesper ABI consumer.
#[path = "../../../../tests/integration/host/runner.rs"]
mod runner;

use vesper_port_build::{rect_perimeter, square_plus_triple};

fn verdict(name: &str, observations: String) {
    let command = runner::command("VESPER_HARNESS_TEST", "port-harness");
    runner::check(command, name, observations.as_bytes());
}

#[test]
fn dependency_modules_are_linked() {
    verdict(
        "dependency_modules_are_linked",
        format!(
            "{:?}\n{:?}\n",
            square_plus_triple(5),
            square_plus_triple(-2)
        ),
    );
}

#[test]
fn root_package_modules_are_linked() {
    verdict(
        "root_package_modules_are_linked",
        format!("{:?}\n", rect_perimeter(3, 4)),
    );
}

#[test]
fn failures_cross_the_package_boundary() {
    verdict(
        "failures_cross_the_package_boundary",
        format!("{:?}\n", square_plus_triple(i64::MAX)),
    );
}
