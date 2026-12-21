//! Cargo provides the resolved graph. The Vesper consumer traverses
//! it and performs the deliberate dependency substitution.
mod support;

fn metadata(name: &str) {
    if std::env::var_os("CARGO").is_none() && std::env::var_os("TEST_SRCDIR").is_some() {
        eprintln!("No Cargo graph (Bazel checks :compiler_closure_has_no_ports)");
        return;
    }
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = std::process::Command::new(cargo)
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(["metadata", "--format-version", "1", "--locked"])
        .output()
        .expect("cargo metadata");
    assert!(
        output.status.success(),
        "cargo metadata failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    support::verdict(name, &output.stdout);
}

#[test]
fn normal_and_build_closures_match_the_port_inventory() {
    metadata("normal_and_build_closures_match_the_port_inventory");
}

#[test]
fn guard_rejects_a_substituted_port() {
    metadata("guard_rejects_a_substituted_port");
}
