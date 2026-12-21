//! A port builder on the native runner. The builder is either the component
//! `port-builder.wasm` or the threaded core module
//! (`//:port_builder_threaded`); both generate code with the native
//! backend inside the guest. The object must be deterministic, and when the
//! component is named it must equal the one the component path builds under
//! the Wasmtime CLI.
//!
//! The builders are inputs the Bazel graph builds (the port-builder Stage 2
//! output), so the test names them by environment variable and does nothing
//! when `VESPER_PORT_BUILDER` is not set. Under Bazel the `builder` test of
//! this crate sets it to the threaded builder and the composed one.
mod verdict;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use vesper_stage2_runner::component::first_core_module;
use vesper_stage2_runner::{RunOptions, run};

/// The threaded port builder core module.
const BUILDER_ENV: &str = "VESPER_PORT_BUILDER";
/// The port builder component, run under the Wasmtime CLI.
const COMPOSED_ENV: &str = "VESPER_PORT_BUILDER_COMPOSED";
/// A `wasmtime` CLI that runs the composed builder; `wasmtime` on the PATH
/// when it is not set (Bazel puts the pinned one there).
const WASMTIME_ENV: &str = "VESPER_WASMTIME";
const WASMTIME_DEFAULT: &str = "wasmtime";
/// Keep the relative paths in the port's Loom.toml valid inside the preopen.
const PORT_PACKAGES: &[&str] = &[
    "packages/vesper-aegis",
    "packages/vesper-crypto",
    "packages/vesper-vault",
];
const PORT_LIBRARY: &str = "aegis";
const TARGET: &str = "x86_64-unknown-linux-gnu";
const GUEST_WORK: &str = "/w";
const GUEST_PACKAGE: &str = "/w/vesper-aegis";
const STATUS_FILE: &str = "vesper_aegis.status";
/// The builder's heap, in 64 KiB pages (the port builder's setting).
const HEAP_PAGES: &str = "131072";
const HEAP_ENV: &str = "VESPER_STAGE2_HEAP_PAGES";
/// Wasmtime's address-space reservation for the builder's memory.
const MEMORY_RESERVATION: u64 = 16 << 30;
const CASE: &str = "the_builder_object_is_deterministic_and_matches_the_component_path";

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

fn fresh(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "vesper-stage2-runner-builder-{}-{tag}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    let root = repo();
    let out = Command::new("cp")
        .arg("-rL")
        .args(PORT_PACKAGES.iter().map(|p| root.join(p)))
        .arg(&d)
        .status()
        .unwrap();
    assert!(out.success(), "copy port packages");
    d
}

fn builder_args() -> Vec<String> {
    let object = format!("{GUEST_WORK}/{PORT_LIBRARY}.o");
    let iface = format!("{GUEST_WORK}/{PORT_LIBRARY}.iface");
    let binding = format!("{GUEST_WORK}/{PORT_LIBRARY}.binding");
    let status = format!("{GUEST_WORK}/{STATUS_FILE}");
    [
        "port-builder",
        GUEST_PACKAGE,
        PORT_LIBRARY,
        TARGET,
        &object,
        &iface,
        &binding,
        &status,
    ]
    .map(String::from)
    .to_vec()
}

fn on_runner(builder: &[u8], tag: &str, trace: &mut String) -> PathBuf {
    let dir = fresh(tag);
    let core = first_core_module(builder).expect("the builder holds a core module");
    let opts = RunOptions {
        args: builder_args(),
        env: vec![(HEAP_ENV.into(), HEAP_PAGES.into())],
        dirs: vec![(dir.clone(), GUEST_WORK.into())],
        memory_reservation: Some(MEMORY_RESERVATION),
        ..RunOptions::default()
    };
    let report = run(core, &opts).expect("the builder runs");
    writeln!(trace, "{}\n{}", report.exit, dir.display()).unwrap();
    dir
}

#[test]
fn the_builder_object_is_deterministic_and_matches_the_component_path() {
    let Ok(builder) = std::env::var(BUILDER_ENV) else {
        eprintln!("skipped: {BUILDER_ENV} is not set");
        return;
    };
    let bytes = std::fs::read(builder).unwrap();
    let mut trace = String::new();
    let first = on_runner(&bytes, "a", &mut trace);
    let second = on_runner(&bytes, "b", &mut trace);

    let Ok(composed) = std::env::var(COMPOSED_ENV) else {
        verdict::check(CASE, trace.as_bytes());
        let _ = std::fs::remove_dir_all(first);
        let _ = std::fs::remove_dir_all(second);
        return;
    };
    let wasmtime = std::env::var(WASMTIME_ENV).unwrap_or_else(|_| WASMTIME_DEFAULT.into());
    let reference = fresh("ref");
    let mut cmd = Command::new(wasmtime);
    // The sandbox cannot write Wasmtime's per-user cache, and a cached
    // compile would hide the cold cost.
    cmd.arg("run")
        .args(["-C", "cache=n"])
        .arg("-O")
        .arg(format!("memory-reservation={MEMORY_RESERVATION}"))
        .arg("--env")
        .arg(format!("{HEAP_ENV}={HEAP_PAGES}"))
        .arg("--dir")
        .arg(format!("{}::{GUEST_WORK}", reference.display()))
        .arg("--argv0")
        .arg("port-builder")
        .arg(composed);
    cmd.args(&builder_args()[1..]);
    let status = cmd.status().unwrap();
    writeln!(
        trace,
        "{}\n{}",
        status.code().unwrap_or(-1),
        reference.display()
    )
    .unwrap();
    verdict::check(CASE, trace.as_bytes());
    for dir in [first, second, reference] {
        let _ = std::fs::remove_dir_all(dir);
    }
}
