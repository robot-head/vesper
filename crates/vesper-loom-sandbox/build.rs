/// Cargo's compiler and target variables.
const RUSTC: &str = "RUSTC";
const TARGET: &str = "TARGET";
/// Read by `src/shim.rs` through `env!`, which takes only a literal, so the
/// names are spelled there too.
const SHIM_RUSTC: &str = "VESPER_SHIM_RUSTC";
const SHIM_TARGET: &str = "VESPER_SHIM_TARGET";
/// Marks a value that could not be determined; the runner treats it as a
/// missing part of its identity.
const UNKNOWN: &str = "unknown";

/// Records the compiler and target that built the shim, which the macro
/// runner binds into its execution keys.
fn record_toolchain() {
    let rustc = std::env::var(RUSTC)
        .ok()
        .and_then(|r| std::process::Command::new(r).arg("-vV").output().ok())
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|t| {
            t.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .collect::<Vec<_>>()
                .join("; ")
        });
    println!(
        "cargo:rustc-env={SHIM_RUSTC}={}",
        rustc.unwrap_or_else(|| UNKNOWN.into())
    );
    println!(
        "cargo:rustc-env={SHIM_TARGET}={}",
        std::env::var(TARGET).unwrap_or_else(|_| UNKNOWN.into())
    );
    println!("cargo:rerun-if-env-changed={RUSTC}");
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    record_toolchain();
    println!("cargo:rustc-check-cfg=cfg({})", vesper_port_harness::CFG);
    if std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        return;
    }
    vesper_port_harness::Port::new("loom_sandbox", "vesper")
        .binding("port/binding.rs")
        .build();
}
