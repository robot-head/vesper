//! Build the Vesper server of the WebTransport peer check (the Loom package
//! in packages/vesper-prism-warp-peer) and generate its binding, which
//! `tests/warp_peer.rs` includes. No binding is committed, so any compiler
//! that builds the package works.
use std::path::PathBuf;

/// The library name, which also prefixes its symbols and generated files.
const LIBRARY: &str = "h3_peer";

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    vesper_port_harness::Port::new(LIBRARY, "../../../packages/vesper-prism-warp-peer").build();
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR"));
    let generated = out.join(format!("vesper_{LIBRARY}_binding.rs"));
    let text = std::fs::read_to_string(&generated).expect("the generated binding");
    // `include!` takes no inner attributes; the test sets them on its module.
    let included: String = text
        .lines()
        .filter(|line| !line.starts_with("#!["))
        .flat_map(|line| [line, "\n"])
        .collect();
    std::fs::write(out.join("peer_binding.rs"), included).expect("write the binding");
}
