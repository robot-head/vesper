//! Under `vesper-port`, compile the Vesper library `tcp`, the package `packages/vesper-warp-tcp`,
//! into a static library and check the committed binding (see
//! tools/warp-oracles/port-harness/src/lib.rs).
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let port = vesper_port_harness::Port::new("tcp", "../../../packages/vesper-warp-tcp")
        .binding("port/binding.rs")
        .rust_types("crate::ported::types");
    #[cfg(feature = "vesper-port-divergent")]
    let port = {
        // One module at a time (`VESPER_TCP_DIVERGE=seq`), or all.
        println!("cargo:rerun-if-env-changed=VESPER_TCP_DIVERGE");
        let only = std::env::var("VESPER_TCP_DIVERGE").ok();
        DIVERGENT_EDITS
            .iter()
            .filter(|(module, _, _)| only.as_deref().is_none_or(|m| m == *module))
            .fold(port, |port, (_, from, to)| port.edit(from, to))
    };
    port.build();
}

/// The divergence check: one wrong line per ported module. Each must make the tests that cover its module fail.
#[cfg(feature = "vesper-port-divergent")]
const DIVERGENT_EDITS: &[(&str, &str, &str)] = &[
    // seq.rs: `>=` in sequence space becomes `>`.
    ("seq", "    sn_diff(a, b) >= 0\n", "    sn_diff(a, b) > 0\n"),
    // rtt.rs: RTTVAR starts at R instead of R/2.
    (
        "rtt",
        "        e.rttvar_ns = r_ns / 2;\n",
        "        e.rttvar_ns = r_ns;\n",
    ),
    // cc.rs: NewReno halves to a single segment floor.
    (
        "cc",
        "    cc.ssthresh = max32(cc.cwnd / 2, cc.mss *% 2);\n    cc.cwnd = cc.ssthresh;",
        "    cc.ssthresh = max32(cc.cwnd / 2, cc.mss);\n    cc.cwnd = cc.ssthresh;",
    ),
    // wire.rs: the IPv4 pseudo-header sums protocol 0 instead of 6.
    (
        "wire",
        "words16_32(dst)) +% IPPROTO_TCP)",
        "words16_32(dst)) +% 0)",
    ),
    // conn.rs: the duplicate-ACK threshold drops from 3 to 2.
    (
        "conn",
        "fn dup_thresh() -> u32 { 3 }",
        "fn dup_thresh() -> u32 { 2 }",
    ),
];
