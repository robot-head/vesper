//! Under `vesper-port`, compile the Vesper port, the package `packages/vesper-warp-shard`, into a static
//! library and check the committed binding (see tools/warp-oracles/port-harness/src/lib.rs).

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let port = vesper_port_harness::Port::new("shard", "../../../packages/vesper-warp-shard")
        .binding("port/binding.rs")
        .rust_types("crate::port::types");
    #[cfg(feature = "vesper-port-divergent")]
    let port = DIVERGENT_EDITS
        .iter()
        .fold(port, |port, (from, to)| port.edit(from, to));
    port.build();
}

/// One deliberate bug per module. Each
/// must make its module's tests fail.
#[cfg(feature = "vesper-port-divergent")]
const DIVERGENT_EDITS: &[(&str, &str)] = &[
    // kernels: the scalar equality mask drops lane 15.
    (
        "                if widen_u64(v) == key {",
        "                if widen_u64(v) == key && i < 15 {",
    ),
    // table: a next packet number of 2^62 + 1 is accepted.
    (
        "    if s.next_tx_pn > PN_LIMIT {",
        "    if s.next_tx_pn > wrapping_add(PN_LIMIT, 1) {",
    ),
    // batch: a cwnd update is ignored.
    (
        "                if (cwnd_set & bit(l)) != 0 {",
        "                if (cwnd_set & bit(l)) == 65536 {",
    ),
    // rss: the Toeplitz hash skips the first input byte.
    (
        "    for i in 0..n {\n        let byte = match input.try_get(i) {\n            Option::Some(b) => widen_u64(b),\n            Option::None => 0,\n        };\n        h = h",
        "    for i in 1..n {\n        let byte = match input.try_get(i) {\n            Option::Some(b) => widen_u64(b),\n            Option::None => 0,\n        };\n        h = h",
    ),
];
