//! Under `vesper-port`, compile the Vesper port, the package `packages/vesper-warp-wheel`, into a static
//! library and check the committed binding (see tools/warp-oracles/port-harness/src/lib.rs).

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let port = vesper_port_harness::Port::new("wheel", "../../../packages/vesper-warp-wheel")
        .binding("port/binding.rs")
        .rust_types("crate");
    #[cfg(feature = "vesper-port-divergent")]
    let port = DIVERGENT_EDITS
        .iter()
        .fold(port, |port, (from, to)| port.edit(from, to));
    port.build();
}

/// One deliberate bug per ported module. Each
/// must make its module's tests fail.
#[cfg(feature = "vesper-port-divergent")]
const DIVERGENT_EDITS: &[(&str, &str)] = &[
    // wheel: an entry fires 1 ns early.
    (
        "        if deadline > self.now_ns {",
        "        if deadline > wrapping_add(self.now_ns, 1) {",
    ),
    // leases: packet number 2^62 is accepted.
    (
        "        if pn >= max_packet_number() {",
        "        if pn > max_packet_number() {",
    ),
    // edt: an EDT exactly at the horizon is refused.
    (
        "    if edt_ns > saturating_add(now_ns, q.horizon_ns) {",
        "    if edt_ns >= saturating_add(now_ns, q.horizon_ns) {",
    ),
    // clock: moving back by 1 ns is accepted.
    (
        "    if requested_ns < now_ns {",
        "    if requested_ns < wrapping_sub(now_ns, 1) {",
    ),
];
