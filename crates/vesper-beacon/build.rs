//! Link the Vesper implementation and validate its generated bindings.
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-check-cfg=cfg({})", vesper_port_harness::CFG);
    let port = vesper_port_harness::Port::new("beacon", "vesper")
        .binding("port/binding.rs")
        .rust_types("crate::port");
    #[cfg(feature = "vesper-port-divergent")]
    let port = EDITS
        .iter()
        .fold(port, |port, (from, to)| port.edit(from, to));
    port.build();
}

/// The divergence checks, one per ported module (mirrored in BUILD.bazel
/// and checked by the Anvil divergence suite).
#[cfg(feature = "vesper-port-divergent")]
const EDITS: &[(&str, &str)] = &[
    // histogram.rs: the last bin of each octave lands in the next octave.
    (
        "    let sub = wrapping_shr_u64(value, shift) -% OCTAVE_BINS;",
        "    let sub = wrapping_shr_u64(value, shift) -% (OCTAVE_BINS -% 1);",
    ),
    // exponential.rs: the window keeps only half the buckets it may.
    ("if span <= EXP_BUCKETS {", "if span <= 80 {"),
    // traceparent.rs: uppercase hex letters are accepted.
    (
        "} else if c >= Ascii::LowerA && c <= Ascii::LowerF {",
        "} else if (c >= Ascii::LowerA && c <= Ascii::LowerF) || (c >= 65 && c <= 70) {",
    ),
    // spans.rs: a child may get its imported parent's span ID.
    (
        "            if p.span_id == id {",
        "            if p.span_id == 0 {",
    ),
];
