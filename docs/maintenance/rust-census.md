# Rust census

Run `aspect maintenance rust-census` to generate this report. Update crate
status and speed measurements in [the census task](../../.aspect/rust-census.axl).

The tracked `.rs` files under `crates/` contain **39,316** lines in total.
Of these, **17,930** count as non-test Rust. The non-test count skips blank
lines, `//` comments, `#[cfg(test)]` items, files ending in `tests.rs`,
and the `tests`, `benches`, `examples` and `target` directories.

## Totals by class

| Class | Purpose | Non-test lines | All lines |
|---|---|--:|--:|
| `shim` | C ABI for a vetted Rust library | 1,462 | 3,000 |
| `diverse` | Independent implementation for verification or testing | 15,359 | 34,113 |
| `infra` | Rust bindings and port comparison infrastructure | 1,109 | 2,203 |
| `vesper` | Vesper implementation with no Rust sources | 0 | 0 |

## Crates

| Directory | Non-test lines | All lines | Class | Contents |
|---|--:|--:|---|---|
| [`vesper-oracles`](../../crates/vesper-oracles) | 13,250 | 29,928 | `diverse` | Reference implementations for differential tests |
| [`vesper-codegen-verified`](../../crates/vesper-codegen-verified) | 2,109 | 4,185 | `diverse` | Bootstrap verification and independent code generation checks |
| [`vesper-crypto-sys`](../../crates/vesper-crypto-sys) | 1,462 | 3,000 | `shim` | Cryptographic primitives behind the C ABI |
| [`vesper-port-abi`](../../crates/vesper-port-abi) | 1,109 | 2,203 | `infra` | Runtime types for generated Rust bindings and the test oracles |
| [`vesper-ignis`](../../crates/vesper-ignis) | 0 | 0 | `vesper` | Planner and recorder in `vesper/`, replay fixtures in `replay/` |
| [`vesper-ignis-shader`](../../crates/vesper-ignis-shader) | 0 | 0 | `vesper` | Shader tools in `vesper/` and compiler guest in `guest/` |
| [`vesper-ignis-vulkan`](../../crates/vesper-ignis-vulkan) | 0 | 0 | `vesper` | Renderer and device bindings in `vesper/`, fixtures in `goldens/` |
| [`vesper-loom-sandbox`](../../crates/vesper-loom-sandbox) | 0 | 0 | `vesper` | Limits, guest paths, transport and quotation checks in `vesper/` |

## Recorded benchmarks

Ratios give Vesper time divided by Rust time. Lower values are faster.

### `vesper-ignis`

The recorded planner ratios range from 0.68x to 3.1x.

### `vesper-ignis-shader`

Request validation takes 3.99x, SPIR-V checks 1.22x, reflected stage checks 2.41x and bundle assembly 4.50x. Wire verification takes 0.13x with parsed reflection and 2.52x with JSON parsing. Bundle decoding takes 2.410x. A 4 KiB request key takes 28.274x and a 64 KiB cache check takes 135.759x. WGSL translation against Naga takes 0.487x on Stage 2 and 0.236x with the reference compiler for 13 compute entries. With loops and continuing blocks the ratios for 14 entries are 0.478x and 0.229x (0.465x and 0.233x in a second run).

### `vesper-loom-sandbox`

Guest path validation takes 0.199x, token validation 2.190x and transport checks 6.690x. Quotation sizing takes 29.400x, invocation checks 1.788x, outcome checks 1.793x and unpacking 1.173x.
