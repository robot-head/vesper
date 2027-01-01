# Vesper vs. Release Rust Performance Parity Suite

`tools/rust-parity-bench` measures Vesper native codegen performance against maximally optimized Release Rust across 25 deterministic workloads spanning 8 language and runtime domains.

## Layout

- `vesper/` — `@vesper-bench/rust-parity` executable package compiled natively with `vesper build --simple` (default AST+IR optimizations) and `vesper build --simple --no-opt`.
- `rust/` — standalone Cargo package (`opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`, `-C target-cpu=native`) providing `rust-parity-bench` and the interleaved ABBA/BAAB statistical harness `parity-runner`.
- `dashboard/index.html` — self-contained, zero-CDN interactive parity dashboard stamped by `parity-runner`.
- `dashboard/latest-results.json` — structured JSON report containing host metadata, build metrics, domain geometric means, 95% exact binomial confidence intervals, and per-epoch timings.

## Domains and Workloads (25 Total)

1. **Scalar & control flow** (`scalar`): `checked_arith`, `modular_bitmix`, `branch_recursion`
2. **Floating-point & numerical** (`numeric`): `f64_nbody`, `f64_matmul_fma`, `jacobi_stencil_1d`
3. **Ownership, projections & FIP** (`ownership`): `disjoint_projections`, `fip_tree_rewrite`, `linear_raii_guards`
4. **Algebraic effects & continuations** (`effects`): `effect_state_fold`, `effect_fail_shortcircuit`, `continuation_fission`
5. **Closures, traits, models & streams** (`abstractions`): `closures_higher_order`, `traits_named_models`, `stream_transducers`
6. **Lexical regions & tiled layouts** (`memory`): `region_arena_table`, `tiled_columnar_scan`
7. **Collections, codecs & hashing** (`stdlib`): `slice_introsort`, `flat_table_map`, `cache_btree_ordered`, `persistent_sek`, `intern_and_codec`, `crypto_hashing`
8. **SIMD & multi-core concurrency** (`parallel`): `simd_lanes_scan`, `parallel_pulse_reduce`

## Protocol & Verification Guarantees

- **Identical 64-bit checksums**: Every workload computes an algorithmic 64-bit SplitMix/Murmur3 checksum over `iterations` seed steps. `parity-runner` fails immediately if Vesper (`opt` or `--no-opt`) and Release Rust diverge by a single bit.
- **Interleaved ABBA / BAAB paired epochs**: Even epochs execute `Rust -> Vesper` and odd epochs execute `Vesper -> Rust` to cancel thermal throttling and scheduler drift.
- **Exact distribution-free confidence intervals**: `parity-runner` computes two-sided exact binomial order-statistic `>= 95%` confidence intervals (`tail * 40 <= 2^n`) over paired `Vesper / Rust` epoch ratios.

## Running the Suite

Run through Aspect:

```text
aspect benchmark rust-parity
```

Or invoke the compiler and `parity-runner` directly when iterating on a specific compiler stage:

```text
vesper build tools/rust-parity-bench/vesper -o /tmp/vesper-parity-bench --simple
vesper build tools/rust-parity-bench/vesper -o /tmp/vesper-parity-bench-noopt --simple --no-opt
RUSTFLAGS="-C target-cpu=native" cargo build --release --manifest-path tools/rust-parity-bench/rust/Cargo.toml --target-dir /tmp/rust-parity-target
/tmp/rust-parity-target/release/parity-runner \
  --vesper-bin /tmp/vesper-parity-bench \
  --vesper-noopt-bin /tmp/vesper-parity-bench-noopt \
  --rust-bin /tmp/rust-parity-target/release/rust-parity-bench \
  --epochs 12 \
  --warmup 2 \
  --json-out tools/rust-parity-bench/dashboard/latest-results.json \
  --html-template tools/rust-parity-bench/dashboard/index.html \
  --html-out tools/rust-parity-bench/dashboard/index.html
```
