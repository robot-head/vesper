# Linux x86-64 RDPMC smoke test

Use `aspect acceptance test-host-packages --compiler /path/to/vesper`,
or `aspect acceptance test-host-packages --stage2 bazel-bin/vesper-cli.wasm`
with Wasmtime on PATH. Both builds link libatomic.

The reusable `@vesper/bench-rdpmc` package lives in `counter/`. Call
`start(origin)` with a unique session ID to open the group and map both
cycles and instructions. Pair `before_window` and `after_window` on the
opening thread. Consume the handle with `finish` to read the group and
release both mappings and descriptors. A completed window requires
positive deltas, a positive monotonic interval and matching enabled and
running times for both events. A failed final read consumes the token.
The two counters are sampled separately. Each has its own sequence lock.

The probe opens a perf group through `@vesper/bench-pmu`. It samples
the mapped seqlock with acquire loads, copies the 56-byte metadata
prefix, checks user-counter access, index and width, then verifies the
sequence before and after RDPMC. A changed or odd sequence causes a
bounded retry. A successful run requires both samples to be ordered and
bounded by the subsequent group read.

Run the pure metadata comparison with
`vesper test crates/vesper-bench-pmu/vesper/rdpmc/counter --link-search /path/to/gcc/lib`.
Use the directory containing `libatomic.so` reported by
`cc -print-file-name=libatomic.so`. It compared 201 snapshots with
`read_perf_page_once`, including permissions, scheduling, widths from
0 through 65 and negative sign extension. All matched.

The reference compiler and standalone Stage 2 emitted Linux executables.
Both returned 77 on the unprivileged test host, so live counter readings
remain unverified. No kernel settings were changed. The original Stage 2
checker skipped the atomic loads in the bench-pmu dependency. With the
atomic load checks from #7890 and an explicit full slice of the mapped
page, the rebuilt CLI checked bench-pmu, rdpmc/counter and rdpmc without
diagnostics. It rejected Release and nonliteral load orders with E0820.
Exit 1 reports an inconsistent read and 0 requires the live comparison.
