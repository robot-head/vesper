# Counter provider coverage

The production consumer in `crates/vesper-tools/src/bench.rs` installs
`CountingAllocator`, chooses a core provider and optionally opens an
extended event set. The Vesper benchmark runner can probe Linux events.
It does not yet replace those observers. The Rust crate still needs the
benchmark observer traits, libc, the port ABI and the build harness.

The Linux release suite has 41 tests with ignored tests enabled. The
groups below partition that suite. Counts include hardware tests which
accept an explicit unavailable result. They cannot establish live parity.

| Rust tests | Count | Vesper comparisons and remaining work |
| --- | ---: | --- |
| `events::tests` | 8 | Generic encodings, format parsing and bit placement have differential tests and an ABBA measurement. The Vesper parser matches all seven event names, ordered alias lists and core-device classification on fixtures and available sysfs entries. Resolving the selected alias against a device and reporting unavailable reasons still need end-to-end comparisons. |
| `delta_tests` including `windows` | 5 | Shared delta, busy, exhaustion, ownership, rejected and stale token behavior, failed reads and timing. The scoped gate compares 6,250 boundaries. |
| `linux::tests` | 4 | Group decoding, window arithmetic and open helpers exist. Compare attribute bytes, independent read fixtures, full-width accounting and partial descriptor cleanup through the provider. |
| `linux::authority_tests` | 3 | Session guards cover thread ownership, exhaustion and stale authority for direct counters. Paired perf sessions reject reuse on six injected edge failures including disable errors. Actual failed ioctl cleanup still requires a host comparison. |
| `linux::extended_tests` | 6 | The two decoder and delta comparisons exercise the original read ordering and scheduling rules. Unresolvable event handling and set-bound tokens still need observer integration. |
| `rdpmc::tests` | 4 | Metadata comparisons exercise denied, unscheduled and malformed pages, width and offset arithmetic. Window tests reject multiplexing. A live mapping or a scripted sequence is needed for the contention test. |
| Allocation unit and integration tests | 2 | The Vesper allocation observer passed three evaluator tests for installation, window ordering, replay, missing evidence, regression and overflow. The host allocator and live thread accounting remain Rust. |
| Provider integration tests | 4 | Perf group, extended events, RDPMC and KPC require live same-host comparisons, including typed reasons when unavailable. |
| Compile-fail examples | 5 | Linear resources and owner checks cover part of the contract. Verify transfer rejection for PerfGroup, Snapshot, CounterDelta, RdpmcCounters and KpcCounters separately. |

## Sysfs encoding

The candidate resolves terms against parsed format rows and packs both
configuration words. Each compiler passed 1,053 comparisons including
Unicode whitespace, bare terms, decimal and hexadecimal overflow, full
width values, split fields and malformed input. Failures returned matching
reasons and no partial configuration. Device selection still runs in Rust.

## Extended events

The Vesper decoder accepts the kernel group header and one through eight
value/ID pairs. It checks the full input before writing caller storage.
For every group size the comparison rotates kernel order, checks every
prefix including the full read, flips every individual bit and appends a
trailing byte. Including the empty request gives 37,225 comparisons.
The delta suite crosses 54 snapshots with each other, including zero
counts, regressions, partial scheduling and different vector lengths.
Both compilers matched Rust on all 2,916 combinations. Neither test
opens a hardware counter.
