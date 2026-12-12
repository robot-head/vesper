# Source regions and allocator validation

This branch carries the work through `9acf1fcf9` onto `6a091156d` and
tracks [#7354](https://github.com/robot-head/vesper/issues/7354),
[#588](https://github.com/robot-head/vesper/issues/588),
[#610](https://github.com/robot-head/vesper/issues/610) and SYS-02.

## Using region storage

The existing `fn read[r: Region](...)` syntax binds a capability. Calling
`read[a: Region](...)` specializes it for the caller's region. Explicit
region arguments bind a prefix of the formal labels. Omitted labels flow
through an enclosing specialization by name. The package checker now runs
the same pass and maps errors in clones back to the original source.

The [executable example](../../tests/regions/storage.ves) uses all three
storage types. The following choices define the supported source operations.

| Expression | Result or effect |
| --- | --- |
| `r.ref(x)` | A fresh `RegionRef[r, T]` |
| `r.slice(x, ...)` | A nonempty, fixed `RegionSlice[r, T]` |
| `r.slots(x, ...)` | A fixed `SlotArena[r, T]` of initialized slots |
| `r.len(c)` | Fixed position count as `u64`, including vacancies |
| `r.at(c, i)` | Checked alias of a copy element as `RegionRef[r, T]` |
| `r.key(arena, i)` | Current generation as a `NodeId[r]` |
| `r.lookup(arena, key)` | Checked reference to an occupied copy slot |
| `r.remove(arena, key)` | Return the copy payload and invalidate the key and aliases |
| `r.insert(arena, i, x)` | Populate a vacant slot in place and return its new key |
| `r.get(h)`, `r.set(h, x)` | Read or replace a copy payload. On collections these select the first element. |
| `*h` | Read a copy payload through a box or reference. |
| `r.take(sink h)` | Consume a unique handle and return the payload. |

The name `r` brands the handle. The payload determines its mode.
[Unique collections](../../tests/regions/unique.ves) encode multiple
elements in a product, for example `RegionSlice[r, (Ticket, Ticket)]`.
One consuming take transfers all components to the caller. Exhaustion
then applies to each component. Indexing and incremental mutation require
copy elements. Payloads are allocated consecutively in a single chunk
after argument evaluation. The table costs a length word plus one handle
per copy element or one handle for the entire unique product. A packed
byte slice and arbitrary contiguous borrowed subviews remain open.

[Slot reuse](../../tests/regions/slots.ves) works with no spare space.
The allocation index locates the candidate entry. Checking the entire
handle rejects prior generations and keys from other arenas of the same
region. Access to a vacant slot and insertion into an occupied slot fault.
The [cycle example](../../tests/regions/cycle.ves) follows two links back
to the original slot and verifies that an update is visible through it.

## Rewind safety

The source checker requires a directly bound and consumed checkpoint in
one block. It tracks aliases and tuple components, conservatively classifies
other branded results created under the checkpoint, and rejects uses after
rewind or writes that could make a discarded allocation reachable (E0796).
It also rejects a rewind with a live linear handle of the region (E0795).
This can reject safe programs, including some calls and indirect transfers
of a watermark. The former runtime case `fault_stale.ves` now fails checking.

In [StrataRegions.lean](../../lean/StrataRegions.lean), `checkCut_sound`
derives the three local rewind obligations from a finite summary of root,
edge and linear payload ages. The summary must cover the concrete graph.
`rewind_safety` proves by induction that every reachable cell remains
reachable with its contents unchanged, including through cycles. Roots
include results, remaining locals, mutable outputs and handler state.
`rewind_preserves_linear` covers even unreferenced linear obligations.
The model also checks consuming a cell, storing a young handle and renaming
labels injectively. `compileCut_covers` derives the coverage condition
from a well-formed checkpoint and the execution rules for the modeled
analysis. It covers aliases, simultaneous bindings, captures, both arms
of a branch, arbitrary loop iterations, publication and collection growth,
nested rewinds and scoped linear consumption. `checked_rewind` applies
this result to the reachable graph. The proof still needs a correspondence
between the executable compiler's AST traversal and the modeled analysis.

The evaluator and JIT register linear byte allocations and detect outstanding
obligations on rewind, close and abandoned execution. Native lowering
unwinds open regions in reverse order on non-resuming handler exits and
clears each closed identity so a resumed path cannot double free. A
negative fixture elicits E0402 and E0410. Feeding its typed world into the
unoptimized evaluator, JIT and linked executable independently detects
the outstanding obligation, including exit status 70 from object output.
The independent Stage 2 paths share the operation list and track tuple
destructuring for the stale-box regression. Full Stage 2 lowering of the
new source operations remains separate work.

## Allocator and host checks

The default `vesper-alloc` build uses Vesper for monomorphic region and
vector bookkeeping. Rust bookkeeping lives in the compiler bootstrap seed.
Typed wrappers, memory access, destructors, host collections, virtual
memory and the atomic remote queue still use Rust.

`aspect ci flip-gate -- vesper-alloc` passed both Cargo suites and found
zero differences on 5,380 trace observations. The traces exercise byte
growth, release, stale handles, nested marks, failed linear rewinds,
vector growth and allocation limits. Nine ABBA epochs per workload on
Linux x86-64 with `-C target-cpu=native` gave these median Vesper/Rust
time ratios on a shared host. [#7365](https://github.com/robot-head/vesper/issues/7365)
tracks the regressions.

| Workload | Ratio |
| --- | ---: |
| Vector push | 1.14× |
| Values | 2.48× |
| Bytes | 3.95× |

These are the nine-epoch medians from
`aspect ci flip-gate -- vesper-alloc --json /tmp/alloc-gate.json`.
The observed ranges were 1.12–1.38×, 1.42–2.68× and 3.11–4.65×.
The previous run recorded 3.18×, 3.83× and 3.40× respectively. A
single-element fast path avoids returning a tagged growth result.
Rewind skips destructor-free suffixes when no linear obligations remain.
Byte operations remain slower and timings vary with host load.

Remote frees publish batches with release compare-and-swap. The owner
detaches a list with an acquire swap. Pools retain nodes until heap teardown
and reuse them for both claimed and unbound senders. Claiming and parking a
shard still take a mutex. Counting allocator tests cover warmed steady state.
The concurrent drain and recycle test passed Miri, including a run with
strict provenance and an increased preemption rate.

The Windows reservation keeps its original release address, aligns the
usable base to 2 MiB when requested, and places the optional guard at the
usable end. `AlignedOnly` makes no physical large-page guarantee. Both
allocator packages passed all-target Clippy for `x86_64-pc-windows-msvc`.
The automatic Windows job now runs the arena, sharded and allocation-counting
suites against their shared host implementation. Native Windows results
require that runner.

## Focused verification

- `cargo +1.100.0 test --locked -p vesper --test regions --test regions_backends`
  passed 56 tests, including evaluator, JIT and executable comparisons.
- `cargo +1.100.0 test --locked -p vesper-cli-tests --test converted_regions --test converted_regions_backends --test regions_backends`
  passed 46 tests with `VESPER_LEAN` set to Lean 4.35.0. The audit checks
  24 theorem dependencies against the permitted standard axioms.
- `cargo +1.100.0 test --locked -p vesper-alloc --no-default-features --test implementation --test region --test arenas --test sharded --test zero_alloc`
  passed with the Vesper implementation selected.
- `cargo +nightly miri test --locked -p vesper-alloc-seed --test sharded concurrent_senders_race_with_detach_and_recycle`
  passed. The Linux seed run also passed all 62 tests in `arenas`, `sharded`
  and `zero_alloc`.
- `aspect crate alloc check` passed and detected the deliberately divergent
  placement, watermark and vector builds.
- The self-hosted tests `region_rewinds_match_rust` and
  `ownership_programs_certify` passed. The first compared all three rewind
  fixtures against the Rust checker. The full Stage 2 package check was
  stopped under memory pressure. The lower-input, run-input and
  verified-input packages passed their individual checks.
- `vesper check crates/vesper-alloc/vesper` passed. Splitting the allocator
  into eleven modules cleared the standalone linter's token and recursion
  budgets. The standalone checker used by Rust lint still lacks package
  import resolution and some inference forms. Stage 2
  `vesper lint <file> --json` returned no diagnostics across 24 changed
  files. It reported one checked and 23 partial results, including syntax
  analysis only on the allocator. No lint exclusion was added.
- Focused strict Clippy, Rust and Vesper formatting, Bazel package sync and
  the repository automation policy were checked locally. Full workspace and
  full Stage 2 platform tests were not run.
