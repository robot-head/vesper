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
A closure may capture a branded handle even if its own type has an empty
effect row. The checker treats such a hidden capture under a checkpoint
as a possible write to escaping state. It also rejects a rewind with a
live linear handle of the region (E0795).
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
this result to the reachable graph.

`plan_sound` projects an execution of a lexical block to the summary
pass. Each statement interleaves heap effects with simultaneous bindings.
`classify_sound` justifies retaining exact aliases and treating other
brand-carrying expressions conservatively. `accepts_iff_checkCut` proves
the single-pass verdict equivalent to the summary check.
`reachable_covered` covers the age of every concrete reachable address
even for rejected blocks. `accepted_block_safe` then preserves all live
reads and linear obligations. This is a proof of the modeled pass.
The type and effect classification, free-name collection, and translation
of actual compiler ASTs to those inputs still need a formal correspondence.

The evaluator and JIT register linear byte allocations and detect outstanding
obligations on rewind, close and abandoned execution. Native lowering
unwinds open regions in reverse order on non-resuming handler exits and
clears each closed identity so a resumed path cannot double free. A
negative fixture elicits E0402 and E0410. Feeding its typed world into the
unoptimized evaluator, JIT and linked executable independently detects
the outstanding obligation, including exit status 70 from object output.

## Stage 2

The AST pass specializes the original function body at each distinct
combination of region arguments. It substitutes labels simultaneously,
retains implicit suffixes and diagnoses capture or repeated targets with
E0799. The standalone checker and Stage 2 now share the post-check in
`@vesper/check-lower-input`. It scans nested writes, including calls with
mutable arguments, and computes the ages of all tuple sources before
shadowing any of their names.

The evaluator, JIT, Wasm component and Linux native executable returned 42
for [storage](../../tests/regions/storage.ves), [unique](../../tests/regions/unique.ves),
[slots](../../tests/regions/slots.ves), [cycle](../../tests/regions/cycle.ves)
[partial specialization](../../tests/regions/partial.ves),
[first-element access](../../tests/regions/first.ves),
[nested aggregates](../../tests/regions/nested.ves) and
[closure reads](../../tests/regions/captured.ves). Both a
[retired key](../../tests/regions/stale_key.ves) and a
[captured reference to a retired slot](../../tests/regions/stale_capture.ves)
produce a stale-handle diagnostic in the evaluator and JIT, an
`unreachable` trap in Wasm, and status 70 from the Stage 2 native object.
The latter reports status only.

The standalone native backend uses a 2 KiB lexical frame limit, accepts
two distinct borrowed regions, and needs a statically replayable allocation
timeline for destructive operations. It can inline a local copy closure
reading an integer through a region handle, checking the generation on
invocation. Its support does not extend to all
dynamic call graphs or arbitrary region counts. Cross-target corpus object
generation alone establishes no native execution result on those hosts.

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

| ABBA workload | #7365 baseline | First run | Single resize | Reused slot storage |
| --- | ---: | ---: | ---: | ---: |
| Vector push | 4.42× | 1.14× | 1.19× | 1.27× |
| Values | 2.98× | 2.48× | 2.33× | 2.40× |
| Bytes | 5.49× | 3.95× | 3.61× | 3.16× |

Each column after the baseline used
`aspect ci flip-gate -- vesper-alloc --json /tmp/alloc-gate.json`,
then the same command with `/tmp/alloc-repeat.json` and
`/tmp/alloc-fast.json` respectively. All three runs passed both suites
with zero differences. The last reported intervals were 0.94–1.65×,
2.11–2.53× and 2.70–3.53× respectively. Vector push was inconclusive
against the 1.50× reference. Values and bytes remain slower.

The vector fast path avoids a tagged growth request for one element.
Rewind skips destructor-free suffixes when no linear obligations remain.
Slot insertion now reuses initialized word storage and overwrites all
fields before publication. A separate slow path searches spare chunks.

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
suites against their shared host implementation. A separate invocation of
`cargo test --locked -p vesper-alloc-seed --lib windows_reservation_page_states`
uses `VirtualQuery` to observe the reserved suffix, 64 KiB commit step,
partial decommit, zero on recommit, guard protection and release at both
the original and guard addresses. Native execution remains pending on
[PR #7395](https://github.com/robot-head/vesper/pull/7395).

## Focused verification

- `cargo +1.100.0 test --locked -p vesper --test regions --test regions_backends`
  passed 56 tests, including evaluator, JIT and executable comparisons.
- `cargo +1.100.0 test --locked -p vesper-cli-tests --test converted_regions --test converted_regions_backends --test regions_backends`
  passed 46 tests with `VESPER` set to the absolute path of `target/debug/vesper`
  and `VESPER_LEAN` set to Lean 4.35.0. The audit checks 32 theorem dependencies against the permitted standard axioms.
- `cargo +1.100.0 test --locked -p vesper-alloc --no-default-features --test implementation --test region --test arenas --test sharded --test zero_alloc`
  passed with the Vesper implementation selected.
- `cargo +nightly miri test --locked -p vesper-alloc-seed --test sharded concurrent_senders_race_with_detach_and_recycle`
  passed. The Linux seed run also passed all 62 tests in `arenas`, `sharded`
  and `zero_alloc`.
- `aspect crate alloc check` passed and detected the deliberately divergent
  placement, watermark and vector builds.
- `cargo +1.100.0 test --locked -p vesper --test self_host_checked_diagnostics region_argument_diagnostics_match_rust -- --exact --nocapture`
  passed both E0799 examples, comparing the full rendered rows and encoded
  field data. The self-hosted checks `region_rewinds_match_rust` and
  `ownership_programs_certify` also passed.
- `cargo +1.100.0 test --locked -p vesper-stage2-gate --test seed_runner stage2_preserves_region_runtime_across_reclamation_and_copy_reads -- --exact --nocapture`
  passed, including [twelve E0796 rejections](../../tests/regions/rewind_cases.txt),
  malformed `NodeId` arity (E0797), two E0799 rejections and both stale
  handle traps. The eight source examples above passed Stage 2
  `vesper check <file> --json`, `vesper run <file>` and `vesper jit <file>`.
  Running `vesper build <file> --target wasm32-wasip2 -o <out.wasm>`
  and `wasmtime run --invoke 'main()' <out.wasm>` also reproduced all
  eight results and both traps.
- `WASMTIME_BIN=/tmp/wasmtime/wasmtime cargo +1.100.0 test --locked -p vesper-stage2-gate --test fixed_point stage2_native_objects -- --exact --nocapture`
  passed. The native corpus compiled 164/164 objects per target on
  x86-64 and arm64 Linux, x86-64 and arm64 macOS and x86-64 Windows MSVC.
  The new region objects were linked and executed on x86-64 Linux.
- Two consecutive self-builds of `packages/vesper-stage2` agreed byte for
  byte under Wasmtime. The full package, runner and CLI checks are pending.
- `vesper check crates/vesper-alloc/vesper` passed. Splitting the allocator
  into eleven modules cleared the token and recursion limits. Stage 2
  `vesper lint <file> --json` reported nine checked and 57 partial results
  without findings across the positive inputs. The three intentional
  rejection cases produced E0402 (`abandoned`) or E0799 (`reject_capture`,
  `reject_repeated`). Partial results include syntax-only lint for the
  allocator. No lint exclusion was added.
- Focused strict Clippy on Linux and the Windows cross-target, Rust and
  Vesper formatting, Bazel package sync and the repository automation
  policy were checked locally. Full workspace and platform validation
  remain outstanding.
