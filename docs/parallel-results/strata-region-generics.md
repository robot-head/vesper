# Source regions and allocator validation

This branch carries the work through `9acf1fcf9` onto `6a091156d`,
includes `main` through `1362c02d5` and
tracks [#7354](https://github.com/robot-head/vesper/issues/7354),
[#588](https://github.com/robot-head/vesper/issues/588),
[#610](https://github.com/robot-head/vesper/issues/610) and SYS-02.

## Using region storage

The existing `fn read[r: Region](...)` syntax binds a capability. Calling
`read[a: Region](...)` specializes it for the caller's region. Explicit
region arguments bind a prefix of the formal labels. Omitted labels flow
through an enclosing specialization by name. The package checker now runs
the same pass and maps errors in clones back to the original source.
Both type checkers resolve lexical brands before binding explicitly
written type arguments. This also applies at enum constructors and
`ChunkSeq::new`, where losing the element brand would hide mutations
from the rewind check.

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
reads and linear obligations.

`report_iff_free` proves that removing shadowed names on scope entry yields
the same verdict as collecting free names. `reads_covered` covers external
reads on any branch and across arbitrary loop iterations. `flow_covers`
projects those reads into the heap summary and `flow_reachable_covered`
extends the result to all reachable addresses. `flow_rewind_safe` then
establishes preservation of reachable reads and linear obligations for a
successful scan.

`bind_rows_eq` projects the Stage 2 table of live rows for all active
marks to the per-mark set used by Rust. It accounts for shadowing
and a pending batch of tuple components read in the old scope.
`bindCut_perm` makes this result independent of pattern traversal
order, even when a name repeats. If either binding might refer to
discarded storage, the read fails. `interval_scan_eq` proves the same
verdict across the whole interval while other marks come and go.
`interval_rewind_safe` applies the result to a mark that stays bound.

The CLI audit compares 24 concrete source verdicts with
kernel reduction of the corresponding Lean scans. `typed_covers` derives
the root summary for simultaneous source bindings from typed values.
`typed_reachable_covered` covers the age of every reachable address and
`typed_interval_safe` gives the rewind guarantee for a live checkpoint.
`CapShape` traverses payloads, products, parameters, results and latent
effect arguments. Its two predicates must agree with the Rust classifiers
on the types assigned by the checker in the source fixtures. The model
also classifies writes through
assignments, handler state, closure captures and calls. `observed_store`
establishes that publishing an edge into the region through any of the
modeled channels triggers a write observation. `checked_reachable_covered`
and `checked_block_preserves` combine the binding and publication proofs.

`visitors_agree` relates Rust's running set of writes to Stage 2's second
pass over the interval. Both check the reads of each later initializer
before removing names shadowed by its pattern. `lexical_rewind_safe`
applies the preservation theorem if either visitor accepts. These
theorems quantify over the Lean syntax and its execution rules. The
source audit projects actual checked blocks into both scans, including
the initializer types, source aliases, names, writes and the suffix
after each rewind. The comparisons are finite. Verification of the
translation from both executable ASTs to these rules remains open.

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
shadowing any of their names. The pass records the original locations of
specialized expressions before removing unreferenced bodies. This keeps
both spans in E0796 and avoids duplicate reports for identical instances.
Both compilers also track regions inside a function's effect arguments.
[An escaping latent brand](../../tests/regions/reject_effect_brand.ves)
now gives E0791.

Core typing defers rewinds that may retain linear storage to the ownership
walk. It checks the enclosing function's mode bounds and remembers the
types of live bindings, including nested products. A move of the whole
collection discharges its obligation. A [live nested
arena](../../tests/regions/reject_live.ves) yields E0795. Checked lowering
requires a successful ownership proof for each deferred site.

The evaluator, JIT, Wasm component and Linux native executable returned 42
for [storage](../../tests/regions/storage.ves), [unique](../../tests/regions/unique.ves),
[slots](../../tests/regions/slots.ves), [cycle](../../tests/regions/cycle.ves),
[partial specialization](../../tests/regions/partial.ves),
[first-element access](../../tests/regions/first.ves),
[nested aggregates](../../tests/regions/nested.ves),
[closure reads](../../tests/regions/captured.ves),
[generic copy payloads](../../tests/regions/generic_copy.ves),
[explicit type arguments](../../tests/regions/explicit.ves),
[sequence growth](../../tests/regions/growth.ves) and
[consuming both sides of a checkpoint](../../tests/regions/consumed.ves).
Rewind restores the saved cursor exactly. It cannot reclaim an older slot
just because taking newer elements exposed it at the end of the region.
Both evaluators consult the enclosing Place IR function's mode bounds
before grouping unique products or recording linear obligations. This
distinction matters even when the layout comes from the runtime value.
The Stage 2 CLI routes source-file `jit` through its evaluator. The
Rust JIT, Wasm components and standalone native objects give independent
execution results. A [retired key](../../tests/regions/stale_key.ves),
a [captured reference to a retired slot](../../tests/regions/stale_capture.ves)
and a [reference in a sequence after slot reuse](../../tests/regions/stale_growth.ves)
produce a stale-handle diagnostic in the evaluator and JIT, an
`unreachable` trap in Wasm, and status 70 from the Stage 2 native object.
The latter reports status only.

The standalone native backend uses a 2 KiB lexical frame limit, accepts
two distinct borrowed regions, and needs a statically replayable allocation
timeline for destructive operations. It can inline a local copy closure
reading an integer through a region handle, checking the generation on
invocation. Sequences of copy handles retain the full generation word.
Pure helpers without mutable arguments can select a handle without
changing the cursor. The backend does not infer an allocation identity
for their results. Its support does not extend to all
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

| ABBA workload | #7365 baseline | First run | Single resize | Slot reuse | Fewer reads | Other tests paused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Vector push | 4.42× | 1.14× | 1.19× | 1.27× | 1.02× | 1.16× |
| Values | 2.98× | 2.48× | 2.33× | 2.40× | 2.18× | 2.24× |
| Bytes | 5.49× | 3.95× | 3.61× | 3.16× | 2.40× | 2.70× |

Each column after the baseline used
`aspect ci flip-gate -- vesper-alloc --json /tmp/alloc-gate.json`,
then the same command with `/tmp/alloc-repeat.json`, `/tmp/alloc-fast.json`,
`/tmp/alloc-placement.json` and `/tmp/alloc-isolated.json` respectively.
All five runs passed both suites with zero differences. The last two runs
used identical allocator code. Pausing the concurrent compiler checks
for the last run gave intervals of 1.08–1.21×, 1.54–2.88× and 2.36–4.80×.
Vector push was below the 1.50× reference. Values and bytes remain slower.
A sixth run with the shared lookup below,
`aspect ci flip-gate -- vesper-alloc --json /tmp/alloc-ranges.json`,
passed both suites with 0 differences on 5,380 cases. It measured
1.28× [1.06, 1.38] for vector push, 2.18× [1.93, 2.33] for values
and 2.78× [2.70, 2.99] for bytes. The host was shared, so small
differences between runs are inconclusive.
An additional experiment omitted reads of unused element counts. It
passed the gate (`/tmp/alloc-views.json`) but gave 1.27×, 2.32× and
3.46×. Five paired repeats on CPU 3 gave median candidate/current
ratios of 1.023 for values and 1.014 for bytes. The experiment was
discarded.

The common read path returns a two-word range after the same slot,
generation, kind and liveness checks. A null address requests the full
fault from the existing lookup. The backing only supplies non-null
addresses. Previously the host decoded a tagged result containing five
fields on every byte read, including element capacity and flags. Separate
value and byte lookups and a shared range lookup both matched the seed
on 5,380 cases. Repeating the paired measurements against the previous
port gave the following median ratios.

| Candidate / previous port | Values | Bytes |
| --- | ---: | ---: |
| Separate lookups | 1.006 | 0.819 |
| Shared range | 1.004 | 0.824 |

The shared implementation keeps one new ABI entry. To reproduce,
build `region_abba` with `RUSTFLAGS="-C target-cpu=native" cargo +1.100.0 build --locked --release -p vesper-alloc --example region_abba`
at `66bc29ceb` and with the change. Save the binaries as `previous` and
`candidate`. Run `taskset --cpu-list 3 ./candidate driver ./previous ./candidate bytes`
and the same command for `values`. Alternate argument order over five
runs and orient all 45 paired observations as candidate over previous.

The vector fast path avoids a tagged growth request for one element.
Rewind skips destructor-free suffixes when no linear obligations remain.
Slot insertion reuses initialized word storage. Only a previous element
buffer or frozen slice can leave element fields to clear, including a
relocated vector whose ownership bit was cleared. The allocating call
returns the serial and address it just assigned. The current chunk's
cursor also comes from the fit check. A separate slow path searches
spare chunks. `cargo +1.100.0 test --locked -p vesper-alloc -p vesper-alloc-seed --test region --test collections`
passed on both implementations, including a finalizer test that reuses
a relocated buffer and its frozen successor for different kinds of payload.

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
- `VESPER_LEAN=/tmp/lean-4.35.0-linux/bin/lean cargo +1.100.0 test --locked -p vesper --lib regions::proof::checked_type_trees_agree_with_lean -- --exact --nocapture`
  passed for 1,638 checked type and label pairs with 156 distinct
  reductions, 186 distinct write decisions and 25 lexical intervals
  (seven accepted, eighteen rejected). The CLI audit checks 81 theorem
  dependencies against the permitted standard axioms.
- With `VESPER` set to the absolute path of `target/debug/vesper` and
  `VESPER_LEAN` set as above, the following passed all 47 tests.

  ```text
  cargo +1.100.0 test --locked -p vesper-cli-tests --test converted_regions --test converted_regions_backends --test regions_backends
  ```

  All 36 sources in `converted_regions` passed with the rebuilt Rust-free
  CLI too. None needs an expected decline for #2922. In a separate
  comparison, `vesper check <file> --json` matched Rust on 41 sources.
  The encoded checker fields also matched byte for byte in two Wasm
  batches of 23 and 18 sources. The single batch exhausted host memory.
- `cargo +1.100.0 test --locked -p vesper-alloc --no-default-features --test implementation --test region --test arenas --test sharded --test zero_alloc`
  passed with the Vesper implementation selected.
- `cargo +nightly miri test --locked -p vesper-alloc-seed --test sharded concurrent_senders_race_with_detach_and_recycle`
  passed. The Linux seed run also passed all 62 tests in `arenas`, `sharded`
  and `zero_alloc`.
- `aspect crate alloc check` passed and detected the deliberately divergent
  placement, watermark and vector builds.
- `cargo +1.100.0 test --locked -p vesper --test self_host_run region_payloads_match_rust -- --exact --nocapture`
  passed all 90 comparisons of the Rust and Vesper evaluators on 15
  programs with six optimizer and fuel configurations, with no declines.
  Concurrent JIT and CLI builds exceeded the host memory limit. The
  evaluator test uses the smaller Place IR harness and the separate
  source checks exercise the full compiler.
- `cargo +1.100.0 test --locked -p vesper --test self_host_checked_diagnostics region_argument_diagnostics_match_rust -- --exact --nocapture`
  passed both E0799 examples, comparing the full rendered rows and encoded
  field data. The self-hosted checks `region_rewinds_match_rust` and
  `ownership_programs_certify` also passed.
- `cargo +1.100.0 test --locked -p vesper-stage2-gate --test seed_runner stage2_preserves_region_runtime_across_reclamation_and_copy_reads -- --exact --nocapture`
  passed with twelve valid programs, fourteen [rewind
  rejections](../../tests/regions/rewind_cases.txt), three extra E0796
  cases for sequence growth, publication and state, malformed `NodeId`
  arity (E0797), a cross-brand argument (E0792), a live nested payload
  (E0795), a latent brand (E0791), two E0799 rejections and three
  stale handle traps. The new consuming example initially
  returned a signed 42 to the unsigned Wasm gate. It now uses the same
  unsigned result type as the other fixtures. All twelve examples passed
  Stage 2 `vesper check <file> --json`, `vesper run <file>` and
  `vesper jit <file>`. Running
  `vesper build <file> --target wasm32-wasip2 -o <out.wasm>`
  and `wasmtime run --invoke 'main()' <out.wasm>` reproduced all
  twelve results and all three traps.
- `WASMTIME_BIN=/tmp/wasmtime/wasmtime cargo +1.100.0 test --locked -p vesper-stage2-gate --test fixed_point stage2_native_objects -- --exact --nocapture`
  passed. The native corpus compiled 164/164 objects per target on
  x86-64 and arm64 Linux, x86-64 and arm64 macOS and x86-64 Windows MSVC.
  The new region objects were linked and executed on x86-64 Linux.
  `aspect ci qualify-cranelift-replacements` passed with the expanded
  eleven successes and three traps, including all 9,600 AArch64
  comparisons under QEMU. This required `binutils-aarch64-linux-gnu`
  and `qemu-user` in addition to Wasmtime.
- The expanded Stage 2 CLI runs caught several failures. The `generic.ves`
  evaluator case now passes `vesper test tests/vesper/regions_backends/generic.ves --no-cache --json`.
  The recording for `fault_stale.ves` included progress output. Running
  `VESPER_BUILD_UI=simple vesper build tests/fixtures/regions/fault_stale.ves --target wasm32-wasip2 -o out.wasm`
  gives identical E0796 stderr in both CLIs. The recorder now shares this
  setting with the Stage 2 harness. A further difference in the recorded
  output of `vesper migrate --call-modes <file> --write` came from the
  sink marker. Both CLIs report E0796 and leave the unmarked input
  byte-for-byte unchanged. The recording now reflects that result.
  Thirteen `tool-facts` recordings also changed. The two CLIs matched
  byte for byte on `publish`, `chroma` and `shot` for all 18 affected
  region and verified-codegen inputs before updating the snapshots.
  Full reruns are pending.
- `cargo +1.100.0 test --locked -p vesper-stage2-gate --test fixed_point stage2_self_compilation_fixed_point -- --exact --nocapture`
  passed in 2,253 seconds on stable inputs at `186745bd2`. Both raw
  and precompiled Wasmtime reproduced the 18,697,356-byte compiler,
  including the package comparisons. Earlier attempts spanned source
  edits. The ownership changes came after this successful run.
- `vesper check crates/vesper-alloc/vesper` passed. Splitting the allocator
  into eleven modules cleared the token and recursion limits. Stage 2
  `vesper lint <file> --json` reported eleven checked and 66 partial results
  without findings across the positive inputs. Eight intentional
  rejection cases produced E0402, E0791, E0792, E0796 or E0799.
  The linter declines inferred composite tuples in two negative
  fixtures. Both CLIs report E0796 at bytes 117..125 with a related
  span of 95..111 for `reject_tuple_generic.ves` and E0795 at bytes
  168..187 with a related span of 79..83 for `reject_live.ves`. Partial results
  include syntax-only lint for the allocator. No lint exclusion was added.
- Focused strict Clippy on Linux and the Windows cross-target, Rust and
  Vesper formatting, Bazel package sync and the repository automation
  policy were checked locally. Full workspace and platform validation
  remain outstanding.
