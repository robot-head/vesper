# Chapter 1 validation

**Owner review required.** The [review table](REVIEW-STATUS.md) distinguishes the claims about the [manuscript](content.typ), the executable examples, the Lean models and the compiler. The linked allocator check covers a particular export. The log writer uses one slot and a definite flush outcome.

## Build inputs

Run the commands from the repository root. Uppercase names stand for paths. Keep the executable, component, extracted modules and PDF from the same source tree. The [manuscript guide](README.md) lists the tools and the [Bazel guide](../bazel.md) describes the stages.

- Use Lean 4.37.1 and Typst 0.15.1. Set `WASMTIME_BIN` to the pinned Wasmtime executable for checks that take a component.
- `bazel build //:stage2_compiler //:cli_wasm` supplies the Stage 2 builder (`STAGE2.wasm`), the uncomposed CLI (`CORE.wasm`) and the composed CLI (`CLI.wasm`). The native `VESPER` command comes from `bazel build //:vesper_shipped_compiler`.
- Produce the WAL core artifact (`CANDIDATE.wasm`) with `WASMTIME run --dir . --env VESPER_STAGE2_CORE=1 STAGE2.wasm examples/wal CANDIDATE.wasm`. Use the generated file as input to the independent rebuild.
- Build the PDF from `docs/manuscript/main.typ` with the pinned fonts as described in the [manuscript guide](README.md#rebuild).

## Transaction and borrowing

Run `VESPER run examples/wal`. A zero result requires seven independent checks and two tests that reuse the broker and storage. A successful append followed by a bad checksum must leave the count at 5, the index at 1 and the recycled payload at 2. A flush failure one increment below the maximum must preserve that last increment for a successful retry. Both tests check the release after each call and finish with both observation flags set.

| Command | Evidence required |
| --- | --- |
| `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only nested_projections_through_an_inferred_callback` | Both projections checked. Disjoint returns 42 and overlapping fails with E0301. |
| `WASMTIME run --dir . CLI.wasm check examples/rejected/error_unwind.ves --json` | One E0402 on the abortable call while `tx` is live. |
| `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only chapter_one_wal_exits_preserve_ownership` | The WAL executable returns zero. Unwinding past the owner fails with E0402. Retrying with the moved batch fails with E0303. |
| `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only stage2_checks_explicit_argument_modes` | A shared read of an affine payload permits a later move or drop. Moving a borrowed affine or linear record to a sink fails with E0305, including through `inout`. Replacing the batch in place and consuming the old value returns 42. The copyable control also returns 42. A second move through a one-argument sink fails with E0303. So does a read after a move on just one of the two incoming paths. |
| `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only result_propagation_stops_at_the_matching_handler` | All three cases checked. The outer ticket yields 42, the lost local gives E0402 and the skipped move gives E0309. |
| `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only fail_effect_calls_preserve_the_enclosing_obligations` | Four cases check the borrowed owner, skipped move and two ways of losing a local ticket. |
| `aspect manuscript wal-evidence -- WASMTIME STAGE2.wasm CLI.wasm LEAN CANDIDATE.wasm` | Compare the WAL core byte for byte, compare the listing with its source, and replay the CRC, single-call, seven-case and repeated-call proofs. |
| `aspect manuscript wal-native -- WASMTIME CLI.wasm AARCH64_GCC QEMU` | Run the original and nine variants, each negating one required check. Both optimization modes on Linux x86-64 and emulated AArch64 must return zero for the original and one for each variant. Set `WAL_ARM_SYSROOT` to the cross sysroot. |

The WAL audit compares `append_batch`, `append_or_fail` and `append_caught` with §1.4. The single-call theorem covers every payload, tag, count and flush input. `emitted_monadic` checks synchronization before return or failure in a lawful monad. `emitted_client` checks what each exit sees when a handler saves that frame and updates its captured state.

The history theorems summarize all finite lists of requests. In particular, `emitted_capacity` compares the list of successful writes with a prediction using just the inputs and the available increments. A fresh build and a successful run establish the behavior of the tested executable on those cases. The proof about the extracted functions has its own assumptions.

### Comparing diagnostics

The codes in the probe table come from the Stage 2 builder. To compare them
with the command-line checker, copy a single-file probe to a file with a
`.ves` extension and run `VESPER check FILE.ves --json`. Each case below
exits with status 1. Check the diagnostic too. A refusal without a code
does not establish that the checker found the ownership error.

| Probe | Stage 2 | `vesper check` |
| --- | --- | --- |
| [Failure before an outer move](../../tests/wasm-probes/package-io/fail_effect_calls_preserve_the_enclosing_obligations/fail-skips-move.probe) | E0309 at the join | E0402 at the call that can abort |
| [Propagation before an outer move](../../tests/wasm-probes/package-io/result_propagation_stops_at_the_matching_handler/caught-skipped-move.probe) | E0309 at the join | E0402 at the `?` expression |
| [Explicit raise with a live ticket](../../tests/wasm-probes/package-io/fail_effect_calls_preserve_the_enclosing_obligations/raise-orphan.probe) | E0402 | E0402 and E0302 |
| [Overlapping callback arguments](../../tests/wasm-probes/package-io/nested_projections_through_an_inferred_callback/nested-overlap.probe) | E0301 | Unsupported, no code |
| [Read after a possible affine move](../../tests/wasm-probes/seed-runner/stage2_checks_explicit_argument_modes/affine-join.probe) | E0303 | Unsupported, no code |

In the first two cases, consuming the ticket after the handler leaves the
same owner on both paths. The [outer ticket](../../tests/wasm-probes/package-io/result_propagation_stops_at_the_matching_handler/caught-owner.probe)
and [disjoint callback](../../tests/wasm-probes/package-io/nested_projections_through_an_inferred_callback/nested-forward.probe)
each return 42 with both Stage 2 and `VESPER run FILE.ves`.

### Checking the WAL outcomes independently

For a check independent of the checksum implementation, append eight zero bits to each payload byte. Divide that bit string by the polynomial `0x107` using XOR for subtraction. The low byte of the remainder is the expected tag. For payload `0x01`, the expected tag is `0x07`.

Call `append_caught` with every payload and tag pair, both flush outcomes and three starting counts — zero, the maximum minus one and the maximum. Start each call with an idle store and a fresh batch. The 393,216 calls partition as follows.

| First applicable condition | Result | Calls |
| --- | --- | ---: |
| Tag differs from the remainder | `BadCrc` | 391,680 |
| Count is at the maximum | `Overflow` | 512 |
| Flush fails | `Flush` | 512 |
| Flush succeeds | Configured slot | 512 |

Check that the transaction closes on every exit. Each error recycles the payload and preserves the index and count. Each success publishes the payload and adds one. For each of the 256 payloads, also start two increments below the maximum and submit two fresh, valid batches with identical bytes. Two successful flushes must consume both increments.

## Compiler and proof checks

| Command | Evidence required |
| --- | --- |
| `aspect manuscript test` | Structural checks on the evidence tasks. |
| `aspect manuscript checker-evidence -- WASMTIME STAGE2.wasm` | Run the 11 [receiver tests](#receivers-and-binders) and six [source prover tests](#exchanging-nested-fields) from `@vesper/check-diagnostics`. The report lists all 17 names and the executable’s SHA-256 digest. |
| `aspect manuscript grammar-evidence -- LEAN` | Check 735 grammar rules, 78,699 decisions and 250 traces, including escrow and negative controls. Replay the 37 theorem roots. |
| `WASMTIME run --dir . CLI.wasm test packages/vesper-loom-calculus/src/solve.ves --json` | All 34 solver tests pass, including `test_visit_queue`, where the snapshot contains two live edges after three edge writes. The Chapter 1 audit checks `scheduled_graph` and `scheduled_snapshot` for arbitrary valid inputs. |
| `aspect manuscript arena-evidence -- tests/fixtures/lean_extract/arena/allocate_once.ves LEAN WASMTIME CLI.wasm` | Check both linked allocator symbols against the original and optimized extractions. General lowering and dynamic requests require the Chapter 1 gate and the additional proof in item 10. |
| `aspect manuscript check-proofs -- --lean LEAN --typst TYPST --vesper CLI.wasm` | Extract and compile every cited proof. Report all failures and skipped importers together. |
| `aspect manuscript chapter-one -- WASMTIME CLI.wasm LEAN TYPST VESPER` | Extract the Chapter 1 matrix, check required dependencies, replay the kernel, check the permitted axioms and run the native artifact auditor. |
| `aspect manuscript check-draft -- WASMTIME CLI.wasm LEAN TYPST PDF` | Checks the PDF against its sources and replays the evidence matrix in the Lean kernel. The report counts distinct matrix theorems and audited Lean modules across all chapters. |

For the scheduler, check both multiplicity and identity. `scheduled_balance` counts even two admitted reads with equal data. After a cancellation, a matching completion and a repeated completion for the same ID, the first completion transfers one holding to the queue and the repeat transfers none. `unique_delivery` assumes a key unique across admissions. A worker that yields again can appear in several admissions, so its worker ID alone need not qualify.

The [native queue projection](../../.aspect/lib/ready-batches.axl) extracts
the completion, event and inbox operations from `runtime.ves`. In
[the regression case](../../tests/executable/pulse-native/src/main.ves),
one poll returns an item claiming two bytes, supplies only one and reports
a driver error. A second poll adds another task's byte. The first read
must still fail with `EIO`. The second task must receive its own byte.
The `read-crosses-poll` mutation removes the length check at enqueue.

`compact_pending` checks the queue and inbox after compaction. For example,
with 64 consumed entries and 65 still waiting, the runtime leaves both
arrays in place. With 64 waiting, it moves the waiting entries to the
front in order. Each valid read gets the next free offset in a new inbox.
The proof follows both copy loops with a bound on the number of steps.
It assumes the array lengths fit in a machine word.

Build the replay with `VESPER build tests/executable/pulse-native -o REPLAY`
and run `REPLAY`. Exit status 0 covers the five range cases in `batch_ranges`,
the other scripted faults and [700 recorded sessions](../../tests/executable/pulse-native/data/runtime.golden).
The range cases include an empty read at the end of a batch and an empty
read starting past the end. Only the first is valid.

To exercise the [Linux drivers](../../tests/executable/pulse-native-kernel/src/main.ves),
run `VESPER build tests/executable/pulse-native-kernel -o KERNEL` and then
`KERNEL`. The test requires writable temporary storage in `/tmp` and access to
both `io_uring` and `epoll`. It opens each driver separately, reads from a
file, the null device and a pipe, and cancels a pending read. Exit status 0
requires both drivers to pass. A host that denies `io_uring` creation fails
the first check.

[The batch proofs](../../packages/vesper-pulse/ReadyBatches.lean) separate
three questions. `poll_failure` preserves the events returned alongside a
driver error. `isolated_read` checks the byte range against the original
batch for any preceding and following bytes. `delivered_once` assumes
that a selected read belongs to an outstanding request with the same task
handle. It derives the reply and rules out a second transfer for that
request ID. A task handle and a request ID serve different purposes.

The Appendix A.1 citations under `DecisionCorrespondence` share one extraction. To find a proof, use the subject of the claim.

| Subject | Proof source |
| --- | --- |
| Loans, permissions, stack placement and handles | [DecisionCorrespondence](../../packages/vesper-lean-extract/proofs/DecisionCorrespondence.lean) |
| Digits, token spans and literal ranges | [LiteralTokens](../../packages/vesper-lean-extract/proofs/LiteralTokens.lean) |
| Calls and handler exits | [MonadicCalls](../../packages/vesper-lean-extract/proofs/MonadicCalls.lean) |
| Refinement candidates and convergence | [InferenceCorrespondence](../../packages/vesper-sundance/InferenceCorrespondence.lean) |

Each file imports `DecisionExtracted` directly. The gate locates each cited theorem in exactly one file, then replays that module with its own imports. A missing theorem, a duplicate definition or a required dependency absent from the proof fails the check.

### Calls and cancellation

Consider a client that calls a function, saves the returned fields and then waits for a reply. If the wait records a cancellation, the handler sees the saved fields and the cancellation. The client’s next call never runs. `Monadic.interrupted` permits the wait itself to have effects. The simpler `discarded_suffix` covers an exit that only returns a frame and an error.

Check three boundaries in `lower_direct`.

- The input decoder distinguishes malformed program trees from valid calls that produce no answer at the selected fuel. A successful call carries its mutable outputs and observed call trace.
- A recursive step must be monotone, its wrapper must unfold by that step, and the companion must return a value at the stated fuel. The target can use more fuel.
- The generated `liftAction` and bind operate over a lawful base monad. `clients_iff` uses a pair of handlers that return the frame and chosen exit to recover the direct result, including residual effects.

The program trees and actions are supplied. The proof does not reconstruct them from Vesper source or establish that every recursive computation terminates.

### Scheduler replies

The [queue and handler proofs](../../packages/vesper-pulse/QueueCorrespondence.lean) compare two ways of running a finite, one-shot handler tree. The reference interpreter resolves each cancellation point from the task and scope flags. The continuation code reads the replies as it runs, using `liftAction` and the generated `HandlerCPS` operations. The body and clause can capture different values. Each set of captures and the mutable state has its own save and load functions.

Follow a clause that spends two units of work before resuming a continuation. The continuation spends three units and waits again. After a normal return the clause spends seven more units. Cancellation costs five units of cleanup instead. Assume the return itself costs nothing and that the second operation returns at no cost.

| Second reply | Work on this path | What reaches the caller |
| --- | --- | --- |
| Ready | 2 + 3 + 7 = 12 | The return value and final state. |
| Task or scope cancelled | 2 + 3 + 5 = 10 | The reason and the state after cleanup. |
| Still missing | No final total | No final answer. The wait is unresolved. |

`second_reply` checks the cancellation calculation for arbitrary costs. `missing_reply` and `run_queue` keep the unanswered case distinct from an abort. `saved_state` checks the handler invariant at every reported exit, assuming that the handler preserves it.

The audit requires `issued_cps` to depend on `issued_history`, `answers_agree` and the decoded dispatch and cleanup decisions. The schedule comes from the extracted queue for a representable history. The proof takes the handler tree, the task selector and the scope lookup as inputs. It does not identify a source suspension with a particular runtime request.

### Integer literals

The Chapter 1 gate extracts the number scanner from `lex.ves` and the word decoder from `parse.ves` with their helpers in `packages/vesper-front/src`. It compares the optimized and unoptimized programs and reports. Six entries and their partial blocks have an exact omission list. The number and float suffix entries contain their blocks in a single fuel companion. Every other omitted block has a separate one.

`Literal.number_span` starts at an in-bounds digit and assumes that the number routine returns a plain integer. It proves the span and checks all 256 possible byte values against the four digit masks. A separator can start a hexadecimal body. Compare `0x___` with `0x_0`. Both scan as integers, but only the latter contains a digit after the prefix. For either body, `Literal.word_exact` bounds the word decoder by nine steps per source byte plus four for entry and exit.

For the polynomial, `7` and `0x07` give the same value. The decimal maximum `18446744073709551615` fits in a word. For `18_446_744_073_709_551_616`, the last multiplication fits and the last addition overflows. This sends the parser to the wide decoder. The [boundary test](../../tests/wasm-probes/package-io/chapter_one_integer_boundaries/literals.probe) checks token kinds, offsets, suffixes and floats, then exercises the actual decoders up to the largest 128-bit value and one beyond it.

```sh
aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only chapter_one_integer_boundaries
```

### Receivers and binders

`checker-evidence` compiles a temporary copy of the checker with its package dependencies. In four modules it moves the selected tests and their helpers out of the final `test` block. It makes the tests public in that copy and calls them in sequence. The executable returns the number of consecutive successes, so the task can name the first failure. This avoids holding the whole package graph in the test interpreter. `aspect manuscript test` checks that the implementation and the selected test bodies survive staging. Its negative controls remove a test and change a result type.

The receiver tests cover six table lookups in [`modal_rows`](../../packages/vesper-check-diagnostics/src/modal_rows.ves), three searches on parsed methods in [`modal_resolve`](../../packages/vesper-check-diagnostics/src/modal_resolve.ves) and two checks on crossings and type arguments in [`modal_signatures`](../../packages/vesper-check-diagnostics/src/modal_signatures.ves). They exercise the package separately from the generated controls used in the Lean audit.

Consider a block that introduces a second `batch`, then an unrelated `count`. In `Access.registered_block`, take the outer table to contain the first `batch` and supply the two new rows in that order. The spelling selects the inner `batch` even though `count` is the last row. `Access.last_read` checks the selected slot, immutable alias, read result, state change and restrictions. Closing the block restores the outer name table. It does not undo moves. `Access.nested_names` checks two successive closes at their saved lengths.

`aspect manuscript chapter-one` checks the generated `ModalRows.ves` for owner matching, duplicate order, missing rows, list bounds, absent names, expression defaults, nested field lookup, initialization, wrapper decoding, scoped binder membership, capsule payloads, recursive occurrence checks, field facts, conflicting child annotations, graph reads and nominal types including `RegionSeq`, plus multibyte, empty, final and absent names.

The dispatch controls check the returned identifier, receiver count, indirect value and visitor state for typed and untyped receivers, absent places, method misses, ordinary names and capsule operations. The argument controls check both diagnostic spans, the first error, generic receivers, ordered moves, foreign calls and exclusive access. Binding controls check receiver offsets, paired and declared parameters, fallback rows, marker mismatches, erased receivers and ghost context.

The binding and local read cases check absent rows, usage bits, capture, borrowing, order, exclusive access and ghost effects. Generated guard and usage scans check empty and populated stacks, moved and captured bindings, borrowing and missing obligations. `intern_spelling` checks each registered insertion and `spelling_view` ties the byte range to the slice instructions. The task audits `method_row_exact` and `method_signature` for arbitrary input tables under the stated spelling and width assumptions.

Four pairs of source checks exercise typed receivers, `self`, fields of `self` and fields of generic wrappers. Each rejects a pinned argument at the unqualified parameter with E1596 on the argument. The receiver proofs cover arbitrary finite field paths including field initialization and substitution in binder order, and the enclosing implementation search.

### Loan and ownership checks

The modal audit checks the emitted base, prefix and reaper comparisons. Nested slice tests cover two projected operands, both conflicting join arms, adjacent views and an empty one-past suffix. Positive cases return 42 and emit an AArch64 object. Both frontends reject overlap with E0301.

In `fission.ves`, `capture_parameter` saves the previous capture count and passes it to `capture_place` for every origin. The gate checks these calls and extracts `reap_conflict`. The scan itself is a model. `Suspension.alternative` checks the difference between two possible sources of one parameter and two simultaneous parameters. For `Suspension.all_choices`, the frozen loans must already be safe, each resolved owner must be registered, and the place comparison must detect overlapping byte ranges of the same owner when both places are known. The extracted test treats a missing place conservatively.

### Worker schedules

`WorkerScheduleCorrespondence` extracts lowering and layout checks from three backends into one Lean module and checks that optimized and unoptimized extractions agree byte for byte. `aspect manuscript check-proofs` compiles the extracted definitions alongside [`WorkerScheduleCorrespondence.lean`](../../packages/vesper-stage2-native/proofs/WorkerScheduleCorrespondence.lean), and `aspect manuscript chapter-one` replays all 25 exported theorems in the Lean kernel with only standard axioms and checks their declared dependencies.

- **`Wasm` (threaded worker pool):** `slab_fuel` and `slab_bounds` bound slab sizing and page alignment for `worker_slab_bytes`, `wide_heap_iff` matches the 65,536-page threshold, `lane_globals` separates the fast-limit and lane globals, `regions_separate` proves pairwise separation across the control region, return areas, worker cells, worker heaps and mapped sequence slots under an ordered `PoolLayout`, `drain_claims_nodup` and `barrier_perm_range` verify unique index claiming across the iteration range, and `schedule_equivalent` composes the pool model with `ScopedMemory.Workers.reschedule_access`.
- **`Native` (self-hosted native lowering):** `append_record_exact`, `record_matches_append`, `init_fallback_exact`, `view_length_exact`, `read_byte_text_exact` and `read_byte_slice_exact` match the emitted SSA records. `read_byte_witness` and `checked_word_witness` prove slice containment for in-bounds accesses and fallback redirection for out-of-bounds accesses. `separate_sound` derives byte-level independence from `Vesper.separate`, `worker_roles` classifies owner, schedule and callback parameters, `has_value_iff` decides pair membership within its fuel bound, `reserve_storage_layout` places aligned atomic and job homes into disjoint intervals, and `schedule_equivalent` composes checked sequence loans with `ScopedMemory.Workers.reschedule_access`.
- **`ScopeFork` (Cranelift scope-fork lowering):** `context_disjoint` separates 16-byte entries returned by `context_at` from the header block and from each other. `slots_apart_iff` proves termination and exactness of `slots_apart` over 4-word touch records, `slots_apart_separate` derives `ScopedMemory.Separate` across conflict-free slices on disjoint slots, and `fork_serializable` composes the scan with `ScopedMemory.serializable`.

These theorems assume non-wrapping address bounds, ordered base layouts, supplied backing tables and correct invocation of the extracted helpers. Decoding machine instructions for arbitrary lowered worker bodies, verifying host thread and futex primitives, and deriving origin tables from arbitrary source expressions remain separate obligations tracked under items 1, 2, 18 and 24 in [REVIEW-STATUS.md](REVIEW-STATUS.md).

### Exchanging nested fields

The six [source prover tests](../../packages/vesper-check-diagnostics/src/source_proof.ves) in `checker-evidence` cover function selection, exclusive slots, fixed array indices, the state at entry to a call, shared projections and argument evaluation. The helper parses each example on its own. It passes `NO_BUILTINS` and the source length in bytes to `prove_module`, so none of the example’s functions count as injected declarations. Check the two orders of the arguments in `test_fixed_elements_and_both_prefix_directions`. A mutable loan of a pair overlaps a mutable loan of its first field in either order.

Consider a local with shape `(A, (middle, B))`. Both `A` and `B` hold a count and a linear handle. An exchange takes mutable loans of `A` and `B`. The stored addresses of those two slots stay fixed. Their edges to the counts and handles move with the values.

| Read after the exchange | Value before the exchange |
| --- | --- |
| First slot’s count | Last slot’s count |
| First slot’s handle | Last slot’s handle |
| Middle field | Middle field |
| Last slot’s count | First slot’s count |
| Last slot’s handle | First slot’s handle |

In [`UpdateCorrespondence`](../../packages/vesper-check-diagnostics/UpdateCorrespondence.lean), `typed_field_call` checks resolution and path packing. For `exchange_call`, use the two paths `[false]` and `[true, true]` into the same local. The call requires two mutable parameters of equal type. Repeating the first path violates `AllCompat`. Choosing the parent of the last slot and the last slot together also violates it.

Check that the kernel report for `typed_exchange` includes [`exchange_leaves`](../../lean/TypedPlaceRefinements.lean). A read below a moved product follows its first edge into the other subtree. Every subsequent edge still points at the same child. Outside both subtrees the path and value stay fixed. The proof covers any depth and assumes an owned tree representing the original value. It specifies the exchange a callee must perform.

The branch proof `branch_uses_exact` uses the extracted `use_whole`, `join_states` and `state_debt` on one tracked owner. Both arms have to admit the same suffix of accesses. The element scan applies the use and debt checks separately to each registered element. Exact consumption also needs the frame balance and the empty-debt check at possible exits.

### Proof-only arguments

Run `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only ghost-interleaved`. The positive case encodes the retained values 4, 2 and 4 as the digits of 424. It changes both proof arguments, repeats the call and returns 42 if both answers agree with 424. Substituting a ghost binding for the last runtime value must fail with E1597.

In `GhostCorrespondence`, `retained_arguments` preserves the order and multiplicity of keys. The module links to `GhostExtracted`, connecting `check_proof_calls_sound`, `source_call_relevance`, `source_checked_traces` and `source_checked_streams` to the AST checker and runtime projections. For `same_traces` and `same_streams`, both call graphs pass their totality walks, the scheduled sites are checked roots and each pair of arguments agrees on erasure. The runtime step relation and retained inputs match across programs. The budget in `bounded_schedule` applies separately at each call, including repeated calls in a loop. `OperationalGhostBridge` instantiates `BackendSimulation` for both `WasmBackend` and `NativeBackend` over finite descriptor tables and 64-bit checked arithmetic.

### Bounded inference

Run `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only chapter_one_inference_boundaries`. Four relations fit when the candidate limit is four. At three the checker stores only the first three and declines the inference. With a single round available, an unchanged pass converges. Removing a candidate in that pass requires another round, so the same limit gives an unknown verdict. A second pass that touches only a dead position and an out-of-range index makes no change.

The loop checker sets a limit of 128 candidates and uses the Sundance default of 65 rounds. Fitting the list alone cannot guarantee convergence. `Sundance.greatest` requires a complete list, more rounds than candidates and exact answers. `Sundance.reached_circuit` needs only sound positive answers for an accepted run, the interpretation of the loop and valid wires for each candidate. Its scan models query evaluation and calls the extracted storage and control functions. The solver still has to justify those answers.

Run `aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only symbolic-source-contracts` for the [source prover](../../tests/wasm-probes/compiler-packages/symbolic-source-contracts.probe). A counter starting at zero that steps by two while below `n` cannot promise to return `n`. For `n = 1` it exits at two. For a counter that promises a positive result, `n = 0` exposes the failure before the first iteration.

An invariant alone can also suggest a false counterexample. When the bound is three and the step is two, the counter visits zero, two and four. The guard is still true at two and the counter never visits three. The checker replays the function from entry with the remaining proof budget, joining only exits after zero or one iteration. A failing path can refute the contract. If all short exits pass, or none exists, the search leaves the original uncertainty in place and exports no arithmetic facts.

### Host effects

The [callback example](REVIEW-STATUS.md#effects-reached-through-a-callback) asks which permissions an entry needs when the host can call back into the guest. Use [wasm-tools 1.264.0](https://github.com/bytecodealliance/wasm-tools/releases/tag/v1.264.0) for `WASM_TOOLS`.

```text
aspect acceptance test-wasm-probes -- --stage2 STAGE2.wasm --only chapter_one_host_effects
aspect manuscript host-evidence -- LEAN WASM_TOOLS --probe WASMTIME STAGE2.wasm
aspect manuscript host-evidence -- LEAN WASM_TOOLS CANDIDATE.wasm
```

The first command runs the callback with two arguments. The second builds the core module from the same source and checks that only `wasi:cli/environment@0.2.0`’s `get-arguments` is reachable. The third checks the WAL executable, which needs no host import. For a different core module, put its path in place of `CANDIDATE.wasm` and optionally append the function export to check. The default is `vesper:program/entry@0.1.0#main`.

Read the bits in `required_mask` in `import_order`, starting with the low bit. Each set bit has a path in `required`. A bit names a function import, so granting `get-environment` or `initial-cwd` cannot substitute for granting `get-arguments`. The parser reads the pinned printer’s output after validation and removal of custom sections. Validation uses core Wasm 2 with tail calls enabled and reference types disabled. The module can import up to 64 functions. It must keep its tables private, omit a start function and avoid imports of other kinds. An indirect call can target any function named in an element segment. A host import can reenter through any exported function. Both choices can include paths a particular run never takes.

Lean checks the paths and the completeness of the reachable set. The kernel replays `HostEvidence.minimum` for the generated graph and `HostEvidence.every_call` for finite sequences of transfers. The least mask is exact for that graph. The decoder and host bindings remain trusted. The extracted `missing_caps` test checks a different property, that the callee carries the capabilities required by the caller.

## Lowering and machine frames

The [arena review](REVIEW-STATUS.md#arena-lowering) states which hypotheses the controls exercise.

### Graph builder and SSA

The Chapter 1 gate runs `nested_read_probe` with and without optimization. The entry block branches to a loop or to a join. The loop branches back to itself or to the same join. All three blocks are sealed before the first read at the join.

| Variable | Expected result |
| --- | --- |
| Defined at entry | The join saves the entry value while it resolves the loop. The self-edge finds the parameter recorded before the nested read. Both the loop and the join resolve to the entry value. |
| Missing at entry | The entry inserts one zero. A repeated read resolves to that instruction without starting another search. No temporary parameter, call, result or status update remains pending. |

`fresh_readable` uses the definition table before the miss. The self-edge needs no earlier definition. For general nesting, `resolution_run` checks each step against a finite derivation. `builder_nested` uses one derivation per pending variable with the function and table left by the preceding read.

The `graph_resources` audit requires `finish_widths` and `decodedLocal` for local array lengths, `binding_spill_sources`, `prior_address` and `finish_addresses` for spill eligibility and live definitions and `SlotGrowth.chain` for the slot budget. `graph_locals_budget` requires `initial_resources` and the emitted loop. `graph_prefix` requires that budget, `graph_exact`, `packed_homes`, `prefix_scope` and the generated prefix fuel definition.

`deferred_resolver` connects the generated SSA read to the parameter search and result pop. `queued_definition` checks the pending list and the installed value. `queue_begin` and `queue_shape` cover arbitrary predecessor counts. `remove_param` covers all generated branches and `shifted_entries` checks the affected span. The regression removes a middle parameter in a relocated list, checks both new indices and the neighboring list, then removes the last parameter and tries an invalid value.

`lookup_common` checks the scan from lookup entry through `finish_same` for a common resolved value. `queue_complete` connects scheduling to lookup and parameter removal for present definitions. `queue_missing` covers empty and self-only predecessor lists. The control seals eight scalar and vector reads without predecessors, checks constant reuse against a last-byte mismatch and checks zero insertion before a self jump.

`queue_conflict` connects differing resolved inputs to the edge traversal. The diamond control seals three pending variables, checks elimination of the common parameter, verifies both retained indices and both argument lists after relocation, and seals again. The source block control checks partial status, empty pending and addition lists, stable instruction count on resealing, rejection at the block count and no further changes after failure.

The state machine control feeds two equal inputs through an alias and a trailing self edge, then checks the saved result and all three call stacks. The control also feeds a sentinel and one other predecessor value, checks the saved result, block and type, then resolves an alias through that parameter. The control queues zero and two predecessors on the same stack and checks the saved prefix, finish arguments and reversed instruction order. `append_params` covers all three pool layouts. The regression interrupts a two-parameter list with another block, then checks relocation and a contiguous append.

### Fiber reservations

For a 4 KiB page and a request for 16 KiB, Linux and macOS reserve six pages. The context occupies the first, the guard the second and the stack the remaining four. Windows reserves eleven pages for the same request. It places a 20 KiB overflow reserve between the context and guard. A request for 16 KiB plus one byte takes one more usable page on each platform.

The gate extracts both variants of `stack_plan`, the platform guard definitions and the arithmetic in `reserve_stack`. It reads the Windows page constant from `packages/vesper-fiber-stack/sys/fiber.vsys`. `MappedStack.offsets` checks the subtractions used to locate the guard and size the reserve, as well as the addition at the stack top. The proof assumes a page-aligned mapping separate from the scheduler stack whose end fits in a word.

### Handler frames

To inspect the inputs to the byte-reader proofs, run
`aspect manuscript extract-module -- UnwindCorrespondence DIRECTORY CLI.wasm WASMTIME`
with a fresh output directory. Compare `UnwindExtracted.ves` with the ABI, stack
and unwind sources. The report contains both the executable extraction and the proof module.
The Chapter 1 audit compiles the latter from `UnwindExtracted.lean` and replays its
proofs along with the linked switch checks.

`EvidenceUnwind.Checked.equal_words` uses two caller registers that both need identity 7 from the inner handler. With a canonical frame address of 96, offsets 16 and 8 select separate words at 80 and 88. Both words may contain 7. Repeating offset 8 fails even though each lookup alone still gives 7. The other controls cover an unaligned word, overlap with the switch’s publication cell, the outer identity, a frame that makes no progress and an invalid register.

`Arm.allocation_table`, `SysV.allocation_table` and `Win64.allocation_table` check every entry against a single switch execution. The check maps register indices to ABI numbers, restricts spills to complete aligned live words and traces the supplied unwind rows. It assumes the switch’s entry conditions. The compiler’s choice of entries and decoding of the rows remain separate obligations.

The [unwinder](../../packages/vesper-fiber-unwind/src/abi.ves) indexes those registers by DWARF column. For example, on x86-64 the instruction encoding of RBP is 5, but its DWARF column is 6. The extracted `register_index` finds slot 1 for that column on both x86 targets. The saved word is at byte 48 on System V and byte 272 on Win64. Using column 5 instead would select RDI on Windows.

The [readback proofs](../../packages/vesper-fiber-unwind/UnwindCorrespondence.lean) check both directions of the register lookup, the width and the offset of all 25 general registers across the three layouts. They give the search five units of fuel per general register.

The [row extraction](../../.aspect/lib/unwind-rows.axl) takes the packed call frame information (CFI) from [the DWARF reader](../../packages/vesper-fiber-unwind/src/cfi.ves). Five words describe the canonical frame address. Each register column uses three more words for its rule, operand and expression length. The return address occupies a separate final column. The [row proofs](../../packages/vesper-fiber-unwind/CfiRows.lean) check the initial row on each ABI, the word bounds for a write, the effect of restoring a rule and the independence of different columns.

Consider a row that declares register A unavailable and recovers register B from A. The caller loses A but B receives the callee’s value of A. `registers` follows a rule change through the packed words. `parallel` shows why the order of the columns does not matter. Every lookup uses the same callee bank. `frame_spill` requires the whole word to lie inside the frame.

`packed_walk` compares the lookup on a list of packed rows with the abstract unwind. For this check the base must be the stack pointer and the address must advance without wrapping or passing the stack top. An expression or a computed value cannot establish a register or spill location. `arm_rows`, `sysv_rows` and `win_rows` connect the resulting locations to the switch images. These results start with the rows for the frames in order; `DwarfCorrespondence` covers return-address lookup, DWARF byte and LEB128 decoding, call-frame emission and `.eh_frame` indexing, while `PlatformUnwindCorrespondence` covers the Win64 PE and Darwin arm64 compact unwind readers.

`Reader.header` checks the word reads at the start of the [stack walk](../../packages/vesper-fiber-unwind/src/walk.ves). Count the return address, each general register and each preserved vector word. System V reads 7 words, AArch64 reads 20 and Win64 reads 29. The Win64 count includes both halves of ten XMM registers.

Each offset is word aligned and the words are disjoint. The walk checks that adding the frame size to the saved stack pointer does not wrap, the copy contains the frame and its end is at or below the stack top. `header_words` uses those guards to justify every word read, including its last byte.

The gate extracts [`stack_read`](../../packages/vesper-fiber-unwind/src/stack.ves) alongside the layout functions. The reader has 14 blocks on the way to its loop, three per byte and two to finish. With 40 units of fuel, `read_failure` rejects exactly the requests that fail a width, address or copy bound. For every accepted request, `read_bytes` returns the little-endian sum of the bytes in range. For example, bytes `01 02` in increasing address order give 513. A two-byte read with only one byte left fails.

`copied_view` compares the lookup of every register and eligible spill with the saved image. It assumes an aligned stack pointer and a complete copy whose bytes encode the parked machine’s words. With this premise, `arm_handler`, `sysv_handler` and `win_handler` recover the selected installation at either park in the nested example.

When a walk crosses the switch, the scheduler’s stack may already have changed. [`capture_on_park`](../../packages/vesper-fiber-abi/src/capture.ves) saves a prefix while those frames are still live. A top at or below the stack pointer gives an empty copy. Otherwise the loop caps the distance at 262144 bytes and rounds it down to a multiple of eight. For example, a distance of 19 bytes publishes two words. The reader accepts an eight-byte load at offset 8 and refuses one at offset 9.

The [extraction](../../.aspect/lib/parked-stack.axl) records the source and destination address for each word in the loop and preserves the published length. [`copy_exact`](../../packages/vesper-fiber-unwind/ParkedStack.lean) applies the transfers in order to a word memory. Separate, live source and buffer ranges prevent later reads from seeing earlier writes. `observed_words` passes the resulting words through the extracted extent and offset guards. A disabled buffer or zero length gives no stack.

[`scheduler_stack`](../../packages/vesper-fiber-unwind/src/live.ves) serializes those words one byte at a time. For *n* words the proofs supply 3*n* + 8 units of fuel for the address plan and 29*n* + 6 for serialization. `captured_view` derives the copy premise and the reader’s register and spill view when the aligned switch frame fits in the published range. Nothing beyond that prefix is available for spills. The proof assumes successful word loads and stores, nonwrapping ranges and a handle that continues to resolve to the same parked context. `PlatformUnwindCorrespondence` separately checks parked-handle slot matching, serial non-reuse and phase gating, while foreign image discovery and memory-copy calls in `.vsys` remain boundary assumptions.

To inspect the inputs to the decoder and lifetime proofs, run
`aspect manuscript extract-module -- DwarfCorrespondence DIRECTORY CLI.wasm WASMTIME`
and
`aspect manuscript extract-module -- PlatformUnwindCorrespondence DIRECTORY CLI.wasm WASMTIME`
with fresh output directories. Compare `DwarfExtracted.ves` and `PlatformUnwindExtracted.ves` with the backend emission, unwinder decoder, router, fiber-record and continuation sources listed in [`.aspect/lib/unwind-decoders.axl`](../../.aspect/lib/unwind-decoders.axl).

[`DwarfCorrespondence`](../../packages/vesper-fiber-unwind/DwarfCorrespondence.lean) checks bounded byte, skip, little-endian fixed-width, sign-extension, ULEB128 roundtrip and single-byte/overflow SLEB128 decoding (`reader_u8_exact`, `reader_skip_exact`, `read_fixed_le`, `read_fixed_widths_le`, `sign_extend_two_complement`, `uleb_roundtrip`, `sleb_decode`). It checks x86-64 hardware-to-DWARF register numbering, callee-saved register scanning, `DW_CFA_advance_loc*` encoding and canonical System V and AArch64 call-frame emission (`x86_dwarf_columns`, `advance_encoding`, `emitted_call_program`). On the table and reader side, it checks rejection of empty, wrapping and overlapping function ranges and malformed `.eh_frame` headers, unique function lookup across disjoint tables, exact FDE range lookup, end-to-end `.eh_frame` indexing and CFA row execution on the canonical System V and AArch64 programs, and rule-write and restore independence (`table_ranges_disjoint`, `function_lookup_unique`, `fde_lookup_exact`, `eh_frame_indexed`, `emitted_call_row`, `call_walk_locations`). DWARF expression-valued locations and lowering arbitrary source calls to `cfi_event` sequences remain outside this module.

[`PlatformUnwindCorrespondence`](../../packages/vesper-fiber-unwind/PlatformUnwindCorrespondence.lean) checks Win64 nonvolatile register mapping, `.pdata` record selection and malformed-header rejection, `vasm` `UNWIND_INFO` emission and roundtrip stepping across `ALLOC_SMALL`, `SAVE_NONVOL`, `SAVE_XMM128`, `SET_FPREG` and `PUSH_NONVOL` (`pe_nonvolatile_columns`, `pe_record_selection`, `vasm_unwind_encoded`, `pe_step_roundtrip`). It checks Darwin arm64 `__unwind_info` header bounds, regular and compressed second-level lookup, DWARF and frameless-leaf fallback and framed register restoration (`compact_header_bounds`, `compact_regular_lookup`, `compact_compressed_lookup`, `compact_dwarf_fallback`, `compact_frame_step`). For format routing, it checks that generated `.eh_frame` entries precede host unwinders and that misses dispatch to PE, compact unwind with DWARF fallback or host ELF EH (`generated_precedence`, `macho_fallback_route`). For handle lifetime, it checks that null, out-of-bounds, unmatched and stale reused-slot handles resolve to the free record, that parked reads require the parked phase, that updating or retiring one slot preserves unrelated records and that continuation tokens detect generation mismatch and double removal (`null_or_unmatched_free`, `serial_reuse_stale`, `parked_reads_gated`, `parked_handle_frame_invariant`, `continuation_generation_lifetime`). Foreign host image section discovery and live stack-copy FFI calls in `.vsys` remain boundary assumptions.

On Linux x86-64 and AArch64, build the [unwind test](../../tests/executable/fiber-unwind/src/main.ves) with `VESPER build tests/executable/fiber-unwind -o UNWIND` and run `UNWIND`. It compares its output with [37 expected observations](../../tests/executable/fiber-unwind/data/unwind.golden). The live walk and the walk on a copy must agree. A truncated copy and a mismatched ABI must both fail. The test supplies explicit undefined, same-value and register rules in the same frame. In the nested example, trying the outer handler first must leave the parked stack unchanged. The two parks have different return addresses and the same canonical frame address.

Build [the format test](../../tests/executable/fiber-unwind-formats/src/main.ves) and [the host test](../../tests/executable/fiber-unwind-host/src/main.ves) in the same way. The former checks [45 observations](../../tests/executable/fiber-unwind-formats/data/formats.golden) against supplied metadata. The latter checks [20 observations](../../tests/executable/fiber-unwind-host/data/host.golden) against the running executable, including the transition to the scheduler stack. Use a dynamically linked executable on Linux so the loader can identify its image.

The fiber’s own stack uses a separate byte copy. [`fiber_stack_read`](../../packages/vesper-fiber-abi/src/fibers.ves) checks the parked phase, the saved pointer’s bounds and the exact destination length. The [Windows copy routine](../../packages/vesper-fiber-stack/src-windows/lib.ves) requires [`ReadProcessMemory`](../../packages/vesper-fiber-stack/sys/fiber.vsys) to report success and the full requested byte count. On Unix the caller must supply a readable mapping for `bcopy`. Discard the buffer if `fiber_stack_read` returns `EINVAL`.

`saved_bounds` rejects a wrapped stack top even if the wrapped address lies above zero. `windows_failure` proves that a failed or incomplete transfer yields no stack, whatever the buffer contains. With 3*n* + 8 units of fuel for an *n*-byte destination, `fiber_view` derives the reader’s word view from a byte-for-byte transfer. The foreign operation’s result and its agreement with memory remain assumptions. The [checkpoint reader](../../packages/vesper-chrono-activation/src/lib.ves) uses one successful copy for both the stack shape and the saved image.

On Linux, build the [write tracking test](../../packages/vesper-chrono-activation-watch-check/src/main.ves)
with `VESPER build packages/vesper-chrono-activation-watch-check -o WATCH`
and run `WATCH`. It checks which stack pages each fiber writes between
checkpoints. A pass prints `watched activation checkpoint checks passed`
and exits with status 0. Status 77 means the test skipped the checks because
it could not collect dirty pages. Check that the kernel and host policy
allow asynchronous write protection with `userfaultfd`.

Run the [fiber host replay](../../tests/executable/fiber-host/src/main.ves) with `vesper build tests/executable/fiber-host -o HOST` and then `HOST`. The replay checks that a created or exited fiber has no saved bytes. While the fiber is parked, one byte too few or too many must fail. An exact copy must agree byte for byte with independent word loads. The [short-buffer mutation](../../tests/executable/fiber-host/mutants.json) removes the lower length bound and must make the replay fail.

For Win64, the gate cross-compiles the fiber probe, links the COFF object with LLD and checks the section, link map and bytes through the padding before `first_frame`. The [decoder](../../tests/fixtures/lean_extract/evidence_win.proofs.lean) checks the instructions surrounding both general-register banks and decodes the two sets of moves independently. The publication cell must lie outside both frames. The live spill area starts above the return address and the four home slots.

Replacing the return with a no-op fails decoding. Changing the first save from R15 to R14 still decodes, but the saved identity differs when those registers hold distinct values. The proof checks address bounds and alignment. It assumes that memory and Windows thread storage are accessible and that the control restores and return do not fault.

### Spill and frame layout

`deferred_spill` requires the generated variable read, parameter append, builder writeback, entry capacity proofs and spill tail. The control checks both operands of the spill store, repeated reads of the queued parameter and resolution to the original value after sealing. It reads consecutive mixed and empty packets and checks the cursor, names and stack-slot count. Wiring mutations discard the block count, change the pointer type or omit a fresh-table swap.

`restore_room` uses the SSA insertion and builder growth bounds to derive capacity for the tail. Reused variables pass through `reuse_input` and `local_spill_sources`. For fresh spills `row_ready` requires `fresh_input`, which uses the register initializer’s SSA write and a bound on the widest slot.

`graph_placement` checks the machine header and both successful layout paths against all descriptors appended by the local loop. The image checks cover both control-flow restarts, preferred and declined candidates, ties, the linear fallback and Windows argument tags. Mutations that shorten the saved prefix or overwrite a slot are rejected.

### Native instructions

The native frame controls check both optimization modes, mixed slot widths, alignment padding, the first non-slot record, exact and insufficient x86 limits, and malformed alignment on both targets. They check second-word displacement, one-byte overrun rejection, the x86 zero, short and full immediate cases, and Arm adjustments below, at and above one page. Reservation cases include exact and rejected x86 limits, shifted caller saves, a Darwin frame record, late Arm spills, an unpromoted home and Arm frame overflow. Scalar and vector spill tests check exact capacity, rejection of incomplete pairs and excess requests, reuse at expiry and final page rounding.

The frame controls compare 205 word writes per optimization mode on empty, short and fitting arrays, including unaligned indices and the maximum unsigned offset. They check a nonempty append and an Arm prefix patch with a preserved suffix. Frame checks exercise both x86 calling conventions, spill rejection and reuse at lifetime boundaries, register and callee masks, and Arm argument capacity and overlap rejection.

The continuation controls check both optimization modes, zero through multiple call results, local aliasing and shadowing across packet boundaries, tree and empty-tree boundaries, one-word and two-word spill stores, signed and unsigned widening, low-word reduction, optimized and unoptimized narrowing, and slot refusal after builder failure.

### Matching exports

The old manifest, `old.json`, has two exports. For `f`, ten is a ceiling. For `g`, ten is an exact cost.

```json
{
  "exports": [
    {"name":"f","signature":"x64/C/f","fields":"a,b","model":"V1",
     "size":16,"alignment":8,"bound":10,"exact":false,"offsets":[0,8]},
    {"name":"g","signature":"x64/C/g","fields":"a,b","model":"V1",
     "size":16,"alignment":8,"bound":10,"exact":true,"offsets":[0,8]}
  ]
}
```

The new manifest, `new.json`, reorders the names, adds `h` and lowers the ceiling to nine.

```json
{
  "exports": [
    {"name":"g","signature":"x64/C/g","fields":"a,b","model":"V1",
     "size":16,"alignment":8,"bound":10,"exact":true,"offsets":[0,8]},
    {"name":"h","signature":"x64/C/h","fields":"a,b","model":"V1",
     "size":16,"alignment":8,"bound":10,"exact":false,"offsets":[0,8]},
    {"name":"f","signature":"x64/C/f","fields":"a,b","model":"V1",
     "size":16,"alignment":8,"bound":9,"exact":false,"offsets":[0,8]}
  ]
}
```

Run `vesper semver old.json new.json --abi --json`. The expected report is `{"compatible":true,"diagnostics":[]}`. Comparing `old.json` with itself gives the same answer.

Make one edit to a fresh copy of `new.json` for each negative test. Each report has `"compatible":false` and a diagnostic with code `E0720`.

| Change to the candidate | Diagnostic names |
| --- | --- |
| Remove `f`, leaving `g` and `h` | `f` |
| Remove `g` | `g` |
| Raise the ceiling for `f` to 11 | `f` |
| Lower the exact cost of `g` to 9 | `g` |
| Change the offsets of `f` to `[0, 4]` | `f` |
| Change the model of `f` to `V2` | `f` |
| Append a second copy of `f` | `<candidate>` because decoding rejects the duplicate name |

`Catalogue.by_name_exact` checks the first matching name against every old entry after decoding. `paired_exact` connects the per-entry decision to the extracted offset loop. A client that addresses slot 0 needs a different guarantee. In the reordered list it finds `g` where it expects `f`. `upgrade_exact` checks each old position with supplied layout metadata. `lookups` and `slot_client` cover repeated lookups and the client’s cost premise.

## Rebuilding the release

| Command | Evidence required |
| --- | --- |
| `bazel build //:cli_wasm //:port_builder //:exe_builder` then `aspect manuscript release-builders -- WASMTIME bazel-bin` | Rebuild generations A, B and C from the seed, check B and C byte for byte, and compare A and B with the Bazel stages. A and C must each reproduce the CLI core, executable builder and port builder from Bazel. The task compares the WebAssembly builders. The native executable needs a separate check. |
| `aspect manuscript bootstrap-evidence -- WASMTIME CLI.wasm LEAN CANDIDATE.wasm CORE.wasm WAC` | A compiler fixed point, a matched CLI core and a replay with the recomposed CLI. Every generated Lean file and supporting report, including `LookupExtract.lean`, must match the supplied CLI's output byte for byte. Generations A and C must each reproduce the WAL candidate. |

For example, a plan requests both an executable builder and a port builder. Two copies of the executable builder cannot fill both entries, even when both copies have the expected bytes. `BootstrapDdc.Release.coverage` requires a distinct key for each requested build. The order of the replies is immaterial. A key must include every input that affects the recipe.

`Release.all_builds` propagates agreement from A and C to every self-build from A onward under one deterministic recipe. `Release.executable` additionally requires an independent faithful computation, optimization witnesses and backend correctness. The tests in `aspect manuscript test` reject duplicate labels and paths, omitted or extra entries, and a changed report next to an unchanged Lean module.

The release check also requires the publication checks in the [manuscript guide](README.md). Compare the scope of each theorem with the claim in Appendix A.1. A declaration inventory alone cannot establish correspondence to executable code.
