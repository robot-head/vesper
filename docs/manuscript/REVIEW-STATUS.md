# Chapter 1 review

**Owner review required** for the [Typst specification](content.typ), Appendix A.1 and these notes. [Tracking issue](https://github.com/robot-head/vesper/issues/7802) · [Validation guide](VALIDATION.md)

Each row describes one claim. **Checked** applies to the named criterion under its stated assumptions. **Open** identifies the implementation or proof still needed. The transaction example has its own checks in items 25–30. Proofs about arbitrary programs and release binaries have separate criteria.

| Gap | Status | Topic | Evidence and remaining work |
| --- | --- | --- | --- |
| 1 | Open | Modes and names | [Receiver and scope checks](VALIDATION.md#receivers-and-binders) cover registered names. `Access.registered_block` connects an interner step to reads of the innermost binding. `Access.nested_names` restores successive outer tables. Derive the rows, scope boundaries, graph inputs and recursive visits from parsing and checking every crossing. |
| 2 | Open | Loans and bounds | `origin_location` connects recorded branch origins to bounded bytes on a common backing path. `joined_independent` uses the extracted branch and prefix tests for conflicting accesses. Derive registration, syntax reads, layout and bounds from all source paths. |
| 3 | Open | Worker schedules | `reschedule_origins` preserves memory and private states for any permutation of a finite trace with checked origins and byte witnesses. `ElementCorrespondence` covers selected Wasm guards and address saves. Derive all access witnesses and the scheduler trace through lowering on each backend. |
| 4 | Checked | Handler translation | [Scheduler replies](VALIDATION.md#scheduler-replies) connect the extracted queue to the direct and continuation interpreters for finite one-shot trees. `issued_cps` permits arbitrary captures and state with faithful saves. `saved_state` and `second_reply` cover invariants and cancellation during resumption. Source elaboration and the mapping from suspensions to tasks remain open. |
| 5 | Open | Handler frames | [Switch checks](VALIDATION.md#handler-frames) cover all 56 frame words across AArch64, System V x86-64 and Win64. `captured_view` and `fiber_view` cover both parked stacks. `packed_walk` recovers general registers and spills from supplied DWARF rows based on the stack pointer. Derive allocations and rows from arbitrary calls, verify the platform decoders and foreign copies, and establish parked-handle lifetime. |
| 6 | Open | Refinement solving | [Bounded inference](VALIDATION.md#bounded-inference) connects the extracted bookkeeping to the nine-shape circuit model under sound query answers. The source prover can refute a loop contract on a zero- or one-iteration exit. Connect the source translation, tag mapping, individual queries and solver verdicts to `src_pipeline_end_to_end_sound`. |
| 7 | Open | Dependent updates | In the place calculus, `typed_field_call` resolves static product loans. [`exchange_call`](VALIDATION.md#exchanging-nested-fields) derives permission for two mutable arguments. Publishing the exchange preserves ownership and the value specified for every leaf. Derive the resolved arguments, stable versions and initial representation from the source checker, including reborrows and moves. |
| 8 | Open | Ghost erasure | `GhostCorrespondence.same_traces` and `same_streams` preserve finite and infinite observations when the retained keys, values and runtime steps agree. [Projection controls](VALIDATION.md#proof-only-arguments) exercise repeated arguments. Derive the checked call graph and relevance from source programs, and supply the simulation that `OperationalGhostBridge` requires for each backend. |
| 9 | Open | Monadic extraction | [Call sequences](VALIDATION.md#calls-and-cancellation) use the generated continuation operations on decoded PlaceIR invocations, recursive calls and stateful effects. `clients_iff` proves agreement in all exit handlers exactly when the direct computations agree. Derive the trees, state transitions, budgets and recursive equations from arbitrary accepted source programs. |
| 10 | Open | Arena lowering | The [lowering proofs](#arena-lowering) cover the builder prefix, sealed reads including self-edges, finite nested resolutions, spills, frame images and placement. Derive the initial scope, resolution trees, liveness and stack base throughout arbitrary lowering, including dynamic requests. Preserve results, charges and alignment. |
| 11 | Checked | Research sources | §1.1 identifies the borrowed idea for each of six research streams and links primary sources, including independent mutable values and lexical handler capabilities. |
| 12 | Open | Scheduler arrivals | `EdgeCorrespondence` models return, `Fail` and cancellation. For admitted histories, `QueueCorrespondence.scheduled_balance` counts tasks and payloads across requests, the ready queue and replies. `unique_delivery` covers keys unique at admission. The [native batch proofs](../../packages/vesper-pulse/ReadyBatches.lean) preserve the supplying poll through queue operations. `Batches.delivered_once` connects a selected read to a matching request. Derive the request and owner association, resumption choice and host copy from each driver and every control edge. |
| 13 | Open | Suspension and custody | `Suspension.all_choices` connects a grouped scan using the extracted reaper test to `ContinuationFissionWorkers`. Every selection of one origin per parameter is safe under the [registration and overlap assumptions](VALIDATION.md#loan-and-ownership-checks). Establish complete capture and owner resolution at every suspension, including aliases into mutable state. |
| 14 | Checked | Projected callbacks | Stage 2 runs the inferred callback with disjoint projections (42) and rejects the overlapping metrics loan with E0301. |
| 15 | Checked | Build authority | `AnvilIntegrationSafety` covers grant construction, parent lifecycle and zero-authority editor calls. `ForgeCorrespondence` connects `begin_rejects_unfinished_parent` and `forge_boundary_confinement` to the build and execution boundaries. Items 22 and 24 cover FFI and provenance. |
| 16 | Checked | Affine ownership | §1.2 distinguishes forgetting, destructor panic, pinning and disjoint field loans. The Aeneas comparison identifies backward functions and the point at which updates become visible. |
| 17 | Checked | Theorem 2 | §1.3 restricts Theorem 2 to typed terminal runs with a copy result and no exposed user effects. The open model treats returned obligations separately. |
| 18 | Open | Linear exhaustion | `branch_uses_exact` characterizes the legal paths for one affine or linear owner through finite branches and sequences. `liveDebt_balance` accounts for each ID on every accepted prefix. `elements_exhausted` uses the extracted whole-use and debt tests to prove exact consumption for distinct registered elements, including at abortable checkpoints. Derive the access traces, general index checks and effect transitions from compiled programs and supply the machine simulation. |
| 19 | Checked | Failure and custody | §§1.3–1.4 distinguish owned obligations, stationary loans, typed reapers and caught failure with matching ownership at the join. |
| 20 | Open | Frames and leases | `MappedStack.unix_frame` and `MappedStack.windows_frame` use the [platform stack plans](VALIDATION.md#fiber-reservations) and exact guard placement. The timer proof covers stale handles. Derive valid mappings and protection, scheduler placement, lease generations and completions from every supported driver. |
| 21 | Open | Parsing | `Literal.number_span` derives bounds and the digit alphabet when the lexer returns a plain integer at a digit. `Literal.token_word_iff` and `token_width` connect that span to the word decoder and type checker. The [boundary test](VALIDATION.md#integer-literals) also exercises the wide path. Prove digit dispatch, suffix handling, wide decoding, contextual parsing, recovery and equivalence through export and execution. |
| 22 | Open | Host effects | The [compiled callback](VALIDATION.md#host-effects) reaches one of three imports. `CompiledHostEffects.least` characterizes the import mask for the decoded core Wasm graph. `covers_transfers` includes indirect calls and host reentry. Verify the decoder, relate each binding to the effects of its host implementation and establish coverage for native calls and other loaders. |
| 23 | Open | ABI compatibility | [Export checks](VALIDATION.md#matching-exports) compose over decoded names. A separate slot check also preserves passing modes, field bounds and repeated lookups. `scheduled_snapshot` links the visit queue to the committed graph. Establish decoding, metadata provenance, release coverage and correspondence with emitted calls. |
| 24 | Open | Bootstrap | [Release checks](VALIDATION.md#rebuilding-the-release) compare the WAL executable and each extraction byte for byte. `Release.all_builds` and `Release.executable` distinguish deterministic reproduction from behavior under a faithful independent build, a checked witness and a backend simulation. Establish those premises and the full inventory for the actual releases. |
| 25 | Checked | Executable entry | The WAL entry returns zero only if seven independent cases, a rejection after a success and a retry after a failed flush all pass. `emitted_examples` checks the extracted entry. The Stage 2 probe builds the example package directly. |
| 26 | Checked | Diagnostics | Stage 2 rejects `examples/rejected/error_unwind.ves` and the lost local owner with E0402. The outer ticket survives a caught failure (42). Skipping its move fails at the join with E0309. E0301 identifies the overlapping loan. The [invalid retry](../../tests/wasm-probes/package-io/chapter_one_wal_exits_preserve_ownership/wal-retry.probe) uses a moved batch and gets E0303. A [validator that consumes a borrowed batch](../../tests/wasm-probes/seed-runner/stage2_checks_explicit_argument_modes/affine-borrow-sink.probe) gets E0305. |
| 27 | Checked | Flush failure | `append_contract` and `emitted_append` cover definite flush failure. Abort consumes the transaction and releases its page. The writer recycles the payload. `history_after_failure` preserves later replies and the final broker for identical later requests. |
| 28 | Checked | Overflow | The maximum count refuses the write before flush. Its predecessor increments successfully. `append_contract` proves the increment over natural numbers. |
| 29 | Checked | Publication | `append_contract` preserves the prior index and count on all modeled errors. `history_accounting` counts successes and selects the last published payload across any finite request list starting idle. `history_capacity` predicts the same list of writes from the inputs and starting count alone, including duplicates. |
| 30 | Checked | Source correspondence | The §1.4 listing matches the executable source. The WAL audit replays the CRC, publication and history proofs over fresh extraction. `emitted_caught` covers the handler in the listing. `emitted_accounting`, `emitted_capacity` and `emitted_retry` cover its observable results on sequences. Machine-code correspondence remains open under 18 and 24. |

## Build authority

For item 15, `AnvilIntegrationSafety` checks grant construction with `grant_table_construction_exact`. The lifecycle proofs are `host_step_preserves_lifecycle`, `host_trace_preserves_lifecycle` and `abandoned_or_open_never_parents_child`. The authority bounds are `unified_authority_boundary` and `editor_boundary_zero_authority`.

### Effects reached through a callback

For item 22, suppose a writer calls a formatter that can invoke a callback. The callback writes to a socket and can call the formatter again. The writer’s host forbids network access.

| Propagation round | Functions whose summary includes the socket write |
| --- | --- |
| 0 | None |
| 1 | Callback |
| 2 | Callback and formatter |
| 3 | Callback, formatter and writer |

The path from writer to formatter to callback explains the rejection. Following the cycle again adds no new effect. In `CapabilityEffects`, `propagation_paths` relates each round to a bound on the number of vertices in the path. `propagation_fixed` and `propagation_least` justify stopping after one round per vertex. `host_ceiling_iff` and `rejected_effect_path` connect the result to the host’s ceiling.

The [Stage 2 example](../../tests/wasm-probes/chapter_one_host_effects/arguments.probe) passes a function that counts command-line arguments to `report`. The compiler emits a call through the function table. From the exported entry, the path through that table reaches `get-arguments`. The other two environment imports remain unreachable even if the host calls back through any function export. The [certificate checker](../../lean/CompiledHostEffects.lean) requires both a path to each listed function and closure under all three kinds of transfer. Omitting a possible callback or charging an unrelated import fails the check.

## Arena lowering

The checks for item 10 cover separate steps between the compiler’s graph builder and the target frame. The [validation guide](VALIDATION.md#lowering-and-machine-frames) lists the corresponding controls.

### Builder and SSA reads

`graph_prefix` composes emitted block creation, home import and local decoding with raw builder writeback. `binding_spill_sources` limits the incoming definition premise to unpromoted slots without a home. `deferred_resolver` handles a miss on an unsealed entry with no cached predecessor. `deferred_spill` composes a miss for arbitrary parameter lists with the generated spill, including the returned pointer and descriptor.

`queue_begin` and `queue_shape` establish the ordering and arguments of pending predecessor reads. `remove_param` and `shifted_entries` cover the emitted removal loop and its exact effect on the parameter pool. `finish_same` composes removal with bounded alias resolution at the common-value branch. `lookup_common` reaches it for any number of results with exactly one distinct resolved value besides the sentinel.

`queue_complete` composes scheduling, predecessor reads, result ordering and alias writeback for present definitions with a common resolved value. `queue_missing` covers no predecessors and all-self results through the emitted zero constructor and constant pool. `lookup_result` covers the full generated finish operation. `queue_conflict` retains the parameter on disagreement and sends the incoming values to matching edges.

`seal_builder` covers pending rows with direct predecessor definitions, idle calls and sufficient space. `seal_source` discharges the read conditions for blocks without predecessors. For a sealed block without a cached predecessor, `sealed_read` also handles a missing local definition when each incoming edge comes from the same block or a block with a definition. A self-edge can use the new parameter. With no incoming edges, `sealed_source_read` gives the zero, alias and status update.

`resolve_nested` follows finite trees of incoming reads, including a miss that schedules another set of reads. `builder_nested` updates the function and the table between pending variables, then records the added instructions. The tree must account for the current definitions, cached paths, call stacks and storage bounds at each step. Establishing those premises along the general local traversal remains open.

### Local bindings and spills

`graph_local_iteration` connects decoding, binding, spill state, drop registration and field-tree copying through the next local index. `graph_resources` derives the three local array lengths at each row from initially empty arrays, including spills and field-tree copies.

`fresh_input` derives the declared source and live SSA entry from register initialization for fresh bindings, with capacity for the widest spill. `binding_sources` and `local_spill_sources` preserve live definitions from the incoming scope through initialization and spill publication. `reuse_input` reads the chosen slot. `graph_locals_budget` derives spill termination, scope preservation and the decoded cursor and names for arbitrary row counts from one initial reservation and the incoming scope, type and size invariants.

`spill_allocation` preserves existing descriptors and requests aligned storage. `local_spill_ready` proves publication of a fresh pointer variable across all conversion branches for a declared local with a current SSA entry, a valid address index and pointer type, a live source and sufficient table and instruction capacity after the read. `SlotGrowth.chain` preserves the slot prefix across the loop.

### Stack placement and instructions

`graph_placement` connects each appended descriptor to its aligned, disjoint x86-64 or AArch64 frame slot for preserved slot records and a fitting aligned base. `graph_images` and `local_frame` derive slot preservation for program and fallback images built from machine word operations.

`x_address` and `arm_address` connect emitted word displacements to a stack pointer after subtraction under allocation and alignment bounds. `x_adjust` and `arm_sub` cover the x86 adjustment suffix and Arm subtraction word. `arm_stack` and `x_stack` derive stack room from the native allocation arithmetic for an active frame with bounded inputs and aligned stack capacity. `spill_total` and `spill_adjust` bound mixed Arm spill histories and identify the encoded final size.

`write_agreement` checks both Lean extraction paths against the interpreter’s word-write loop on byte views. `prologue` and `prologue_patch` establish little-endian Arm emission and prefix replacement. `arm_caller` and `x_caller` derive frame bounds from accepted call, save and spill histories on active layouts with sufficient aligned entry stack.

### What remains to prove

`single_build_agreement` proves agreement between direct and general straight-line construction. `ArenaLoweringModel` covers SSA resolution, phi collapse, stack-base bounds and request accounting in a model apart from the native backend. The histories checked above need to follow from actual liveness and allocation decisions. Derive the initial reservation and scope invariants, complete lowering traces and the actual stack base through the linked instruction stream. Compose all allocator, register and builder paths through lowering for arbitrary requests, including dynamic ones, preserving results, charges and alignment.
