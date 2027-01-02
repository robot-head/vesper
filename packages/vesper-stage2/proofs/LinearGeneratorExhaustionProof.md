# Linear generator exhaustion proofs and replay

This directory holds source-extracted and compiled-PlaceIR Lean proofs for linear
generator custody and exhaustion, anchored on
[`tests/vesper/for_sequences/linear_generator_transfers_linear_items_across_resumption.ves`](../../../tests/vesper/for_sequences/linear_generator_transfers_linear_items_across_resumption.ves).
All modules replay with zero warnings and standard Lean axioms only (`propext`,
`Classical.choice`, `Quot.sound`), and connect to
`Vesper.LinearExhaustionBridge.liveDebt_balance` (`lean/LinearExhaustionBridge.lean`)
and `Vesper.LinearCorrespondence.elements_exhausted`
([`LinearCorrespondence.lean`](LinearCorrespondence.lean)).

Chapter 1 criterion 18 remains open while the premises listed in
[Remaining simulation premises](#remaining-simulation-premises) hold (tracked by
open issues [#7802](https://github.com/robot-head/vesper/issues/7802) and
[#12568](https://github.com/robot-head/vesper/issues/12568)).

## Module architecture

| Module | Role | Verified theorems |
| --- | --- | --- |
| [`LinearGeneratorCustody.lean`](LinearGeneratorCustody.lean) | `custodyProgram%` elaborator decoding unmodified `--emit hir` and `--emit ir` JSON, occurrence-tracking PlaceIR custody machine (`evalEntry`, `resumeFrame`), symbolic `liveDebt` / `elements_exhausted` soundness, finite delegation chains, checked container indexing (`checkIndexSchedule`), and continuation capture/resume/abort transitions (`ExtFrameAction`). | 22 |
| [`LinearGeneratorResumptionProof.lean`](LinearGeneratorResumptionProof.lean) | Kernel-checked split-and-resume proofs over compiled `resumptionProgram` and `equalTicketsProgram` (`Ticket { amount: 14 }` × 3), deriving all linear occurrence serials directly from HIR/PlaceIR and proving `liveDebt [] pf.state.trace = some pf.state.live` at borrowed `break` plus `FrameChecked`, `liveDebt_balance`, and `elements_exhausted` after owned resumption. | 6 |
| [`LinearGeneratorExtractProof.lean`](LinearGeneratorExtractProof.lean) | Kernel-checked poll trace (`10`, `11`, `21`, `none`) and `$generator_exhaust` / `main$fuel` (`some 42`) checks on the computable total `$fuel` projection of `vesper emit --emit lean` for the delegated resumption fixture. | 2 |
| [`LinearGeneratorObserveProof.lean`](LinearGeneratorObserveProof.lean) | Symbolic and kernel-checked custody invariants over `ObserveExtract` (`begin_chrono`, `obs_mint`, `obs_sink`, `obs_consume`, Chrono journal append, idempotent double-consume, 6-occurrence borrowed-`break` + owned-resumption lifecycle, and omitted-cursor negative control) connected to `Vesper.LinearExhaustionBridge.liveDebt_balance`. | 7 |
| [`LinearGeneratorWitnessProof.lean`](LinearGeneratorWitnessProof.lean) | Symbolic and kernel-checked invariants over `StreamWitnessExtract` (`pure_row_iff`, `use_whole` borrow vs owned move/reuse, `leave_loop` `LinearCode::StreamExit` guard, `generator_cursor` / `linear_generator_cursor` witness gate distinguishing witness-less user linear structs, affine frames, enums, and carriers from generated linear frames, and `stream_item`), connected to `Vesper.LinearExhaustionBridge.liveDebt`. | 7 |

The emitted-Lean modules (`LinearExtracted`, `ResumptionGeneratorExtract`,
`ObserveExtract`, and `StreamWitnessExtract`) each define the shared `Vesper`
prelude, so each proof module imports at most one emitted Lean module.

## Extracted production sources

| Source | Blob SHA | Extracted items |
| --- | --- | --- |
| `tests/vesper/for_sequences/linear_generator_transfers_linear_items_across_resumption.ves` | `84d1794a7b44c96191a02fc2e6e717a99b4655d2` | Full fixture (`--emit hir`, `--emit ir`, `--emit lean`) |
| `packages/vesper-run/src/observe.ves` | `76d3576fdcce8c3dbed21d4685674e450708b7b6` | `MAX_RESOURCES`, `MAX_EVENTS`, `MAX_KINDS`, `ENTRY_LIVE`, `ENTRY_CONSUMED`, `MINT`, `SINK_MOVE`, `UNPACK`, `WRITE`, `Observation`, `Obs`, `obs_mint`, `obs_consume`, `obs_entries`, `obs_entry_kind`, `obs_entry_live`, `begin_chrono`, `journal`, `obs_sink` |
| `packages/vesper-check-data/src/util.ves` | `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25` | `add`, `inc`, `inc32`, `w`, `n32`, `u32_at`, `u8_at` |
| `packages/vesper-check-data/src/names.ves` | `a04182bb8227c36fb232e73fd8a918191dbdb328` | `GENERATOR_STATE_FIELD`, `Names`, `names_sized`, `hash_bytes`, `start`, `end`, `spells`, `grow`, `grow_to`, `lookup`, `intern`, `intern_hashed` |
| `packages/vesper-check-data/src/types.ves` | `66ece8be531b7b05f630f6bf6371e39d1141a24f` | `TyKind`, `TyMode`, `TypeNode`, `RowNode`, projected `Types`, `node`, `kind`, `name`, `arity`, `arg`, `row` |
| `packages/vesper-check-data/src/world.ves` | `fe272e7262bc5f6adf2846132a611ab5994b899f` | `Adt`, `Variant`, `Field`, projected `World`, `adt`, `variant`, `field`, `lookup`, `find_field` |
| `packages/vesper-place-ir-lower/src/ops.ves` | `45e852e4815409ca62e86f81af8c617a50f43742` | `STREAM_RESULT`, `generator_cursor`, `linear_generator_cursor`, `stream_item`, `pure_row` |
| `packages/vesper-stage2/src/linear_transfer.ves` | `99f33982c0af48986205563240ff1ef87d719618` | Full module (`Own`, `FIELD_MODALITY_LINEAR`, `tracked_field`, `state_debt`, `use_whole`, `incompatible_exit`, `join_states`) |
| `packages/vesper-stage2/src/linear.ves` | `bf5fa35cc18f4c773f323b5f58cbb41424f9629f` | `LinearCode`, `LinearFault`, `no_fault`, `report_stream_abort`, `report_stream_control`, `leave_loop` loop-exit guard |

## Compiler-derived custody lifecycle

`custodyProgram%` reads linear ADT declarations (`Ticket`,
`_generator_frame_tickets`, `_generator_continuation__generator_frame_tickets`,
`_generator_frame_delegated`,
`_generator_continuation__generator_frame_delegated`) from unmodified
`--emit hir` JSON and basic blocks from unmodified `--emit ir` JSON. Every
occurrence serial is assigned monotonically by `evalEntry` rather than supplied
as a premise.

On both `resumptionProgram` (`10`, `11`, `21`) and `equalTicketsProgram` (`14`,
`14`, `14`):

- Pausing at the borrowed-loop exit (`main` block `2`) leaves exactly 5 linear
  values live: `live = [20, 18, 6, 3, 1]`.
  - Serial `1` is the captured `Ticket` inside the generator frame (live).
  - Serial `3` is the outer cursor `_generator_frame_delegated` in `$slot3_cursor` (live).
  - Serial `6` is the active inner delegated frame `_generator_frame_tickets` (live).
  - Serials `12`, `15`, and `19` are temporary `_generator_frame_tickets` wrapper
    frames created by `Seq Replace` transitions and immediately retired by
    `$generator_exhaust` (not live).
  - Serial `17` is the first yielded `Ticket` consumed before `break` (not live).
  - Outer continuation serials `[2, 4, 7, 9, 20]` and inner continuation serials
    `[5, 10, 11, 13, 14, 16, 18]` leave only their latest active states (`20`,
    `18`) live while all earlier replaced continuations are retired.
- Resuming the paused frame by value (`resumeFrame`) returns `42`, leaves
  `live = []`, matches the uninterrupted run's trace and minted-kind table across
  all 51 distinct linear occurrences, and discharges every occurrence once under
  `FrameChecked`, `liveDebt_balance`, and `elements_exhausted`.

## Replay command

```text
aspect manuscript linear-exhaustion-replay -- LEAN VESPER [WASMTIME]
```

Defined in [`.aspect/linear-exhaustion-proof.axl`](../../../.aspect/linear-exhaustion-proof.axl),
the task runs static `audit_code` checks, builds the transitive trunk `lean/`
dependency DAG, emits fresh HIR/PlaceIR/Lean artifacts, applies computable total
`$fuel` projections, compiles all proof modules with zero warnings and exact
`#print axioms` audits, replays every compiled module independently through
`tools/proof-audit/ModelAudit.lean`, and executes all backend, Chrono, negative,
and mutation controls.

## Controls

### Positive multi-backend controls

Each fixture checks with zero diagnostics and evaluates to `42` on `vesper run`,
`vesper run --no-opt`, `vesper jit`, Linux x86-64 native `vesper build`, and
`vesper build --target wasm32-wasip2` executed with `wasmtime run --invoke 'main()'`.
The task also runs `vesper test` on the unmodified repository fixture.

| Control | Description |
| --- | --- |
| `delegated_resumption` | Repository fixture with `main` exported for Wasm: borrowed `break` + owned resumption across `delegated` → `tickets` (`10 + 11 + 21`). |
| `equal_valued_tickets` | Identical delegated structure with three indistinguishable `Ticket { amount: 14 }` payloads. |
| `witnessless_borrowed_stream` | User-written `linear struct Src { n: u64 }` without `$generator_exhaust`, iterated with `inout` and unpacked explicitly. |
| `chained_delegation_resumption` | Three-stage `linear gen fn` delegation chain (`top` → `mid` → `leaf`) with borrowed `break` and owned resumption. |
| `resumptive_effect_linear_generator` | `linear effect Bonus` handled around `(inout c).next()` polls and `(sink c).drain()` with one-shot continuation resumption (`17 + 25`). |

### Chrono `tool-facts top --chrono` controls

- `witnessless_borrowed_stream` and `direct_equal_tickets` (three non-generator
  `Ticket { amount: 14 }` values unpacked to `42`) succeed with
  `schema == "vesper.tool-facts/1"`, `observer_truncated == false`,
  `obligations == []`, non-empty `MINT` entries (tag `0`), and identical sorted
  `MINT` and `UNPACK` (tag `3`) serial multisets.
- Single-file `delegated_resumption` returns a non-zero exit with
  `not yet supported` on stderr because `packages/vesper-cli/src/tool_facts.ves`
  invokes `dh_run_chrono` / `dh_run_observed` without a Stage 2 generator
  session fallback.

### Negative controls

Each control fails `vesper check --json` with the exact diagnostic codes below
and exits non-zero from `vesper run`, native `vesper build`, and Wasm
`vesper build --target wasm32-wasip2`.

| Control | Diagnostic codes |
| --- | --- |
| `omitted_sink_call` | `["E0314"]` |
| `unconsumed_borrowed_ticket` | `["E0302", "E0302"]` |
| `omitted_cursor_resumption` | `["E0302"]` |
| `owned_loop_break` | `["E0302"]` |
| `double_use_ticket` | `["E0303"]` |
| `double_use_cursor` | `["E0303"]` |
| `witnessless_owned_linear_stream` | `["E0302"]` |
| `abort_across_live_linear_cursor` | `["E0402"]` |

### Single-occurrence mutation controls

Each mutation matches exactly one substring in the extracted production source.
Lean rejects the mutated model via `decide +kernel` (`= false` with standard
axioms only), and the Linux native harness exits with the listed failure code.

| Mutant | Source edit | Native exit |
| --- | --- | --- |
| `observe_consume_live` | `observe.ves`: `o.states.try_set(at, ENTRY_CONSUMED);` → `ENTRY_LIVE` | `3` |
| `witness_mode_bypass` | `ops.ves`: `mode == TyMode::Linear` → `mode != TyMode::Copy` | `5` |
| `witness_field_bypass` | `ops.ves`: `find_field(...) != NONE32` → `== NONE32` | `3` |
| `owned_break_bypass` | `linear.ves`: `if to_exit && frame.must_exhaust {` → `if false && frame.must_exhaust {` | `7` |

## Remaining simulation premises

Chapter 1 criterion 18 stays open until the following premises are closed:

1. **HIR and PlaceIR custody machine gap**: `Vesper.LinearGeneratorCustody.evalEntry`
   decodes unmodified `--emit hir` and `--emit ir` JSON and derives monotonic
   occurrence serials in Lean. It does not prove a mechanized refinement from the
   full generator state-machine lowerer (`packages/vesper-sugar/`,
   `packages/vesper-place-ir-lower/`) or from `packages/vesper-run/src/machine.ves`
   over arbitrary Vesper ASTs.
2. **Native and Wasm codegen simulation premise**: `ext_backend_simulation_exhaustion`
   links compiled execution to `extLiveDebt_balance` through an explicit
   `ExtTraceSim` hypothesis asserting a trace-preserving step relation between
   backend execution and `ExtFrameAction`. Native x86-64/AArch64 machine code and
   Wasm instructions are validated empirically across evaluator, JIT, native, and
   Wasmtime runs rather than by a mechanized backend refinement proof.
3. **Projected records and `Names::spells` slice-equality adapter**:
   `StreamWitnessExtract` projects `Types`, `World`, `Lc`, `Lp`, `Ex`, and the
   `leave_loop` guard to the fields read or written by the extracted functions,
   and replaces `self.text[start..end].eq(in bytes)` inside `Names::spells` with
   an elementwise `try_get` loop so `vesper emit --emit lean` emits a pure total
   `$fuel` projection. The native harness checks both the unmodified and
   projected `Names::spells` versions separately.
4. **Arbitrary AST checker completeness**: `LinearGeneratorWitnessProof` and
   `LinearCorrespondence` prove soundness of the extracted ownership transfer,
   exhaustion-witness predicate (`generator_cursor`, `linear_generator_cursor`),
   and loop-exit fault guard. The full AST walk in
   `packages/vesper-stage2/src/linear.ves` and `owned_stream_targets` in
   `packages/vesper-place-ir-lower/src/ops.ves` are not yet extracted end-to-end
   as a single kernel-replayed theorem over arbitrary source programs.
5. **Single-file generator `tool-facts top --chrono` host path**: `vesper tool-facts
   top --chrono` emits live `Obs` journals for non-generator programs, while
   single-file `gen fn` observation through `dh_run_chrono` is declined by
   `packages/vesper-cli/src/tool_facts.ves`.
