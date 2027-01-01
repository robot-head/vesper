# Feature selection and executable source anchors

Paths below are relative to the Vesper repository root. Select a feature because it fits the task. Inspect the actual source at the checked-out revision; imports and qualified APIs may differ between packages. `vesper check --features --json`, `vesper lint --list-rules --json`, and `--explain` provide the running compiler's catalog. A feature documented here is not a blanket promise of compiler/backend support: use the fixture and its target-specific acceptance evidence.

| If the task involves… | Consider… | Read or test |
| --- | --- | --- |
| Resource owners, passing semantics, linear finalization | `linear`, `affine`, `copy`, `sink`, `in`, `inout`, `out`; distinguish ownership transfer from a borrow | `examples/transaction.ves`; `examples/wal/src/lib.ves`; `examples/rejected/error_unwind.ves` (negative) |
| Reading a configuration field while writing sibling state | `inout x.{field, other}` plus explicit call-site modes; reject overlaps including ancestor/descendant places | `examples/projections.ves`; `tests/vesper/slice_projections/` |
| Arithmetic on potentially invalid input | Checked operators and `Fail[RuntimeError]`, `handle Fail[...]`, explicit width and overflow semantics | `examples/checked_math.ves`; `tests/vesper/checked_arithmetic/`; `tests/vesper/checked_arith_builtins/` |
| Conditional cleanup, early exits, ownership and failure | `while let`, `guard let ... else`, `errdefer`, `defer`; preserve evaluation/escape semantics and import the sugar | `tests/executable/errdefer-linear/src/main.ves`; `tests/executable/sugar-scope-exits/src/main.ves`; `tests/vesper/loops/let_else_evaluates_once_and_exposes_mutable_bindings.ves` |
| Option/Result propagation and iteration | `??`, `!?`, `?`, total `try_get` or supported `s[?i]`; use actual collection/iteration API | `packages/vesper-std/core/src/option.ves`, `result.ves`, `iter.ves`, `iter_comprehensions.ves`; `tests/cli/chapter-sugar/`; `tests/vesper/for_sequences/` |
| Function composition, domain sugar, named policies | Lexical sugar definitions, pipeline forms, standard core modules, contextual models | `packages/vesper-std/sugar/src/lib.ves`; `packages/vesper-std/core/src/pipe.ves`, `control.ves`, `pipeline.ves`; `tests/cli/chapter-pipeline/` |
| Generic constraints and alternative implementations | Square-bracket generics; `trait`, canonical `impl`, lexical `model` selection, effect-row parameters | `examples/traits/shapes.ves`; `tests/vesper/bounded_generics/`; `tests/vesper/source_models/` |
| Scratch storage or constructor reuse | `region r(cap = ...)`, nonescape/accounting, `@fip`, pre-reserve sequence capacity | `tests/vesper/regions/region_with_cap.ves`; `tests/vesper/regions_backends/accounting.ves`; `tests/vesper/fip/` |
| Owned or borrowed streams | `gen fn`, `linear gen fn`, owned iteration vs `inout` partial iteration and explicit `drain` | `tests/vesper/for_sequences/linear_generator_discharges_linear_captures_and_locals.ves`; `tests/vesper/loops/for_inout_stream_preserves_the_tail_after_break.ves` |
| Cancellation and async resource custody | Lexical effects, continuation modes, `escrow`/`reap` with scoped grades and actual completion protocol | `examples/continuation_fission.ves`; `examples/continuation_fission_batch.ves`; `tests/vesper/clause_handlers/` |
| Wire bytes or native layout | `wire struct`, endian field types, views and exact byte layout; preserve validation and failure | `tests/vesper/wire_structs/values.ves`; `tests/vesper/wire_views/own_decoder.ves` |
| Boundary tables and test selection | `test` blocks, named `// @case` rows, exact modes in case arguments; inspect executed and not-run counts | [Parameterized test recipe](testing-cases.md); `packages/vesper-std/core/src/option.ves`; `packages/vesper-prism-h3/src/varint.ves` |
| Checked properties, resource and effect budgets | Refined types, ghost state, contracts and grades; use supported verification and explicit negative controls | `tests/vesper/refinement_ranges/`; `tests/vesper/ghost_state_return/`; `docs/proof-audits.md`; `docs/manuscript/VALIDATION.md` |

## Example: projection-aware update

A full mutable receiver obstructs a sibling borrow. When the body actually needs only one field, use a projected mode rather than cloning the entire object. The following example uses modular increment intentionally, avoids a checked failure across the loan, and returns 42.

```vesper
copy struct Counter {
    value: u64,
    configuration: u64,
}

fn advance(inout counter.{value}: Counter, in amount: u64) {
    counter.value = counter.value +% amount;
}

fn main() -> u64 {
    let mut counter = Counter { value: 1, configuration: 41 };
    advance(inout counter, in counter.configuration);
    counter.value
}
```

See `examples/projections.ves` for an existing full example. If the function also mutates `configuration`, the same borrowing pattern is not valid. Do not weaken that diagnostic.

## Example: deliberate checked failure

A typed checked operation is not the same as a wrapping one. Keep failure explicit and handle it only where the caller can establish the invariant on both exits. This example returns 42 for division by zero:

```vesper
fn divide(d: i64) -> i64 eff [Fail[RuntimeError]] {
    84 / d
}

fn main() -> i64 {
    handle Fail[RuntimeError] in {
        divide(0)
    } with {
        return value => value,
        raise(error, _) => match error {
            RuntimeError::DivisionByZero => 42,
            RuntimeError::IndexOutOfBounds => 0,
        },
    }
}
```

See `examples/checked_math.ves`. With a live `linear` owner, first establish an exit protocol such as the one in `examples/wal/src/lib.ves`; a handler alone does not consume the owner.

## Read the real diagnostics

Examples of focused CLI discovery:

```text
vesper lint --features --json
vesper lint --explain field-projections --json
vesper check --explain E0301 --json
vesper lint --explain L0101 --json
```

The `agent_hint` is a recommendation, not a license to change semantics. In particular, a suggestion to use wrapping arithmetic, tolerant float comparison, a fallback value, or a weaker parameter mode needs the original contract to justify it. Verify behavior after adopting syntax; a matching textual pattern is not an equivalence proof. Some Vesper proof extraction paths depend on exact supported source shapes; retain a known supported shape unless extraction and proof tests pass with the new one.
