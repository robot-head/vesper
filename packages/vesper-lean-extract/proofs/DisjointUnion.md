# Disjoint-wire addition folding

The Sundance term builder uses `disjoint_union` in
`packages/vesper-sundance/src/terms.ves::folded_arithmetic` for a
checked or wrapping wide addition when one operand wire at every
position is canonical false. This proof relates the actual optimized
Lean extraction of that helper to a finite row model, then proves its
unsigned and signed arithmetic semantics under a wire valuation.

## Scope

- `loop_fuel` and `exact` relate the emitted finite loop and complete
  fuelled entry to ordered reads of both operands. The entry requires
  the left array's size to be below 2^64. Fuel
  `extra + 11 * left.size + 4` suffices.
- `rows_properties` and `result_rows` prove exact output length,
  prefix preservation, and per-position selection of the other wire
  when one operand is false. The row model's prefix size and natural
  index must agree; its index plus remaining count must fit.
- `rejects_missing` and `rejects_overlap` prove rejection when a
  required right operand is absent or both present operands at a
  processed position are different from the false wire.
- `row_bit_sum`, `value_sum`, `unsigned_bound`, and
  `unsigned_fold` establish that an accepted source union, for equal
  operand widths, denotes the exact unsigned sum and fits that width.
- `signed_value_sum`, `signed_bound`, and `signed_fold` use the
  two's-complement value (the high bit has negative weight). An accepted
  source union, with equal nonzero widths, denotes the exact signed sum
  and fits the signed range.

All arithmetic statements quantify over an arbitrary Boolean valuation
of wires, with the canonical falsity wire assumed false. The source
helper recognizes structural false wires, not arbitrary semantic
equivalences, so it may decline some semantically disjoint pairs.
It processes the left operand's length; a longer right operand is
not rejected by the helper, and equal widths are an explicit
precondition for the arithmetic result theorems.

The 13 public theorems use only standard Lean assumptions
`propext`, `Classical.choice` and `Quot.sound` (or a subset).

The proof does not establish that all callers supply these premises,
that the canonical false wire is actually false in every circuit, or
that the surrounding folding stage, signed-overflow checker, wrapping
lowering, general term translation and solver are sound.

## Replay

Use the repository-pinned Vesper executable and Lean 4.37.1. In a
scratch directory, copy the complete `fn disjoint_union` declaration
from `packages/vesper-sundance/src/terms.ves` verbatim into
`union.ves`, including its terminal newline. No imports, handwritten
helpers, or semantic replacements are required.

From the scratch directory, with the tools on PATH, run:

```text
vesper check union.ves
vesper emit --emit lean union.ves -o DisjointUnionExtracted.lean
lean -o DisjointUnionExtracted.olean DisjointUnionExtracted.lean
```

The repository-pinned executable supports the ordinary optimized
extraction of this projection. Its `--no-opt` extraction rejects the
projection with `not yet supported by vesper`; this proof does not
claim optimizer equivalence.

Copy `DisjointUnion.lean` from the proof directory into the scratch
directory and set `LEAN_PATH` to that directory. Run:

```text
lean DisjointUnion.lean
```

Inspect the printed axiom lists: they must contain only the standard
axioms above, and must not contain `sorryAx` or generated native-check
axioms.

For independent source-sensitive negative controls, separately mutate
the first successful branch to push `x` instead of `y`, the second to
push `y` instead of `x`, the overlap branch to push `x` rather than
reject, and the right operand read to use `a.try_get(i)?` instead of
`b.try_get(i)?`. Each mutated source must check, extract, and compile
its generated Lean definitions, while the unchanged proof rejects it.
