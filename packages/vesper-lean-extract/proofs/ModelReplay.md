# Sundance SAT-witness replay correspondence

`ModelReplay.lean` relates the optimized Lean extraction of Sundance's
wire decoding and `replay_word_model` to a finite mathematical replay over
word arrays. It also connects replay success to Boolean-valued output,
the exact number of input and gate rows, and a true decoded root.

## Scope

- `read_exact` interprets the emitted `concrete_wire` (and its
  `model_bit` helper) as a natural array index and polarity read. An
  array smaller than 2^64 cannot admit variable zero through the wrapped
  index. Missing values return `none`.
- `input_literal` gives the exact positive wire encoding when the index
  plus one is less than 2^63; `opposite_var` preserves the variable and
  flips polarity.
- `gate_loop_fuel` relates the actual extracted gate loop and root check
  to ordered finite evaluation, appending the AND of the two decoded
  operands or rejecting a missing operand. Five units of fuel per gate
  plus four at exit suffice under the stated index/remaining-count equality.
- `input_loop_fuel` relates the actual input loop and its composition
  with the gate loop to ordered reads, rejecting missing and non-Boolean
  input bits.
- `replay_fuel` connects the complete emitted fuel companion with the
  finite model, including short input and unequal gate-array guards. The
  input and two gate-array sizes must be below 2^64. Its fuel is
  `extra + 5 * left.size + 12 + 7 * input_count`.
- `collect_inputs_sound`, `replay_rows_sound`, and `replay_success`
  jointly prove that an accepted replay has Boolean-valued assignments,
  exactly input_count + gate_count words, and the decoded root equal to one.

The nine public proofs depend only on the standard Lean axioms
`propext`, `Classical.choice` and `Quot.sound`.

This is correspondence for the SAT witness replay, not a proof of all
model validation, caller-established bounds, circuit well-formedness
or the solver's completeness or UNSAT soundness; it does not connect
arbitrary source terms to their circuit representations.

## Replay

Use Lean 4.37.1 and the repository-pinned Vesper executable. In a scratch
directory create `model.ves` by copying these declarations from the
production source, in order with one blank line between them:

1. `pub const LITERAL_RADIX` from `packages/vesper-sundance/src/dpll.ves`.
2. `pub copy enum RangeOp` and `pub struct Operation` from
   `packages/vesper-cert/src/word_range.ves`.
3. `pub struct Builder` from `packages/vesper-sundance/src/bitvec.ves`.
   Resolve the qualified field type `@vesper/cert::word_range::Operation`
   to the copied `Operation` declaration.
4. `pub fn input_bit`, `pub fn opposite`, `fn model_bit`,
   `pub fn concrete_wire`, and `pub fn replay_word_model` from
   `packages/vesper-sundance/src/word_proof.ves`.

Omit surrounding imports and comments. Do not change any other source
expression. Keep the terminal newline. With both tools on PATH, run:

```text
vesper check model.ves
vesper emit --emit lean model.ves -o ModelReplayExtracted.lean
lean -o ModelReplayExtracted.olean ModelReplayExtracted.lean
```

The pinned executable supports the ordinary optimized extraction for
this projection. Its `--no-opt` extraction path refuses the projection
with `not yet supported by vesper`; the proof makes no
optimized-versus-unoptimized equivalence claim.

Copy `ModelReplay.lean` to the scratch directory, set `LEAN_PATH` to
that directory and run:

```text
lean ModelReplay.lean
```

The `#print axioms` output for every public theorem must list only the
standard axioms above, without `sorryAx` or generated native-check axioms.

For source-sensitive negative controls, independently replace the literal
polarity operand `wire % LITERAL_RADIX` with zero, replace the gate's
`a & b` with `a | b`, permit input bit two by changing `bit > 1` to
`bit > 2`, or accept the false root by changing the final comparison
to `Option::Some(0)`. Each mutant must pass Vesper check, extraction and
compilation of its generated Lean module; the unchanged proof must
reject it.
