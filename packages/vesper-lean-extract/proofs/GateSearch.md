# Certificate AIG gate search and cone renaming

This proof checks the Vesper certificate kernel's literal arithmetic,
gate-search lower bound, finite scan body, and cone-renaming lookup.
The source declarations come from `packages/vesper-cert/src/aig.ves`,
`packages/vesper-cert/src/bitvec.ves`, and
`packages/vesper-cert/src/lib.ves`. Literal encoding is
`2 * variable + polarity`, with variable zero reserved.

## Scope

* `operands` characterizes the emitted gate operand validity test exactly:
  both literals are at least two and their variables strictly precede the
  gate's variable.
* `first` gives the exact natural-number interpretation of
  `first_consumer`. Under the stated bounds, `index_iff` and
  `before_first_has_no_gate` relate that starting index to the emitted gate
  predicate, so scanning cannot skip a legally placed consumer.
* `scan_fuel` checks the emitted fuelled loop block of `and_gate` against
  a finite ordered scan: the first matching row in either operand order
  returns its encoded gate literal, or zero if no row matches. The predicted
  result uses `UInt64` arithmetic and the same array lookup semantics,
  and the theorem requires an index plus remaining-count equal to the
  bound. Eleven units per remaining row plus ten units for exit are
  sufficient, with arbitrary extra fuel.
* `rename_exact` characterizes the emitted cone-map lookup in natural
  numbers under a no-wrap variable-range bound. `rename_preserves`
  proves valid output-variable bounds and exact polarity preservation;
  `omitted_or_outside_rejected` rejects an omitted gate or an out-of-range
  lookup (the fallback zero).

The eight public theorems use only the standard Lean axioms
`propext`, `Classical.choice` and `Quot.sound`.

The proof does not show that all callers establish the bounds, that a
complete AIG is well-formed, that every retained gate and root satisfies
a cone-equivalence theorem, or that all bit-vector operations and source
programs correspond to circuits. The scan theorem covers the extracted
loop block, not the entry wrapper or an entire refutation.

## Replay

Use the repository-pinned Lean 4.37.1 and a Vesper executable with Lean
extraction support. In a scratch directory, construct `full.ves` by
copying these source declarations exactly, in this order, with one blank
line between declarations:

1. `const FIRST_LITERAL` from `packages/vesper-cert/src/aig.ves`.
2. `pub fn gate_operands` from that file.
3. `pub fn first_consumer` from `packages/vesper-cert/src/bitvec.ves`.
4. `pub fn renamed` from `packages/vesper-cert/src/aig.ves`.
5. `pub fn word_at` from `packages/vesper-cert/src/lib.ves`.
6. `fn and_gate` from `packages/vesper-cert/src/bitvec.ves`.

Omit the surrounding imports and contract comments. Resolve the two
`at(in ...)` calls inside `and_gate` by spelling the source declaration
`word_at(in ...)`, as its imported alias resolves in the actual package.
Do not change any other expression. Keep the resulting source's terminal
newline.

Run the following commands from that scratch directory with the tools on PATH:

```text
vesper check full.ves
vesper emit --emit lean full.ves -o GateFullExtracted.lean
vesper emit --no-opt --emit lean full.ves -o GateFullNoOpt.lean
lean -o GateFullExtracted.olean GateFullExtracted.lean
```

Compare the two emitted files byte-for-byte. Copy this proof's
`GateSearch.lean` into the scratch directory and set `LEAN_PATH` to
that directory. Run:

```text
lean GateSearch.lean
```

The public `#print axioms` declarations must show only the standard
axioms above, with no generated native-check axiom or `sorryAx`.

For independent source-sensitive negative controls, separately change
the first operand guard from `< gate` to `<= gate`, use the lesser
instead of the greater literal in `first_consumer`, replace the
renaming polarity expression `(literal & 1)` with zero, and alter
the swapped row case by changing `r == a` to `r == b`. Extract and
compile each mutated module independently; the unchanged proof must
reject every mutant.
