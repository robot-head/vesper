# Actual source old-entry equality and checked wire interpretation

This item-7 source proof concerns the actual source symbolic equality
encoder and the structural checked Eq circuit path. It distinguishes a
callee's actual original entry snapshot from its current local slot, and
separates the source encoder, the checked gate structure, its supplied
Boolean valuation and the actual solver response. It does not change the
compiler, claim whole source typing or runtime memory correspondence, or
prove the SMT solver sound.

## Exact source and projection boundary

The standalone [EqSourceReplay.md](EqSourceReplay.md) fixture uses these
source Git blobs:

| Path | Blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |
| packages/vesper-sundance/src/word_proof.ves | e9680323a219be36458e138767885a87cd10f6cc |
| packages/vesper-sundance/src/bitvec.ves | 842a70e2903d9f88bc9e3c81e88f2cdae2370911 |
| packages/vesper-sundance/src/lib.ves | 06f2a5f1d180bdc6a68d7c07c0c8f98fdbba3e3e |
| packages/vesper-cert/src/bitvec.ves | b5e921d94f0db4ac3625f4ae2f10709a6dfd944b |
| packages/vesper-cert/src/lib.ves | 7d8231a4550ba67ff054671d6473f96b017d646b |
| packages/vesper-sundance/src/word_range.ves | 8e717ec403cbc7de355e3f0f95c049bece07b89b |
| packages/vesper-ast/src/lib.ves | b24f4e8beccbee99e3bfaebefe87494698969822 |
| packages/vesper-ast/src/refined_values.ves | ad16687ab103ebe14a5b89e7b1f531be7608b549 |
| packages/vesper-ast/src/generators.ves | 03f4c107561db525f508dc47fab6816103708c6a |
| packages/vesper-ast/src/lower.ves | d41f387445cfe0008ae185e2c0b9ff1a86d38ce0 |

The retained source functions include `env_value`, `lookup`,
`place_value`, `place_root`, `place_step`, `project`, `kid`,
`kid_index`, `is_cell`, `read_content`, `term_of`,
`constant_term`, `op_of`, `encode`, `encode_pred`, and the original
`exit_check` body. The finite AST query, declared type and spelling
adapters are explicit: they are not a proof of actual parser/interner or
all source type recognition.

The original Sundance `binary`, `words_equal`, limb reads, `both`,
`from_literal`, `holds` and `context` bodies retain the actual
equality path. The copied word_proof `predicate`, `reduced_predicate`,
`raw_predicate`, `combine`, `conjunction` and input wire helpers
select actual equality and checked Boolean combination. The bitvec
builder `gate`, `or`, `xor`, `equal`, `bitwise` and operand
guards retain the actual source bodies. The cert bitvec checks
`valid_words`, `and_gate`, `or_gate`, `xor_gate`, `different_wire`,
`check_equal`, `literal_predicate`, `reflexive_predicate`,
`rewrite_bitwise` and `check_bitwise` retain their actual source
logic. Qualified calls are flattened to local equivalents; the cert and
builder negation functions are named distinctly and the numeric bitwise
codes are prefixed to separate them from source operator strings.

The fixture explicitly projects the selected bitwise tail of build_word,
the record operation to an observation field, and unrelated non-equality
arithmetic and less-than branches to refusal adapters. The production
word-range recorder modifies only its operations field; the observation
adapter does not alter the gate arrays. Builder inputs and left/right
gate arrays retain their source shape. Prover and AST retain the source
fields needed by the admitted paths, not the complete checker state.
The unused refusing non-Eq known_factor adapter has a 64-bit return
payload in the proof projection. The actual original Eq branch never
enters this adapter. No supplied fake gate result or SAT answer is part
of the admitted native fixture.

Source `exit_check` reads the actual current local at each post slot
and passes the real ORIGINAL entry array to its check callback. The
fixture uses an explicit observation-only check adapter, which performs
actual `encode_pred` and `holds` and logs the produced wire, descriptor
and reach. Success here means successful observation, not a real
PROVED verdict. Refined-option, unrelated result/solver behavior and
arbitrary source postcondition typing remain outside this projection.

## Actual finite source proofs

`OldLookupTrace` records actual reverse lexical rows; the first
matching row is selected after any finite admitted sequence of nonmatching
rows. Actual emitted source `lookup` returns that index, and
`env_value` selects the binder before looking in old rows.
`actual_name_place` combines actual source expression/root selection,
empty-step projection and scalar non-cell content read. The finite
unsigned `term_of` theorem reads the actual ordered source arena
wires, including missing-row refusal and its nonwrapping interval
premise. It does not interpret a descriptor offset as a numeric value.

The actual name encoder gives named constants precedence, then uses the
actual place/term source branch if the constant lookup declines.
The source Eq operator selection and binary dispatch cutpoints retain
their actual input observation premises. The actual Eq branch builds
operand definedness first, runs words_equal and constructs the Boolean
term. The actual words_equal direct (up to 64 bits) and two-limb paths,
and holds' defined/value conjunction retain exact call results and
source state transitions. These are actual source cutpoint and
admitted-path statements, not a theorem that arbitrary AST query
observations or all admitted leaf calls complete.

## Checked Eq gate meaning

A GateValuation respects actual indexed AND-gate rows and actual wire
polarity. It is an explicit valid interpretation premise, not a solver
claim. The actual cert AND scan is replayed from a finite sequence of
real ordered or reversed matching and nonmatching rows at the original
first-consumer index. The checked AND result has a real matched-row
origin or the actual same-wire identity case. The actual cert XOR and OR
computations compose these exact checked AND results, not externally
asserted output truth.

The actual different_wire loop replays a finite admitted sequence of
actual checked XOR and OR results at the ordered source bit indices.
The emitted loop uses real nonzero guards and returns its actual
accumulator. `diff_suffix_covers` establishes coverage of every operand
index under an explicit finite nonwrapping array-size bound. The actual
check_equal prefix validates actual nonempty equal width and supplied
actual valid_words computation on the inserted output wire. Its tail
compares the nonzero difference complement to the proposed output.
`actual_checked_equal_meaning` combines the actual completed difference
trace, actual accepted check_equal result and true output in a valid
AIG valuation to derive equality of every corresponding original
operand wire bit. It is conditional on these actual finite trace
premises, not an inverse classification of every arbitrary successful
short-fuel checker execution.

The word-value fold and limb algebra relate equal-width equal bits to
equal unsigned words in a supplied valuation. The actual initial
contradiction and held-definedness semantics are separate. Native
independent graph controls exercise the real literal/reflexive shortcuts
and the wide limb path; the kernel checked-equality theorem targets the
admitted structural checked path, not a full symbolic theorem of all
shortcut/rewriting branches or arbitrary builder preservation.

## Actual postcondition and semantic boundary

The emitted original exit_check loop forwards every actual selected
post/current slot and the original old entry array to its observation
callback. Missing holder refuses with declined; the finite admitted
post trace composes the original loop to its actual return under the
represented callback results and absent result predicate. The observer
itself performs the actual encode_pred and holds calls and appends the
actual selected descriptor, binder, reach and held goal; it neither
asserts a final numeric value nor runs the real proof solver. No atomic
rollback assumption is made.

For a real nonquiet source proof, the actual accepted solver response
must imply the reached held goal in a valid AIG interpretation. Caller
summary assumptions need their actual reached goal and corresponding
old argument terms, rather than arbitrary descriptor identity. Under
these premises, Eq truth gives equality of actual operand words and
holds constrains definedness. A real general solver-refutation theorem,
full source-to-caller summary equivalence and Chapter 1 criterion
closure are outside this proof.

## Replay

Use the repository-pinned Vesper and Lean 4.37.1. Save the exact fixture
as EqFull.ves including its final newline, check and build it, and
execute the native artifact. The expected exit is 42. The matrix
contains 12,288 ordinary graph valuations (widths 1–128, two scalar
kinds, six operand modes, eight independent input patterns), four
source refusal controls, one false-definedness control, one named
constant precedence control, one malformed certificate control, and
two original source exit-check controls. The graph interpreter
independently evaluates actual returned topological gate arrays and
compares goal/defined/held truth against fixture input semantics.

Generate EqFull.lean from the normal unmodified
`vesper emit EqFull.ves --emit lean` output. Exact fixture SHA-256:
`d711ad966035f6612cf7c133940d0114a9a27b7032e0da33b0eb6bbc9c86be33`.
Normal generated source SHA-256:
`c2bf49674b36eb2170c0183c0f9a1a86219c31e8f4e975780b047918e1ad5348`.
Compile it under Lean `--trust=0`, then compile the following modules
in order with the same local search path and trust setting:

1. EqGateMeaning
2. EqWordMeaning
3. EqSelector
4. EqAnd
5. EqXor
6. EqDiff
7. EqTerm
8. EqEncode
9. EqWords
10. EqExit

The 67 audited statements expect only standard Lean axioms or none.
These modules do not import other generated modules or pending proofs.

## Source mutation controls

Each exact one-occurrence replacement applies separately to the
unmodified fixture. These are test data, not automation scripts. The
mutated fixture should check and build but its native control must
refuse (101 ordinary, 103 incompatible kind, 104 definedness,
105 named constant, 106 malformed certificate or 107 original post
slot/old/skip). The mutations are native, not kernel mutant proofs.

```json
[
  {
    "name": "binder_precedence",
    "from": "if sym == pred.binder {\n        return value;",
    "to": "if sym != pred.binder {\n        return value;",
    "occurrences": 1
  },
  {
    "name": "lookup_wrong_name",
    "from": "if l.name == name {\n                return i;",
    "to": "if l.name != name {\n                return i;",
    "occurrences": 1
  },
  {
    "name": "old_place_bypassed",
    "from": "env_value(in pred, value, in old, root)",
    "to": "value",
    "occurrences": 1
  },
  {
    "name": "term_offset_wrong",
    "from": "bits.push(p.wires.try_get(v.at +% i)?);",
    "to": "bits.push(p.wires.try_get(i)?);",
    "occurrences": 1
  },
  {
    "name": "constant_precedence_removed",
    "from": "if let Option::Some(t) = constant_term(in a, inout p, e, want) {\n            return Option::Some(t);",
    "to": "if let Option::Some(t) = constant_term(in a, inout p, e, want) {\n            return term_of(in p, value);",
    "occurrences": 1
  },
  {
    "name": "encode_rhs_duplicate",
    "from": "let y = encode(in a, inout p, in pred, value, in old, e.c, next, inout nodes)?;",
    "to": "let y = encode(in a, inout p, in pred, value, in old, e.b, next, inout nodes)?;",
    "occurrences": 1
  },
  {
    "name": "op_eq_inverted",
    "from": "return Option::Some(Op::TermEq);",
    "to": "return Option::Some(Op::TermNe);",
    "occurrences": 1
  },
  {
    "name": "binary_eq_inverted",
    "from": "Op::TermEq => Option::Some(words_equal(inout ctx.g, in a.bits, in b.bits)?),",
    "to": "Op::TermEq => Option::Some(opposite(words_equal(inout ctx.g, in a.bits, in b.bits)?)),",
    "occurrences": 1
  },
  {
    "name": "high_rhs_wrong",
    "from": "let high_b = high_limb(in b.as_slice());",
    "to": "let high_b = high_limb(in a.as_slice());",
    "occurrences": 1
  },
  {
    "name": "high_gate_skipped",
    "from": "conjunction(inout g, low, high)\n}",
    "to": "Option::Some(low)\n}",
    "occurrences": 1
  },
  {
    "name": "holds_ignores_defined",
    "from": "both(inout ctx, t.defined, value)\n}",
    "to": "Option::Some(value)\n}",
    "occurrences": 1
  },
  {
    "name": "conjunction_or",
    "from": "match combine(inout g, in xs, in ys, Operator::WordAnd)",
    "to": "match combine(inout g, in xs, in ys, Operator::WordOr)",
    "occurrences": 1
  },
  {
    "name": "literal_eq_wrong",
    "from": "let holds = if less { x < y } else { x == y };",
    "to": "let holds = if less { x < y } else { x != y };",
    "occurrences": 1
  },
  {
    "name": "reflexive_wrong",
    "from": "Option::Some(z) => Option::Some(if less { z } else { c_negate(z) }),",
    "to": "Option::Some(z) => Option::Some(if less { z } else { z }),",
    "occurrences": 1
  },
  {
    "name": "builder_eq_wrong",
    "from": "Option::Some(g_negate(different))\n}",
    "to": "Option::Some(different)\n}",
    "occurrences": 1
  },
  {
    "name": "checker_eq_wrong",
    "from": "different != 0 && c_negate(different) == output",
    "to": "different != 0 && different == output",
    "occurrences": 1
  },
  {
    "name": "checker_eq_bypass",
    "from": "different != 0 && c_negate(different) == output",
    "to": "different != 0",
    "occurrences": 1
  },
  {
    "name": "wrong_xor_operand",
    "from": "let b_only = gate(inout graph, g_negate(a), b);",
    "to": "let b_only = gate(inout graph, a, b);",
    "occurrences": 1
  },
  {
    "name": "wrong_kind_compat",
    "from": "if a.kind != b.kind || a.bits.len() != b.bits.len() || a.bits.is_empty() {",
    "to": "if a.bits.len() != b.bits.len() || a.bits.is_empty() {",
    "occurrences": 1
  },
  {
    "name": "exit_check_uses_current_as_old",
    "from": "in post.pred, current, in entry, start, end)",
    "to": "in post.pred, current, in fr.locals, start, end)",
    "occurrences": 1
  },
  {
    "name": "exit_check_wrong_slot",
    "from": "match fr.locals.try_get(post.slot) {",
    "to": "match fr.locals.try_get(0) {",
    "occurrences": 1
  },
  {
    "name": "exit_check_skips_later_post",
    "from": "for i in 0..p.posts.len() {",
    "to": "for i in 0..1 {",
    "occurrences": 1
  }
]
```
