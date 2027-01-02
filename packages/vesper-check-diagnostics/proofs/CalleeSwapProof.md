# Actual ordinary scalar callee swap correspondence

This item-7 source proof concerns the production source symbolic evaluator
in `source_proof.ves`. It models a unit-return body with an inferred local
binding and two ordinary SET assignments, corresponding to
`let tmp = a; a = b; b = tmp;`. It does not change the compiler or execute
a callee in the caller's modular summary. It gives a separate source-body
correspondence for the actual known body path.

## Source projection

The exact replay in [CalleeSwapReplay.md](CalleeSwapReplay.md) is independent
of other proof modules and includes normally emitted production function
bodies. Use the following source Git blobs.

| Path | Blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-ast/src/lib.ves | b24f4e8beccbee99e3bfaebefe87494698969822 |
| packages/vesper-ast/src/generators.ves | 03f4c107561db525f508dc47fab6816103708c6a |
| packages/vesper-ast/src/lower.ves | d41f387445cfe0008ae185e2c0b9ff1a86d38ce0 |
| packages/vesper-ast/src/refined_values.ves | ad16687ab103ebe14a5b89e7b1f531be7608b549 |
| packages/vesper-check-diagnostics/src/out_dest.ves | 8d3c4b2aa56726fdca551e973acfadc369bac64c |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |
| packages/vesper-sundance/src/word_proof.ves | e9680323a219be36458e138767885a87cd10f6cc |

The exact ordinary body functions `step`, `evaluate`, `assign_value`,
`block_value`, `read_place`, `lookup`, `place_root`, `place_step`,
`project`, `kid_index`, `update`, `disown`, `post_slot`, `spend`,
`supported`, `concrete`, `concrete_at`, `leaf`, `compatible`,
`destination_marker`, `keeps_field_invariant`, `unit`, `literal_value`,
`literal_below`, and `unknown_shape` are retained. Scalar fit/settle,
term, intern and kid reads preserve the production bodies. The replay uses
finite AST and read-only query adapters, a projected Context carrying
falsity, a projected Prover carrying the observed source arenas, real
lexical frame and owned entries, and explicit refusal/counting adapters
for unrelated dispatch paths. It does not assert correspondence for arbitrary
AST query tables, source parsing, real SMT state or unsupported branches.
The accepted ordinary replay requires zero adapter hits.

## Actual source theorem

The proof's `SwapBlockRead` requires actual finite AST and lexical
observations at their true source cutpoints, distinct two parameter names
and one fresh binding name, actual initial two-entry frame, empty source
owned table, actual SET guards, concrete scalar shape and source work.
It does not supply the final frame or a fabricated evaluator response.
The original emitted ordinary block dispatch reads the first statement,
evaluates its name, fits its scalar value, uses the actual absent-predicate
branch, disowns its name and appends the local and ownership row. The
original emitted assignments re-read the current lexical holder after
the RHS, settle the same-shape nonliteral descriptor, update the empty
path, publish the selected holder and set dirty exactly for an owed
postcondition. The two publications are ordered. The block evaluates its
actual unit tail and truncates locals to the saved length.

`actual_scalar_swap_block` and `actual_scalar_swap_body` compose these
actual emitted cutpoints into the complete admitted body evaluation.
The emitted proof fuel offsets account for the actual number of block
transitions: 164 for the body block and 197 for evaluation including
its dispatch, in addition to the supplied residual fuel. Source work
and emitted proof fuel are different. The complete body uses six source
work units. The returned two descriptor values are the original
opposite entry values, with the original names, reach and wire/kid/label
arenas. The ownership row for the temporary reflects the actual source
behavior, not an invented physical ownership graph.

The scalar kernel body theorem is narrower than the independent replay,
which also tests signed widths, shadowing and unrelated preexisting
lexical/owned rows, all eight post masks, short source work and distinct
width and depth refusal. The replay checks partial publication when a
later RHS runs out of work, not a rollback guarantee. It does not assert
a generic body theorem for shadowed frames or all linear modes.

## Term interpretation and conditional summary relation

The actual finite emitted `term_of` loop reads the source arena at its
real descriptor offset plus index. Under its explicit finite interval,
missing wire rows refuse and successful reads yield the actual ordered
array of wire IDs. `actual_unsigned_term_of` composes the unsigned
prefix and loop for any width and sufficient emitted fuel. A supplied
Boolean valuation of wire IDs yields little-endian words; descriptor
indices do not stand for numeric values. The unchanged source wire
arena preserves old term interpretations after descriptor swap.

Production `exit_check` reads each postcondition's current local slot
and passes the ORIGINAL entry array to `check`. The caller
`apply_function` separately uses fresh values and its actual old
arguments in `assume_pred`. Source `env_value` selects a binder
first, then reverse lexical lookup in that old array. The encoder tries
a named constant before a place, so a matching constant must not silently
be treated as an old local. Source Eq selects equal-kind/width terms and
its word comparison; `holds` combines the defined literal and Boolean
bit, and caller assumptions are guarded by reach.

The conditional `EqMeaning` interface in CalleeContractSemantics.lean
does not prove the actual encoder or SAT/AIG semantics. It requires actual
selected operand terms, equality-gate truth for their equal-width bits,
a reached valid interpretation, sound real proof response where used,
and an actual old-entry term relation across callee and caller contexts.
Under these premises, true equality implies equal numeric words, and
the two old-argument postconditions constrain fresh caller words to
the corresponding old opposite values. This is conditional semantic
transport, not a claim that fabricated callbacks or an arbitrary solver
verdict provide these premises. No arbitrary source typing, runtime
memory representation, fresh caller summary/callee equivalence, SMT
soundness, or full Chapter 1 criterion is established.

## Replay

Use the repository's pinned Vesper and Lean 4.37.1. Save the exact fixture
code block as `CalleeFull.ves` (including its final newline), check and
build it, and execute the native artifact. Its expected exit value is 42.
The fixture covers 4,096 ordinary states plus six short-work, one width
and one depth refusal state. The default evaluator may exhaust its fuel
on the full fixture; this proof requires no evaluator or JIT parity claim.

Generate `CalleeFull.lean` from the unmodified normal
`vesper emit CalleeFull.ves --emit lean` output. The pinned replay input
SHA-256 is
`4a7020b97bceee0d38e05b06a491e015e0842314f32f2864cd70887e90d931bf`;
the unmodified emitted source SHA-256 is
`e4fbb6a92eb2f9c3b71f88ddd29114c2adc594c68a68e9f036e185d7488f90ba`.
Compile generated CalleeFull under Lean `--trust=0`, then use the same
local module search path and trust setting to compile these modules
in order:

1. CalleeNames
2. CalleePublish
3. CalleeSettle
4. CalleeSetTail
5. CalleeAssignFull
6. CalleeBlockCuts
7. CalleeLetCuts
8. CalleeEvalDispatch
9. CalleeNameRows
10. CalleeSwapBlock
11. CalleeTermValuation
12. CalleeContractSemantics

Each has `#print axioms` audits. The expected 47 statements depend
only on standard Lean axioms or none. No other generated or pending
proof modules are required.

## Independent source mutation controls

Apply each individual exact one-occurrence replacement to a fresh copy
of the original fixture. Each replacement is test data, not an automation
script. The mutated fixture should still check and build, but its native
ordinary-state checks must refuse with exit 101. These are native
source mutation controls; they are not claimed as kernel mutant proofs.

```json
[
  {
    "name": "lookup_unconditional_last",
    "from": "if l.name == name {\n                return i;",
    "to": "if l.name != name {\n                return i;",
    "occurrences": 1
  },
  {
    "name": "name_inverted_local",
    "from": "Option::Some(l) => l.val,\n            Option::None => absent_value",
    "to": "Option::Some(l) => unknown(),\n            Option::None => absent_value",
    "occurrences": 1
  },
  {
    "name": "assign_wrong_rhs",
    "from": "in entry, e.c, s, depth);",
    "to": "in entry, e.b, s, depth);",
    "occurrences": 1
  },
  {
    "name": "assign_wrong_root",
    "from": "let root = place_root(in a, e.b, inout steps);",
    "to": "let root = place_root(in a, e.c, inout steps);",
    "occurrences": 1
  },
  {
    "name": "assign_invert_set",
    "from": "if named(in a, e.a, in SET) {",
    "to": "if !named(in a, e.a, in SET) {",
    "occurrences": 1
  },
  {
    "name": "assign_skip_store",
    "from": "if !fr.locals.try_set(index, stored) {",
    "to": "if !fr.locals.try_set(index, local) {",
    "occurrences": 1
  },
  {
    "name": "block_wrong_binding",
    "from": "fr.locals.push(Local { name: pat.a, val: value });",
    "to": "fr.locals.push(Local { name: pat.a, val: unknown() });",
    "occurrences": 1
  },
  {
    "name": "disown_wrong_name",
    "from": "if o.name != name {",
    "to": "if o.name == name {",
    "occurrences": 1
  },
  {
    "name": "block_skip_final_truncate",
    "from": "let result = evaluate(in a, inout p, inout fr, in entry, e.b, want, depth);\n    fr.locals.truncate(saved);\n    result",
    "to": "let result = evaluate(in a, inout p, inout fr, in entry, e.b, want, depth);\n    result",
    "occurrences": 1
  },
  {
    "name": "assign_invert_dirty",
    "from": "if post_slot(in p, index) {",
    "to": "if !post_slot(in p, index) {",
    "occurrences": 1
  },
  {
    "name": "spend_no_decrement",
    "from": "p.fuel = p.fuel -% 1;",
    "to": "p.fuel = p.fuel;",
    "occurrences": 1
  },
  {
    "name": "settle_wrong_descriptor",
    "from": "if same_shape(shape_of(fitted), shape_of(model)) {\n            return fitted;",
    "to": "if same_shape(shape_of(fitted), shape_of(model)) {\n            return model;",
    "occurrences": 1
  }
]
```
