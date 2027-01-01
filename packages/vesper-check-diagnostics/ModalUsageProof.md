# Modal custody and branch joins

This proof relates the actual modal checker's usage-table operations in
`src/modal_usage.ves`, the binding and diagnostic functions in
`src/modal_state.ves`, and local registration and truncation in
`src/modal_rows.ves` to finite lexical obligation rows.
It complements [ModalAccess](ModalAccess.lean), whose read correspondence
takes a consumption operation as an input.

## Premises and claims

The extracted module retains the seven fields of `Flow` read or written
by these functions, with the actual `Value`, `Local`, `Obligation`,
`ExprNode`, diagnostic types, mode masks, pass codes and missing symbol.
All selected function bodies are unchanged. Unused ambient checker
fields are outside the projection. Sequence contents are Lean arrays;
the proofs use the emitter's explicit Option fuel semantics for loops.
The named fuel constants count emitted blocks, not source runtime
instruction costs. Sizes and scanned offsets fit in 64-bit words.

`bind_exact` installs a local at the next index, with a fresh lexical
identity for any owned limited-mode obligation and a stack entry for an
owned LIFO value. A borrowed binding registers the local but neither
acquires debt nor pushes a stack entry. Shadowed spellings do not
identify obligations; uniqueness of recorded lexical slot IDs and
derivation of the ID from actual source traversal are external premises.
`consume_first` proves the actual arbitrary finite scan selects the
first matching ID, leaving missing IDs unchanged by `consume_missing`.
A previously moved obligation is refused. A live obligation may be
read without changing moved status. A sink below either capture or
iteration floor is refused; a permitted sink sets its moved flag.
Diagnostic reporting keeps any earlier error and its original span.

`exhaust_first` and `exhaust_none` characterize the scan for unmoved
linear rows at or beyond the scope mark. The separate leave scan truncates
at the first row at or beyond the mark and otherwise retains the table;
interpreting this prefix as all and only enclosing obligations assumes
ordered lexical IDs. `leave_discharged` and `leave_undischarged` compose
the continuing exit's discharge result with exact prefix truncation.
A returning state bypasses the local exhaustion call; its discharge
obligation belongs to the caller. `end_locals_exact` separately
characterizes local-table truncation.

The first join copies an empty accumulated table from the current
usage table. For a nonempty accumulated table, `aligned_join` covers
every finite pair of same-length tables whose corresponding IDs and
linear flags agree. It derives the actual emitted join's completion
with a finite block budget, preserves the current usage table and
accumulator length, and gives each output row's same ID/mode and
Boolean union of moved bits. A linear moved discrepancy causes an
Unconsumed error unless an earlier error is present; an affine
discrepancy accumulates a move without reporting an error.
The code compares rows by position and does not check alignment itself.

These are checker-state transfer and finite scan results, not proof
that the full source checker supplies correct IDs, masks, floors,
scope marks or path/branch alignment, nor proof of actual run-time
ownership, all control flows or general modal soundness.

## Replay

Use native Aspect's `manuscript modal-usage-replay` task with pinned
Lean and Vesper executables as trailing arguments. It constructs the
source projection, checks it, emits and kernel-checks Lean, audits
all named theorems against the standard axioms, and exercises
the actual source projection on evaluator, JIT and Linux x86-64
native execution. The fixture returns 42 with correct custody,
first-error spans, scope exit and branch merge state.

The separate source-language controls test accepted two-branch
consumption, shadowed names and borrow-then-sink (all return 42),
and the ordinary checker's E0309 one-branch, E0303 reuse, E0302
undischarged scope, and E0312/E0302 loop-move diagnostics. These controls
observe the combined checker; they do not isolate the modal pass.

Each exact source substitution must change the kernel observation,
prove that the original value is absent, and reject the native
fixture with its first affected case:

| Substitution | Native exit |
|---|---:|
| Borrowed binding acquires debt | 1 |
| Sink leaves moved bit unset | 6 |
| Capture floor omitted | 10 |
| Loop floor omitted | 11 |
| Earlier diagnostic overwritten | 8 |
| Exhaust checks moved rather than live rows | 12 |
| Scope truncation retains one extra row | 13 |
| Linear mismatch is not diagnosed | 16 |
| Join selects the wrong moved direction | 17 |
