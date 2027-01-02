# Selected declaration unit result

The finite declaration replay distinguishes the original parser's selected function's result pointer from its two formal argument type pointers. Each of the four observed source sites has the actual empty tuple result. This replay directly executes the original `unit_type` query on that selected raw pointer. The four audited equations retain raw result IDs 14, 12, 12 and 13, respectively, and the actual TypeNode row, actual empty tuple list and first argument's non-unit classification. They do not classify arbitrary source types, prove solver truth, or identify raw type IDs with a fixture-specific symbolic type-table slot.

## Replay

Reconstruct `Declaration.ves` and `Replay.ves` exactly from [DeclarationFiniteReplay.md](DeclarationFiniteReplay.md), including their final newlines.

Insert this exact production query immediately before the final fixture-only `fn main()->i32{42}` of Declaration.ves and immediately before `fn actual_case_0()->bool` of Replay.ves:

```vesper
fn unit_type(in a: Ast, ty: u32) -> bool {
    let node = type_at(in a, ty);
    node.kind == TYPE_TUPLE && list_len(in a, node.a) == 0
}
```

In Replay.ves, immediately before the final `    true` in each of the four `actual_case_0` through `actual_case_3` functions, insert this exact line:

```vesper
    if !unit_type(in decl.core,selected.site.target.f.result){return false;}
```

The resulting finite source and replay SHA-256 digests are `46e363b968aa3533ce92de0b57639639c8ed850e6ba89e4bba2cea5e3b5c2e2d` and `3e85e5e76ef52280403789ff1d4792d53e245691ac8c1d2f90138dfaa2fb2aed`. The real native observer is unchanged; the unit replay reuses its original observed arrays.

Use the official bootstrap-vesper-4 compiler. `vesper check Replay.ves`, `vesper run Replay.ves`, `vesper jit Replay.ves` and `vesper build Replay.ves -o replay` must accept and return 42. Normal `vesper emit Declaration.ves --emit lean -o Declaration.lean` has SHA-256 `660b4e984f5bda7708582d7fed5a990bc5f3a0d7cefba33ca698a664da151b85`. Insert only the exact typing instance identified by [DeclarationSourceProof.md](DeclarationSourceProof.md) in the same location. With Lean 4.37.1 and scratch-local LEAN_PATH, rerun the complete original declaration proof sequence, followed by `lean --trust=0 -o DeclarationUnit.olean DeclarationUnit.lean`. The adapted generated SHA-256 is `14458b3b81cbb71ad5f8494cc74283cca1f2a7bcb2663891eef6710bf22443db`. Removing that one instance restores the normal emitted file. Audit the new equations under the same standard axioms.

## Mutation controls

Each control is an independent copy of Replay.ves. Replace the exact `node.kind == TYPE_TUPLE && list_len(in a, node.a) == 0` in its unit query with either:

- `node.kind == TYPE_NAMED && list_len(in a, node.a) == 0`
- `node.kind == TYPE_TUPLE && list_len(in a, node.a) != 0`

For the third independent control, replace exactly the four `unit_type(in decl.core,selected.site.target.f.result)` calls with `unit_type(in decl.core,selected.site.pm0.ty)`. Each should still check and compile, but native execution must refuse with exit 100.

The source lock for the actual literal `unit_type` function is the same `source_proof.ves` blob as [DeclarationSourceProof.md](DeclarationSourceProof.md); its other exact source and manifest locks are unchanged.
