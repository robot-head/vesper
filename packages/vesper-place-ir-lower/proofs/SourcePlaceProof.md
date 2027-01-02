# Resolve source places into packed reads and custody

Chapter 1 items 7, 13 and 18, [tracking issue #7802](https://github.com/robot-head/vesper/issues/7802).

## Scope

The full projection runs actual lowerer `set_alias/restore/alias_of/has_alias`, `place_fields/place/place_like`, checked-span lookup by actual `World::expr_type`, tuple-arity and literal tests, actual `push_decimal` and Names interning, and actual `Program::add_path`, `put_read`, `add_place/has_place/same_path`. The fixture explicitly composes an admitted place into the production packed read and actual `instruction_tokens` and single-block `check_and_observe`; it does not execute the general `argument_with` fallback or writeback logic. The observation includes alias storage/undo trail, resolved root and ordered path, packed place match, read words and tags, generated custody operations and actual checker verdict, and (full only) Names text and start offsets. Intern hash-table invariants are not claimed.

The pure projected replay supplies the independently modeled AST-terminal name, path components and place-like shape, then invokes actual alias lookup/trail restoration, path storage/equality, packed read and custody logic. It does not substitute a name-interning oracle for the full projection. The full actual AST/span/decimal/name-resolution tests are separate executable evidence, not part of the pure extracted theorem.

Inputs supply finite acyclic AST parent walks, valid checked span/type records (sorted exact start/end, valid module-base mapping), resolved identities and fixed tuple metadata, finite nonwrapping word arithmetic, valid path IDs and acyclic slot/part forest, and supplied entry/exit obligation sets. Some controls deliberately refuse unknown or mismatched source metadata, and malformed indices never manufacture a source place. The one-block verifier checks the exact read boundary and first fault in these finite cases, not global alias soundness, all projected loan semantics, whole source typing, arbitrary CFG safety or all backend correspondence.

Source locks (Git blob IDs):

- `packages/vesper-place-ir-lower/src/lower.ves`: `35878f23fe501a34040244f3259e71e0b6d445af`
- `packages/vesper-place-ir-lower/src/ast.ves`: `8bb521bbaf2440318e7a616deef7563c80b5ee61`
- `packages/vesper-place-ir/src/lib.ves`: `2dfd7966f04bdb8c96cf72cea35e07a09c0e3814`
- `packages/vesper-place-ir/src/codes.ves`: `03af8da6cb8447d87e71614c7be5ad04132e18d9`
- `packages/vesper-check-data/src/util.ves`: `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`
- `packages/vesper-check-data/src/world.ves`: `f04234f694b98bc8ca1e4c24e9cbbd428d616c42`
- `packages/vesper-check-data/src/types.ves`: `b3222345e83dff5ccdb1f3143fa49781048576cd`
- `packages/vesper-place-ir/src/balance.ves`: `de1157c16faa73ebd772f69c06853c76fcdff1b6`
- `packages/vesper-check-data/src/names.ves`: `8bde4f8a97050bcb9151284790bc189de0183145`

## Replay

Concatenate the Vesper code blocks in `SourcePlaceFullReplayA.md` and `B.md` into `Full.ves`, or the analogous `SourcePlacePureReplayA.md` and `B.md` into `Pure.ves`, preserving exact newlines. Use the official pinned bootstrap compiler (source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`). Both complete fixtures expect check without diagnostics and evaluator/JIT/native status 42. The independent arrays cover the following cases.

The normal pure emitter produces an importable unmodified Lean module `Extract`. Compile with Lean 4.37.1 and verify `SourcePlaceDirectProof.lean` with the module in Lean's search path. The 53 direct observed-state equations use the named finite fuel bound 2,400. Full normal extraction can decline the pure-CFG/tail-return requirement, so the full AST/name resolution statements are native/evaluator/JIT only.

- 0. direct name alias borrow preserves custody
- 1. direct sink consumes source binds destination
- 2. borrow of dead resource rejected
- 3. sink into live destination rejected
- 4. missing alias refuses path
- 5. root alias shadows then restores original
- 6. shadowed alias resolves new root
- 7. restore multiple names across mark
- 8. restore to empty retains zero alias slots
- 9. restore out of range mark is no-op
- 10. single field path on unsplit owner borrow
- 11. nested fields reverse to root-to-leaf order
- 12. linear split sibling exact borrow
- 13. sink split field retires only selected sibling
- 14. copy field of split root creates no linear access
- 15. unrecognized field sink remains conservative borrow
- 16. whole split resource consumes all leaves
- 17. prefix retained on successful path
- 18. partial failed field traversal preserves caller prefix
- 19. literal is place-like but not resolvable
- 20. index disallowed even with checked tuple literal
- 21. tuple first index resolves interned zero field
- 22. tuple last index resolves existing decimal symbol
- 23. tuple interior index interns canonical new decimal
- 24. tuple double-digit existing decimal reused
- 25. tuple double-digit new decimal canonical
- 26. tuple arity upper bound refuses exact endpoint
- 27. tuple zero arity refuses any index
- 28. named type with arity is not tuple
- 29. function arity is not tuple
- 30. missing span resolves Infer and refuses
- 31. noninteger literal refuses
- 32. wide high word refuses integer literal
- 33. dynamic name index refuses
- 34. nested fixed indices intern new labels in leaf-first order
- 35. mixed field and index path preserves order
- 36. new numeral survives later invalid base root
- 37. source-base normalized span tuple lookup
- 38. encoded span bypasses assembly offset normalization
- 39. largest admitted u32 ordinal generates decimal spelling
- 40. max u32 ordinal fails upper bound
- 41. exact combined projected path matches packed place
- 42. combined projected path rejects base prefix probe
- 43. same path by contents even distinct interning IDs
- 44. different root refuses even identical path
- 45. same length unequal suffix refuses place
- 46. out-of-range AST node safely refuses
- 47. multiple equal span starts use exact end
- 48. inout copy field nested split remains custody independent
- 49. untracked root emits read but no custody tokens
- 50. sink destination absent retires source only
- 51. empty projected path still distinct projection tag
- 52. second source module base match chooses latest

## Public source-to-Place-IR controls

These directly check actual compiler operations on source text, separately from the projected tables. The four positive files expect check without diagnostics, evaluator/JIT/native return 42 and actual `emit --emit ir` read/call place fields as indicated. Source spelling of a fixed index is the canonical decimal path name; two distinct literals in one array resolve to the same root with distinct paths. Inner and outer lexical locals resolve to distinct internal root symbols. The identical-index negative file is a refusal-path probe; a typed E0301 diagnostic is desirable but a pinned compiler can decline generically, which is not evidence of a specific diagnostic or arbitrary overlapping-place rejection.

### fixed_single

```vesper
fn bump(inout x:u64) {x=x+%1;}
fn main()->u64 {let mut xs:[u64;3]=[41,5,7];bump(inout xs[0]);if xs[1]==5 && xs[2]==7 {xs[0]} else {0}}
```

### fixed_nested

```vesper
copy struct Leaf {cells:[u64;3], guard_word:u64}
fn bump(inout x:u64) {x=x+%1;}
fn main()->u64 {let mut o=Leaf{cells:[41,5,7],guard_word:19};bump(inout o.cells[0]);if o.cells[1]==5 && o.cells[2]==7 && o.guard_word==19 {o.cells[0]} else {0}}
```

### fixed_pair

```vesper
fn swap2(inout x:u64,inout y:u64){let t=x;x=y;y=t;}
fn main()->u64 {let mut xs:[u64;3]=[5,42,7];swap2(inout xs[0],inout xs[1]);if xs[1]==5 && xs[2]==7 {xs[0]}else{0}}
```

### fixed_same

```vesper
fn swap2(inout x:u64,inout y:u64){let t=x;x=y;y=t;}
fn main()->u64 {let mut xs:[u64;3]=[5,42,7];swap2(inout xs[0],inout xs[0]);xs[0]}
```

### lexical_shadow

```vesper
fn bump(inout x:u64){x=x+%1;}
fn main()->u64 {let mut x:u64=41;{let mut x:u64=7;bump(inout x);if x!=8{return 0;}};bump(inout x);x}
```


The expected positive main-function read/call place pairs are:

- `fixed_single`: one Inout argument rooted at the array binding, path `["0"]`.
- `fixed_nested`: one Inout argument rooted at the record binding, path `["cells", "0"]`.
- `fixed_pair`: two Inout arguments to one array binding, paths `["0"]` and `["1"]`, in argument order.
- `lexical_shadow`: first call uses the inner local binding and second the distinct outer binding; both have empty paths.

## Genuine production mutation controls

In each control replace the exact occurrence in that production helper only. The original full fixture expects 42 and the mutant should fail an independent state comparison. The 26 shared mutations also apply to the pure replay, while the remaining 17 exercise the actual full AST/span/place-resolution chain.

### Mutation 0: `alias_of` (both)

Original:

```vesper
entry -% 1
```

Changed:

```vesper
entry
```

### Mutation 1: `alias_of` (both)

Original:

```vesper
if entry == 0 { NONE32 }
```

Changed:

```vesper
if entry == 0 { 0 }
```

### Mutation 2: `has_alias` (both)

Original:

```vesper
!= 0
```

Changed:

```vesper
== 0
```

### Mutation 3: `set_alias` (both)

Original:

```vesper
let old = u32_at(in l.aliases, w(sym));
```

Changed:

```vesper
let old: u32 = 0;
```

### Mutation 4: `set_alias` (both)

Original:

```vesper
slot +% 1
```

Changed:

```vesper
slot
```

### Mutation 5: `restore` (both)

Original:

```vesper
if n <= mark {
```

Changed:

```vesper
if n <= mark +% 1 {
```

### Mutation 6: `restore` (both)

Original:

```vesper
n32(entry & LOW32),
```

Changed:

```vesper
0,
```

### Mutation 7: `restore` (both)

Original:

```vesper
n32(wrapping_shr_u64(entry, ALIAS_SYMBOL_SHIFT)),
```

Changed:

```vesper
0,
```

### Mutation 8: `put_read` (both)

Original:

```vesper
put(inout l, w(root), Tag::Name);
```

Changed:

```vesper
put(inout l, w(root), Tag::Raw);
```

### Mutation 9: `put_read` (both)

Original:

```vesper
put(inout l, path, Tag::Path);
```

Changed:

```vesper
put(inout l, path, Tag::Raw);
```

### Mutation 10: `put_read` (both)

Original:

```vesper
put(inout l, widen_u64(pass), Tag::Raw);
```

Changed:

```vesper
put(inout l, widen_u64(TyPass::Sink), Tag::Raw);
```

### Mutation 11: `put_read` (both)

Original:

```vesper
put(inout l, proj_count, Tag::Raw);
```

Changed:

```vesper
put(inout l, 0, Tag::Raw);
```

### Mutation 12: `put_read` (both)

Original:

```vesper
put(inout l, u64_at(in proj_paths, i), Tag::Path);
```

Changed:

```vesper
put(inout l, 0, Tag::Path);
```

### Mutation 13: `add_place` (both)

Original:

```vesper
if proj != NONE64 {
        n = add(n, l.program.path(proj).n);
```

Changed:

```vesper
if proj == NONE64 {
        n = add(n, l.program.path(proj).n);
```

### Mutation 14: `add_place` (both)

Original:

```vesper
r#out.push(root);
```

Changed:

```vesper
r#out.push(0);
```

### Mutation 15: `add_place` (both)

Original:

```vesper
r#out.push(l.program.path_name(proj, k));
```

Changed:

```vesper
r#out.push(l.program.path_name(path, k));
```

### Mutation 16: `has_place` (both)

Original:

```vesper
u32_at(in places, i) == root && n == path_row.n
```

Changed:

```vesper
u32_at(in places, i) == root || n == path_row.n
```

### Mutation 17: `has_place` (both)

Original:

```vesper
u32_at(in places, add(add(i, 2), k)) != l.program.path_name(path, k)
```

Changed:

```vesper
u32_at(in places, add(add(i, 2), k)) == l.program.path_name(path, k)
```

### Mutation 18: `same_path` (both)

Original:

```vesper
if left.n != right.n
```

Changed:

```vesper
if left.n == right.n
```

### Mutation 19: `same_path` (both)

Original:

```vesper
l.program.path_name(a, k) != l.program.path_name(b, k)
```

Changed:

```vesper
l.program.path_name(a, k) == l.program.path_name(b, k)
```

### Mutation 20: `instruction_tokens` (both)

Original:

```vesper
if slot != NONE && p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::Sink)
```

Changed:

```vesper
if slot != NONE && p.op(add(a, READ_PASS_AT)) != widen_u64(TyPass::Sink)
```

### Mutation 21: `instruction_tokens` (both)

Original:

```vesper
consume(inout b, slot);
            bind(inout b, dest);
```

Changed:

```vesper
consume(inout b, slot);
```

### Mutation 22: `instruction_tokens` (both)

Original:

```vesper
access(inout b.ops, in b.parts.as_slice(), place, Access::Borrow);
```

Changed:

```vesper
access(inout b.ops, in b.parts.as_slice(), place, Access::Consume);
```

### Mutation 23: `projected_slot` (both)

Original:

```vesper
if !borrow {
```

Changed:

```vesper
if borrow {
```

### Mutation 24: `projected_slot` (both)

Original:

```vesper
if part.parent == slot {
                    return NONE;
```

Changed:

```vesper
if part.parent != slot {
                    return NONE;
```

### Mutation 25: `part_slot` (both)

Original:

```vesper
part.parent == parent && part.name == name
```

Changed:

```vesper
part.parent == parent || part.name == name
```

### Mutation 26: `place_fields` (full)

Original:

```vesper
if ex.kind == X_FIELD {
```

Changed:

```vesper
if ex.kind == X_LITERAL {
```

### Mutation 27: `place_fields` (full)

Original:

```vesper
fields.push(n32(ex.b));
```

Changed:

```vesper
fields.push(n32(ex.a));
```

### Mutation 28: `place_fields` (full)

Original:

```vesper
} else if allow_index && ex.kind == X_INDEX {
```

Changed:

```vesper
} else if ex.kind == X_INDEX {
```

### Mutation 29: `place_fields` (full)

Original:

```vesper
l.ctx.types.kind(ty) != TyKind::Tuple
```

Changed:

```vesper
l.ctx.types.kind(ty) == TyKind::Tuple
```

### Mutation 30: `place_fields` (full)

Original:

```vesper
|| index.kind != X_LITERAL
```

Changed:

```vesper
|| index.kind == X_LITERAL
```

### Mutation 31: `place_fields` (full)

Original:

```vesper
|| index.a != Lit::Int
```

Changed:

```vesper
|| index.a == Lit::Int
```

### Mutation 32: `place_fields` (full)

Original:

```vesper
|| index.c != 0
```

Changed:

```vesper
|| index.c == 0
```

### Mutation 33: `place_fields` (full)

Original:

```vesper
|| index.b >= l.ctx.types.arity(ty)
```

Changed:

```vesper
|| index.b > l.ctx.types.arity(ty)
```

### Mutation 34: `place_fields` (full)

Original:

```vesper
push_decimal(inout digits, index.b);
```

Changed:

```vesper
push_decimal(inout digits, index.a);
```

### Mutation 35: `place_fields` (full)

Original:

```vesper
return alias_of(in l, n32(ex.a));
```

Changed:

```vesper
return n32(ex.a);
```

### Mutation 36: `place` (full)

Original:

```vesper
if root != NONE32 {
```

Changed:

```vesper
if root == NONE32 {
```

### Mutation 37: `place` (full)

Original:

```vesper
u32_at(in fields, (n -% 1) -% i)
```

Changed:

```vesper
u32_at(in fields, i)
```

### Mutation 38: `place_like` (full)

Original:

```vesper
e.kind == X_NAME || e.kind == X_LITERAL
```

Changed:

```vesper
e.kind == X_NAME
```

### Mutation 39: `place_like` (full)

Original:

```vesper
if e.kind == X_FIELD {
```

Changed:

```vesper
if e.kind == X_INDEX {
```

### Mutation 40: `span_type` (full)

Original:

```vesper
if ty == NONE32 { l.ctx.types.infer } else { ty }
```

Changed:

```vesper
if ty != NONE32 { l.ctx.types.infer } else { ty }
```

### Mutation 41: `push_decimal` (full)

Original:

```vesper
if value >= DECIMAL_RADIX
```

Changed:

```vesper
if value > DECIMAL_RADIX
```

### Mutation 42: `push_decimal` (full)

Original:

```vesper
ASCII_ZERO +% wrapping_u8(value % DECIMAL_RADIX)
```

Changed:

```vesper
ASCII_ZERO +% wrapping_u8(value / DECIMAL_RADIX)
```


For selected kernel mutation controls retain the complete pure fixture prefix before `// case 0:`, the corresponding unchanged `case_N` function and a `main` returning 42 if that case passes and 100 otherwise. Apply the listed actual production mutation and emit normally. Compile resulting module as `M<i>` using Lean 4.37.1 (where `i` is the mutation index) and check `SourcePlaceMutant<i>Proof.lean`. The theorem pair expects the actual emitted fuel observation to return a value distinct from the independently modeled original array.

Selected kernel mutation/case pairs: (0,0), (5,5), (10,0), (16,44), (21,1), (24,14). Other controls are native-only.
