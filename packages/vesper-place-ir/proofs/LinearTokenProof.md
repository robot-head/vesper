# Lowered linear ownership token correspondence

Chapter 1 (#7802). This exact-source finite replay connects the actual Place IR instruction semantic-token derivation to the actual semantic CFG balance verifier. It complements the separate linear CFG consumer proof. This is not a proof of the source typechecker, all ownership metadata derivation, `block_tokens`, optimizer preservation or full ownership safety.

## Exact production closure

- `packages/vesper-place-ir/src/balance.ves` (`de1157c16faa73ebd772f69c06853c76fcdff1b6`)
- `packages/vesper-place-ir/src/lib.ves` (`2dfd7966f04bdb8c96cf72cea35e07a09c0e3814`)
- `packages/vesper-place-ir/src/codes.ves` (`03af8da6cb8447d87e71614c7be5ad04132e18d9`)
- `packages/vesper-check-data/src/types.ves` (`b3222345e83dff5ccdb1f3143fa49781048576cd`)
- `packages/vesper-check-data/src/util.ves` (`f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`)

The source fixture copies the production `Tracker`, `Body`, `Part`, `Program` record and path/tag/operand readers, exact `part_slot/projected_slot/access`, bind/consume, recursive pattern walk, `read_slot/moves/drop_borrows` fixed-point pass, argument/alias/moved/operand and `instruction_tokens` bodies, and the actual `check_and_observe` verifier. No assumed name/type classification oracle replaces a production body. Fixture constructors supply already-resolved named/valued slot tables and finite acyclic split-part forest, actual packed instruction/path/tag operands and supplied graph block partition/successor/return rows. The fixture groups the actual emitted instruction tokens by the supplied block partition; it does not execute the production `block_tokens` header/terminator/never-type logic or `number`, `split_places` derivation, or whole function balance.

The valid compiler interpretation assumes correct resolved slot membership/type decisions, complete and nonwrapping record and pattern layouts, valid word/index/slot widths, an acyclic finite split hierarchy with intended leaf identity and supplied graph projection. The actual source recursively expands a split parent in stored child-row order; borrowed copy-field projection on a split root is independent, but an unsplit resource stays borrowed. The fixed-point pass retires the slots of nonmoving reads, shared sequence results, closures/nullary constructors, and names bound from borrowed values. Calls consume sink values before suspension observation; whole-place `out` bindings and result obligations are published after. Aliases resolve a directly named root first, then the first resolvable pair. The producer fixtures preserve every token in actual order, and feed those tokens to the same actual balance checker, with exact resulting diagnostic and observed live words.

The independent model computes full named/valued post-state, token sequence, semantic block spans, and first graph diagnostic/last observed packed state. The 61 finite equations compare these complete observations to the actual emitted source. Covers nested projected/sibling moves, copy and borrow distinctions, pattern bindings, closure/handler aliases, out and park boundaries, retirement fixed point, and matching/mismatched graph joins. The separate seven symbolic equations prove actual name/value table default, first matching parent/name part scan by finite certificate, successful projected step, path exhaustion and missing move refusal, under supplied finite scan results/fuel. No general source-to-token induction, complete borrowed-projection scan theorem or broad linearity theorem is asserted.

## Replay

Use official bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Concatenate the exact Vesper code blocks from [LinearTokenReplayA.md](LinearTokenReplayA.md) and [LinearTokenReplayB.md](LinearTokenReplayB.md) in that order as a single scratch `Main.ves`. Expected check JSON no diagnostics, evaluator/JIT/native entry 42. A failing observation returns its case index plus 100.

For compact kernel replay retain all definitions before the first `// case 0:`, the complete case_59 and case_60 functions, and `fn main()->u64 {if !case_59(){return 159;} if !case_60(){return 160;} 42}` as scratch `Compact.ves`. The full and compact normal emitted noncase/nonentry definitions must agree. With scratch on the Lean module search path:

```
vesper emit Compact.ves --emit lean -o Extract.lean
lean -o Extract.olean Extract.lean
lean LinearTokenDirectProof.lean
lean LinearTokenProjectionProof.lean
```

Every direct equation must kernel-check. The named fuel is a finite replay allowance; only standard logical axioms may occur, not `sorryAx`.

## Source mutation controls

Apply a single source substitution in the named production function; keep independent expected outputs unchanged. Each distinguished case rejects the altered native source and admits compact normal Lean emission. The inverted parent predicate inside projected_slot is distinguished by cases 59 and 60: a split root with only its matching child rows must not borrow a copy field, while an unsplit root with unrelated split rows must retain its borrow. Both complete token arrays differ on the altered source. Case 59 rejects at 159; the isolated case_60 entry rejects at 160. For this single mutation, emit its compact source as `MutantExtract.lean`, compile the module and run `LinearTokenParentMutantProof.lean` to check both changed arrays and the corresponding original-array negations. Other mutated source modules are native/normal-emission controls rather than kernel proof claims.

| Production function | Original | Substitute | Rejecting case |
| --- | --- | --- | --- |
| `part_slot` | `part.parent == parent && part.name == name` | `part.parent == parent \|\| part.name == name` | 6 |
| `projected_slot` | `if !borrow` | `if borrow` | 10 |
| `projected_slot` | `if part.parent == slot {                     return NONE;` | `if part.parent != slot {                     return NONE;` | 59 (also 60 isolated) |
| `projected_slot` | `slot = next;` | `slot = root;` | 6 |
| `access` | `if !split` | `if true` | 7 |
| `access` | `ops.push(SemLinearOp::SemBindLinear(slot));` | `ops.push(SemLinearOp::SemBorrowLinear(slot));` | 1 |
| `access` | `ops.push(SemLinearOp::SemBorrowLinear(slot));` | `ops.push(SemLinearOp::SemBindLinear(slot));` | 2 |
| `access` | `ops.push(SemLinearOp::SemKillLinear(slot));` | `ops.push(SemLinearOp::SemUseLinear(slot));` | 1 |
| `walk_pattern` | `if use_ == PatternUse::Bind` | `if use_ == PatternUse::Ignore` | 14 |
| `walk_pattern` | `use_ == PatternUse::Borrow && slot != NONE` | `use_ == PatternUse::Ignore && slot != NONE` | 45 |
| `walk_pattern` | `at = walk_pattern(inout named, inout b, in p, inc(at), use_, inout changed);` | `at = walk_pattern(inout named, inout b, in p, inc(at), PatternUse::Ignore, inout changed);` | 16 |
| `read_slot` | `p.op(add(a, READ_PATH_AT)), false` | `p.op(add(a, READ_PATH_AT)), true` | 12 |
| `moves` | `p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::Sink)` | `p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::In)` | 45 |
| `drop_borrows` | `i.op == Op::Closure \|\| (i.op == Op::Data && p.op(add(i.a, DATA_COUNT_AT)) == 0)` | `i.op == Op::Closure && (i.op == Op::Data && p.op(add(i.a, DATA_COUNT_AT)) == 0)` | 48 |
| `drop_borrows` | `&& !moves(in named, in b, in p, i.a)` | `&& moves(in named, in b, in p, i.a)` | 45 |
| `drop_borrows` | `p.op(inc(args)) == widen_u64(TyPass::In)` | `p.op(inc(args)) == widen_u64(TyPass::Inout)` | 51 |
| `drop_borrows` | `if !changed {             break;` | `if true {             break;` | 46 |
| `argument_tokens` | `if pass == widen_u64(TyPass::Sink)` | `if pass == widen_u64(TyPass::In)` | 22 |
| `argument_tokens` | `if observe {` | `if !observe {` | 22 |
| `argument_tokens` | `root != 0` | `root == 0` | 22 |
| `argument_tokens` | `p.path(p.op(add(at, ARG_PATH_AT))).n == 0` | `p.path(p.op(add(at, ARG_PATH_AT))).n != 0` | 22 |
| `argument_tokens` | `root -% 1` | `root` | 22 |
| `moved_slot` | `if slot != NONE {             break;` | `if slot == NONE {             break;` | 33 |
| `moved_slot` | `slot = name_slot(in t.named.as_slice(), p.op(first));` | `slot = NONE;` | 34 |
| `moved_tokens` | `let root = moved_slot(in t, in p, pos, p.op(place));` | `let root = name_slot(in t.named.as_slice(), p.op(place));` | 33 |
| `operand_tokens` | `p.tag(x) == Tag::Value` | `p.tag(x) == Tag::Raw` | 1 |
| `instruction_tokens` | `if slot != NONE && p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::Sink)` | `if slot != NONE && p.op(add(a, READ_PASS_AT)) == widen_u64(TyPass::In)` | 1 |
| `instruction_tokens` | `if n32(p.op(add(a, WRITE_OP_AT))) == t.assign` | `if n32(p.op(add(a, WRITE_OP_AT))) != t.assign` | 19 |
| `instruction_tokens` | `} else if op == Op::Indirect {         consume(inout b, value_slot(in b, p.op(a)));` | `} else if op == Op::Indirect {         let _ = a;` | 31 |
| `instruction_tokens` | `if p.op(a) != 0 {             consume(inout b, value_slot(in b, p.op(add(a, HANDLE_VALUE_AT))));` | `if p.op(a) == 0 {             consume(inout b, value_slot(in b, p.op(add(a, HANDLE_VALUE_AT))));` | 39 |
| `instruction_tokens` | `if observe {             b.ops.push(SemLinearOp::SemObserveLinear);` | `if !observe {             b.ops.push(SemLinearOp::SemObserveLinear);` | 39 |

Whitespace is folded in the mutation table for readability; select the exact named production statement.
