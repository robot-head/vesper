# Lower working CFG to packed Place IR

Chapter 1 items 7 and 18, [tracking issue #7802](https://github.com/robot-head/vesper/issues/7802).

## Scope and premises

The production lowerer constructs working blocks and instructions in source traversal order, not necessarily block order. Its `flush` serializes a function into `Program`, including stable block-local instruction order, action/read token input/output chains, incoming predecessor/token pairs, parameter values, operand tags, absolute spans/offsets, path interning and handler restore remapping. The full fixture uses actual `new_block`, `set_param`, `set_term`, `jump`, `branch`, `put_read`, `push_inst`, `state_action`, `header`, `flush`, and the actual downstream `function_balance` for the nine balance-enabled inputs. The pure fixture supplies the independently classified action flags, then uses the actual producer helpers and unchanged header/flush functions. Lexical sorting is performed by the production `cmp_names` and `sort_by_name`, using actual Names bytes, not an ordering oracle. The fixtures project only the fields of the lowerer, AST and checker context reachable by these helpers; the pure fixture also projects Types down to its actual work-vector field.

Resolved function metadata, names, types, value/parameter identities, sequential scratch operands, valid in-range block IDs, terminator targets and path IDs, finite tables and nonwrapping offsets are explicit premises. The prefix row is an existing synthetic fixture prefix for checking absolute offset preservation. The serialized opcode cases test packed construction, not the typing or execution of every supplied opcode operand. The nine balance-enabled cases feed actual finite place/token tables to the real checker, including accepted sink/read/jump/branch and rejected unconsumed/unfilled states. Their source expression derivation and type inference are not proved. This is neither a full source-to-native correctness theorem nor an arbitrary graph or optimizer invariant.

Source locks, Git blob IDs:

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

Concatenate the Vesper code blocks in `LowerFlushFullReplayA.md` through `C.md` into `Full.ves` or the blocks in `LowerFlushPureReplayA.md` and `B.md` into `Pure.ves`. Preserve their exact newlines. Use the official pinned bootstrap CLI (source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`). Both standalone fixtures expect check without diagnostic and evaluator, JIT, native status 42. Each raw input has independently modeled expected arrays: packed ops/tags, complete function/block/instruction rows, path rows and symbols, path-map slots, handler restores, and (full balance-enabled cases only) actual optional owner count. The full fixture expects six accepted and three refused balance decisions.

Normal pure emission into `Extract.lean` is importable without changing generated definitions. Compile it using Lean 4.37.1 as module `Extract`, then check `LowerFlushDirectProof.lean` with that module in the Lean search path. The 35 complete-state equations use a named fuel of 10,000, sufficient for the fixed Names initialization and finite state construction. They use actual emitted `observe$fuel`, not the ordinary partial definitions. The full closure can decline normal extraction due to pure-CFG/tail-return restrictions; the full classification and downstream checker evidence is native, evaluator and JIT only.

## Complete-state cases

- 0. empty return block and empty function header
- 1. scalar read and constant threaded independently
- 2. sink parameter read and return reaches actual balanced verdict
- 3. unconsumed sink rejected by actual verifier
- 4. borrowed linear parameter not consumed
- 5. return sink through jump block parameter
- 6. branch both consume same sink and return
- 7. branch one path leaves sink debt
- 8. out parameter unfilled return fault
- 9. absolute nonzero program offsets and return
- 10. stable interleaved instruction ordering across three blocks
- 11. branch duplicate target creates two source token pairs
- 12. diamond join predecessor order despite instruction insertion order
- 13. self back edge preserves action token
- 14. back edge to earlier block and no-op middle block
- 15. unreachable block has no successors
- 16. match term with repeated and distinct block tags
- 17. no-value and value jump count distinct
- 18. parameter paths intern in requested order and reuse cached path
- 19. non-row bounds lexical spelling sort and repeated last entry
- 20. local lexical spelling sort with replacement and prefix names
- 21. capture ordering remains supplied not sorted
- 22. typed value holes omit NONE32 rows
- 23. action read pure action tokens thread correctly
- 24. binary divide remainder shifts action, add pure
- 25. unary black box and fallible vs ordinary unary
- 26. fallible otherwise pure binary/constant records action and flag
- 27. all action opcode classifications and non-action projection
- 28. handle restore table remaps final matching entry only
- 29. handle restore remaps to absolute later reordered operand
- 30. read projection operands use precise name path raw tags
- 31. empty read projections and repeated paths remain distinct
- 32. empty CFG still serializes full header and trailer
- 33. mixed prefix multiple metadata arrays, fanout and empty block
- 34. untouched block retains default unreachable terminator

## Genuine production mutation controls

Replace one exact occurrence within the specified production function. The original full fixture expects 42; the changed source should fail the corresponding independent state control. The first 38 are shared by the pure fixture; six classification/instruction-construction mutations are full-only. In particular, the altered term-count subtraction can produce a native slice bounds fault instead of returning a state. No compiler behavior is changed by these proof fixtures.

### Mutation 0: `new_block` (both)

Original:
```vesper
term: Term::Unreachable
```

Changed:
```vesper
term: Term::Return
```

### Mutation 1: `set_param` (both)

Original:
```vesper
row.param = value;
```

Changed:
```vesper
row.param = NONE32;
```

### Mutation 2: `set_term` (both)

Original:
```vesper
row.term_count = l.operands.len() -% ops_start;
```

Changed:
```vesper
row.term_count = l.operands.len();
```

### Mutation 3: `jump` (both)

Original:
```vesper
put(inout l, to, Tag::Block);
```

Changed:
```vesper
put(inout l, to, Tag::Raw);
```

### Mutation 4: `jump` (both)

Original:
```vesper
if arg == NONE32
```

Changed:
```vesper
if arg != NONE32
```

### Mutation 5: `branch` (both)

Original:
```vesper
put(inout l, then_block, Tag::Block);
```

Changed:
```vesper
put(inout l, then_block, Tag::Raw);
```

### Mutation 6: `branch` (both)

Original:
```vesper
put(inout l, else_block, Tag::Block);
```

Changed:
```vesper
put(inout l, then_block, Tag::Block);
```

### Mutation 7: `put_read` (both)

Original:
```vesper
put(inout l, w(root), Tag::Name);
```

Changed:
```vesper
put(inout l, w(root), Tag::Value);
```

### Mutation 8: `put_read` (both)

Original:
```vesper
put(inout l, path, Tag::Path);
```

Changed:
```vesper
put(inout l, path, Tag::Raw);
```

### Mutation 9: `put_read` (both)

Original:
```vesper
put(inout l, proj_count, Tag::Raw);
```

Changed:
```vesper
put(inout l, 0, Tag::Raw);
```

### Mutation 10: `ppath` (both)

Original:
```vesper
return entry -% 1;
```

Changed:
```vesper
return entry;
```

### Mutation 11: `ppath` (both)

Original:
```vesper
l.ast.psym(add(path_row.a, k))
```

Changed:
```vesper
l.ast.psym(k)
```

### Mutation 12: `cmp_names` (both)

Original:
```vesper
if len_a < len_b {
        0
```

Changed:
```vesper
if len_a < len_b {
        2
```

### Mutation 13: `sort_by_name` (both)

Original:
```vesper
cmp_names(in names, sym_a, sym_b) != 2
```

Changed:
```vesper
cmp_names(in names, sym_a, sym_b) == 2
```

### Mutation 14: `header` (both)

Original:
```vesper
put_p(inout l, param.proj_count, Tag::Raw);
```

Changed:
```vesper
put_p(inout l, 0, Tag::Raw);
```

### Mutation 15: `header` (both)

Original:
```vesper
if !generic.is_row {
```

Changed:
```vesper
if generic.is_row {
```

### Mutation 16: `header` (both)

Original:
```vesper
if is_last {
```

Changed:
```vesper
if !is_last {
```

### Mutation 17: `header` (both)

Original:
```vesper
if ty != NONE32 {
```

Changed:
```vesper
if ty == NONE32 {
```

### Mutation 18: `header` (both)

Original:
```vesper
put_p(inout l, w(local_of(in l, sym)), Tag::Type);
```

Changed:
```vesper
put_p(inout l, w(sym), Tag::Type);
```

### Mutation 19: `set_local` (both)

Original:
```vesper
if u32_at(in l.local_ty, w(sym)) == 0
```

Changed:
```vesper
if u32_at(in l.local_ty, w(sym)) != 0
```

### Mutation 20: `flush` (both)

Original:
```vesper
let slot = inst.block +% 1;
```

Changed:
```vesper
let slot = inst.block;
```

### Mutation 21: `flush` (both)

Original:
```vesper
let _ = block_fill.try_set(block_id, slot +% 1);
```

Changed:
```vesper
let _ = block_fill.try_set(block_id, slot);
```

### Mutation 22: `flush` (both)

Original:
```vesper
let mut next_token = block_count;
```

Changed:
```vesper
let mut next_token = 0;
```

### Mutation 23: `flush` (both)

Original:
```vesper
let has_token = inst.action || inst.read;
```

Changed:
```vesper
let has_token = inst.action;
```

### Mutation 24: `flush` (both)

Original:
```vesper
if inst.action {
```

Changed:
```vesper
if has_token {
```

### Mutation 25: `flush` (both)

Original:
```vesper
let tin = if has_token { token } else { 0 };
```

Changed:
```vesper
let tin = if has_token { 0 } else { token };
```

### Mutation 26: `flush` (both)

Original:
```vesper
tout: if has_token { token } else { 0 },
```

Changed:
```vesper
tout: if has_token { tin } else { 0 },
```

### Mutation 27: `flush` (both)

Original:
```vesper
fallible: if inst.fallible { 1 } else { 0 },
```

Changed:
```vesper
fallible: if inst.fallible { 0 } else { 1 },
```

### Mutation 28: `flush` (both)

Original:
```vesper
let _ = l.program.ops.try_set(outgoing_at, token);
```

Changed:
```vesper
let _ = l.program.ops.try_set(outgoing_at, block_id);
```

### Mutation 29: `flush` (both)

Original:
```vesper
put_p(inout l, w(block_row.param), Tag::Value);
```

Changed:
```vesper
put_p(inout l, w(block_row.param), Tag::Raw);
```

### Mutation 30: `flush` (both)

Original:
```vesper
let source_set = l.program.ops.try_set(source_at, block_id);
```

Changed:
```vesper
let source_set = l.program.ops.try_set(source_at, target);
```

### Mutation 31: `flush` (both)

Original:
```vesper
let token_set = l.program.ops.try_set(token_at, token);
```

Changed:
```vesper
let token_set = l.program.ops.try_set(token_at, block_id);
```

### Mutation 32: `flush` (both)

Original:
```vesper
let cursor_set = incoming.try_set(target, inc(token_at));
```

Changed:
```vesper
let cursor_set = incoming.try_set(target, token_at);
```

### Mutation 33: `flush` (both)

Original:
```vesper
for j in 0..5 {
```

Changed:
```vesper
for j in 0..4 {
```

### Mutation 34: `flush` (both)

Original:
```vesper
i0: first_inst,
```

Changed:
```vesper
i0: 0,
```

### Mutation 35: `flush` (both)

Original:
```vesper
b0: first_block,
```

Changed:
```vesper
b0: 0,
```

### Mutation 36: `file_restores` (both)

Original:
```vesper
if restores.try_get(at) == Option::Some(key)
```

Changed:
```vesper
if found == NONE64 && restores.try_get(at) == Option::Some(key)
```

### Mutation 37: `file_restores` (both)

Original:
```vesper
let _ = restores.try_set(found, placed);
```

Changed:
```vesper
let _ = restores.try_set(found, local);
```

### Mutation 38: `state_action` (full)

Original:
```vesper
return fallible || l.ctx.names.spells
```

Changed:
```vesper
return fallible && l.ctx.names.spells
```

### Mutation 39: `state_action` (full)

Original:
```vesper
|| op == Op::Handle
```

Changed:
```vesper
|| op == Op::Project
```

### Mutation 40: `state_action` (full)

Original:
```vesper
|| op_sym == l.rem_sym
```

Changed:
```vesper
|| op_sym == l.div_sym
```

### Mutation 41: `state_action` (full)

Original:
```vesper
|| op_sym == l.shr_sym
```

Changed:
```vesper
|| op_sym == l.shl_sym
```

### Mutation 42: `push_inst` (full)

Original:
```vesper
read: op == Op::Read,
```

Changed:
```vesper
read: op != Op::Read,
```

### Mutation 43: `push_inst` (full)

Original:
```vesper
let action = state_action(in l, op, ops_start, fallible);
```

Changed:
```vesper
let action = false;
```


For the selected kernel controls, keep the complete pure fixture prefix before `// case 0:`, the indicated unchanged case function and a `main` returning 42 if that case passes, otherwise 100. Apply the exact listed production mutation and emit normally. Compile each resulting module as `M<i>` using Lean 4.37.1 (where `i` is the mutation index), then check `LowerFlushMutant<i>Proof.lean`. The theorem pairs expect a returned actual emitted fuel value distinct from the original independent array. The selected mutation/case pairs are (0,34), (23,1), (31,10), (36,28). Other mutation controls are native-only.
