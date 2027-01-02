# Linear block construction and balance replay

Chapter 1 items 7 and 18, [tracking issue #7802](https://github.com/robot-head/vesper/issues/7802).

## Scope and premises

The full Vesper replay projects the production `header_of`, `fn_bounds`, `linear_under`, `linear_type`, `holds_linear`, `number`, `split_record`, `split_places`, `drop_borrows`, `block_tokens`, `forget` and `function_balance` with their actual dependencies. It constructs resolved, finite packed function/block/instruction/type/world/name tables. No type-mode oracle replaces the actual mode resolver. The per-function tracker starts with the supplied name-table extent, unknown mode cache, known assign and raise identifiers. Fixture construction, observation and the supplied identifiers are not a proof of parsing, name interning, type inference, or generation of these tables.

The pure replay receives the independently modeled post-number/split seed (named and valued slots, slot types, entry/exit obligation sets, parts, and active flag) for the same inputs; it retains actual header decoding, borrow dropping, complete block token/successor construction, name forgetting and the semantic CFG balance verifier. Both fixtures use valid packed row offsets/lengths, in-range slots, consistent stable identities, finite acyclic field projections, bounded no-wrap offsets and appropriate input types. The pure replay does not prove the seed generator, `function_balance`, whole source typing, arbitrary graph invariants or optimizer safety. It observes the whole state of the declared boundary for these finite cases, not every internal compiler state. The full replay additionally calls actual `function_balance` and records the optional retained-owner/type result.

Source locks, Git blob IDs:

- `packages/vesper-check-data/src/world.ves`: `f04234f694b98bc8ca1e4c24e9cbbd428d616c42`
- `packages/vesper-check-data/src/types.ves`: `b3222345e83dff5ccdb1f3143fa49781048576cd`
- `packages/vesper-place-ir/src/balance.ves`: `de1157c16faa73ebd772f69c06853c76fcdff1b6`
- `packages/vesper-place-ir/src/lib.ves`: `2dfd7966f04bdb8c96cf72cea35e07a09c0e3814`
- `packages/vesper-place-ir/src/codes.ves`: `03af8da6cb8447d87e71614c7be5ad04132e18d9`
- `packages/vesper-check-data/src/names.ves`: `8bde4f8a97050bcb9151284790bc189de0183145`
- `packages/vesper-check-data/src/util.ves`: `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`

## Replay

Concatenate exactly the Vesper blocks in `LinearBlockFullReplayA.md` through `C.md` into `Full.ves`, or the analogous `LinearBlockPureReplayA.md` through `C.md` into `Pure.ves`. The exact standalone projections use the pinned bootstrap compiler (source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`). Check, run, JIT and native-build either file; each complete fixture expects return status 42. The raw and expected arrays are independent finite controls. The full fixture expects the same post-number seed as the pure fixture's supplied input and additionally checks the returned owner list from the caller.

The pure normal Lean emitter produces `Extract.lean`. The full normal emitter need not extract the recursive mode/numbering closure; it can decline the pure-CFG/tail-return requirement. The pure emitted ordinary partial `header_of` requires a constructive inhabitance witness absent from the generated structure declarations. To import the pure module, insert exactly this instance after the generated `Header` structure's terminating `end` and before the next `mutual` declaration:

```lean
instance : Nonempty «Header» := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
```

This only provides a type inhabitant for the ordinary partial declaration. It changes no emitted function or fuel definition; the proofs evaluate the separately emitted `observe$fuel`, not the ordinary partial function's opaque fallback. The unmodified emitted Lean file is not claimed importable. Compile the instance-augmented module with Lean 4.37.1 as `Extract.olean`, then check `LinearBlockDirectProof.lean` with that module in Lean's search path. The expected 41 complete-state equations use the fuel model and standard kernel axioms only.

## Finite controls

- 0. no linear function fast path
- 1. sink parameter existing numbered local
- 2. sink parameter allocated without local
- 3. in borrowed parameter preserved
- 4. inout parameter move and writeback
- 5. out parameter obligation filled by call
- 6. out unfilled return fault
- 7. synthetic sink capture not tracked
- 8. capture clears previously numbered local
- 9. linear locals number before params and values
- 10. mode bound copy avoids ownership
- 11. mode bound linear tracks generic
- 12. repeated bound last linear
- 13. repeated bound last copy
- 14. affine/string and Never excluded
- 15. function mode and tuple linear
- 16. generic wrapper copy argument
- 17. split two linear siblings
- 18. split sibling remains debt
- 19. nested split all leaves consumed
- 20. generic field substitute actual type
- 21. explicit linear marked copy field
- 22. borrowed record not split
- 23. out record not split
- 24. enum not split
- 25. local split before block bind
- 26. borrowed copy field of split parent
- 27. block parameter bind after jump transfer
- 28. branch value not consumed as jump
- 29. branch inconsistent join from actual terms
- 30. loop back-edge changed custody
- 31. matching early exit returns consumes
- 32. nonlocal exit diverges without return check
- 33. Never stops after first token generation
- 34. raise call stops before following inst and term
- 35. suspension reports retained owner and type
- 36. split suspension retains sibling owner type
- 37. out enters exit only; park before fill
- 38. missing site returns no owners
- 39. branch join block params tracked and repeated incoming header
- 40. forget parameter with projection words and local names

## Genuine source mutation controls

Each row replaces only the indicated occurrence inside the production function; run the corresponding original fixture first. The full source accepts all controls and should reject each changed program. The first 18 mutations also apply to the pure closure. These changes are deliberately faulty and are not compiler fixes.

### Mutation 0: `header_of` (both)

Original:

```vesper
at = add(at, add(PARAM_FIXED_WORDS, p.op(add(at, PARAM_PROJECTION_COUNT_AT))));
```

Changed:

```vesper
at = add(at, PARAM_FIXED_WORDS);
```

### Mutation 1: `header_of` (both)

Original:

```vesper
at = add(at, RESULT_AND_EFFECT_WORDS);
```

Changed:

```vesper
at = inc(at);
```

### Mutation 2: `header_of` (both)

Original:

```vesper
at = add(bounds, nb *% PAIR_WORDS);
```

Changed:

```vesper
at = add(bounds, nb);
```

### Mutation 3: `header_of` (both)

Original:

```vesper
at = add(captures, nc);
```

Changed:

```vesper
at = captures;
```

### Mutation 4: `header_of` (both)

Original:

```vesper
at = add(values, nv *% PAIR_WORDS);
```

Changed:

```vesper
at = add(values, nv);
```

### Mutation 5: `forget` (both)

Original:

```vesper
let _ = t.named.try_set(w(n32(p.op(at))), NONE);
```

Changed:

```vesper
let _ = t.named.try_set(w(n32(p.op(at))), 0);
```

### Mutation 6: `block_tokens` (both)

Original:

```vesper
p.op(add(bk.ha, HEADER_INCOMING_AT)) *% PAIR_WORDS
```

Changed:

```vesper
p.op(add(bk.ha, HEADER_INCOMING_AT))
```

### Mutation 7: `block_tokens` (both)

Original:

```vesper
bind(inout b, value_slot(in b, p.op(add(inc(params), k))));
```

Changed:

```vesper
consume(inout b, value_slot(in b, p.op(add(inc(params), k))));
```

### Mutation 8: `block_tokens` (both)

Original:

```vesper
returns = p.op(add(i.a, EXIT_OWNER_AT)) == widen_u64(f.name);
```

Changed:

```vesper
returns = p.op(add(i.a, EXIT_OWNER_AT)) != widen_u64(f.name);
```

### Mutation 9: `block_tokens` (both)

Original:

```vesper
let observe = site == b.site;
```

Changed:

```vesper
let observe = site != b.site;
```

### Mutation 10: `block_tokens` (both)

Original:

```vesper
types.node(i.ty).name == world.k.never
```

Changed:

```vesper
types.node(i.ty).name != world.k.never
```

### Mutation 11: `block_tokens` (both)

Original:

```vesper
n32(p.op(i.a)) == t.raise
```

Changed:

```vesper
n32(p.op(i.a)) != t.raise
```

### Mutation 12: `block_tokens` (both)

Original:

```vesper
if !diverges {
```

Changed:

```vesper
if true {
```

### Mutation 13: `block_tokens` (both)

Original:

```vesper
if bk.term == Term::Return {
```

Changed:

```vesper
if bk.term == Term::Jump {
```

### Mutation 14: `block_tokens` (both)

Original:

```vesper
p.tag(x) == Tag::Block
```

Changed:

```vesper
p.tag(x) == Tag::Value
```

### Mutation 15: `block_tokens` (both)

Original:

```vesper
bk.term == Term::Jump && p.tag(x) == Tag::Value
```

Changed:

```vesper
p.tag(x) == Tag::Value
```

### Mutation 16: `block_tokens` (both)

Original:

```vesper
op_count: b.ops.len() -% op_start
```

Changed:

```vesper
op_count: b.ops.len()
```

### Mutation 17: `block_tokens` (both)

Original:

```vesper
succ_count: b.succs.len() -% succ_start
```

Changed:

```vesper
succ_count: b.succs.len()
```

### Mutation 18: `number` (full)

Original:

```vesper
if synthetic && pass == widen_u64(TyPass::Sink)
```

Changed:

```vesper
if !synthetic && pass == widen_u64(TyPass::Sink)
```

### Mutation 19: `number` (full)

Original:

```vesper
if slot == NONE
```

Changed:

```vesper
if slot != NONE
```

### Mutation 20: `number` (full)

Original:

```vesper
b.entry.push(slot);
            b.exit.push(slot);
```

Changed:

```vesper
b.exit.push(slot);
```

### Mutation 21: `number` (full)

Original:

```vesper
} else if pass == widen_u64(TyPass::Out) {
            b.exit.push(slot);
```

Changed:

```vesper
} else if pass == widen_u64(TyPass::Out) {
            b.entry.push(slot);
```

### Mutation 22: `number` (full)

Original:

```vesper
let _ = t.named.try_set(w(n32(p.op(add(h.captures, i)))), NONE);
```

Changed:

```vesper
let _ = i;
```

### Mutation 23: `number` (full)

Original:

```vesper
b.valued.resize(inc(value), NONE);
```

Changed:

```vesper
b.valued.resize(value, NONE);
```

### Mutation 24: `split_record` (full)

Original:

```vesper
if slot == parent {
            return;
```

Changed:

```vesper
if slot != parent {
            return;
```

### Mutation 25: `split_record` (full)

Original:

```vesper
if adt.is_enum || adt.vn != 1
```

Changed:

```vesper
if !adt.is_enum || adt.vn != 1
```

### Mutation 26: `split_record` (full)

Original:

```vesper
field.modality != TyMode::Linear +% 1
```

Changed:

```vesper
field.modality == TyMode::Linear +% 1
```

### Mutation 27: `split_record` (full)

Original:

```vesper
if actual == NONE { field.ty } else { actual }
```

Changed:

```vesper
field.ty
```

### Mutation 28: `split_record` (full)

Original:

```vesper
let _ = b.entry.try_set(entry, slot);
```

Changed:

```vesper
b.entry.push(slot);
```

### Mutation 29: `split_places` (full)

Original:

```vesper
p.op(add(inst.a, READ_PASS_AT)) != widen_u64(TyPass::Sink)
```

Changed:

```vesper
p.op(add(inst.a, READ_PASS_AT)) == widen_u64(TyPass::Sink)
```

### Mutation 30: `linear_under` (full)

Original:

```vesper
node.name != world.k.never
```

Changed:

```vesper
node.name == world.k.never
```

### Mutation 31: `linear_type` (full)

Original:

```vesper
if bounded {
```

Changed:

```vesper
if !bounded {
```


The final cache-bounded mutation requires a shared tracker across two distinct bounded calls rather than a new single-function cache. Use the full replay prefix before `// case 0:`, append the following independent focused control and its entry:

```vesper
fn cache_bounds()->bool {
    let types=make_types();let world=make_world();let names=make_names();
    let mut t=tracker_new(20,types.nodes.len());
    let mut linear=bounds_new();linear.set(63,TyMode::Linear);
    let mut copy=bounds_new();copy.set(63,TyMode::Copy);
    let a=linear_type(inout t,in types,in names,in world,7,in linear,true);
    let b=linear_type(inout t,in types,in names,in world,7,in copy,true);
    a && !b && t.modes.try_get(7)==Some(MODE_UNKNOWN)
}
fn main()->u64 {if cache_bounds(){42}else{100}}
```

The original expects 42 and the mutant 100. This is a cache reuse control, not a whole multifunction checker proof.

For the selected kernel mutation controls, construct the compact pure fixture by retaining its complete prefix before `// case 0:`, copying only the indicated `case_N` function (unchanged), and adding `fn main()->u64 {if case_N(){42}else{100}}` with `N` replaced by its integer. Apply the exact mutation before normal emission. Insert the same constructive `Header` instance, compile under module name `M<i>`, and use the corresponding `LinearBlockMutant<i>Proof.lean`. Each theorem pair expects the emitted fuel result to return a value distinct from the independently supplied original array. Other mutation controls are native-only; no general theorem about mutation adequacy follows.

Kernel mutation controls: mutation 0 uses case 0; mutation 5 uses case 1; mutation 6 uses case 27; mutation 8 uses case 31.
