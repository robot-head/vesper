# Actual stable cut identity and write-summary admission

The Stage 2 [linear checker](../src/linear.ves) assigns a bound identity
after it has scanned the enclosing function's writes. The current lexical
lookup supplies the latest binding. The checker refuses an identity when
the scan has not completed, the binding index is outside the low word
range, or the spelling is present in the write set. Valid bound identities
are therefore conditional on the actual lookup and write summary.
Constants are tagged above all low-half binding indices; the tag is
injective for their word-sized symbols and cannot equal the absent
sentinel. A bare name uses its known local identity first; when that
identity is absent, actual AST constant recognition can select the tagged
constant. A zero-argument call can also name a constant.

The separate source visitor traverses the AST to collect assignment roots,
field receivers, explicit and declared writable call arguments, and
nested children. Its scratch worklist is restored on return. Shared
parameter admission also checks the selected binding's span against the
actual shared parameter row. The source observations below exercise these
decisions without weakening any refusal.

## Scope and premises

* The proof uses the exact emitted read-only production declarations,
  with the listed `Ast` and `Lc` storage-field projections. The
  lookup and name-membership functions are emitted as partial loops
  in the ordinary pure representation. The symbolic decision theorems
  quantify those actual results; concrete finite-fuel observations
  exercise their traversal. No universal latest-binding traversal or
  write-set completeness theorem is inferred.
* Binding identity means the current lexical binding index bounded by
  `HALF_WORD_MASK`; the caller supplies valid name, AST function-table
  and span associations. The tagged constant namespace is distinct
  from that index range. Constant resolution is the actual AST
  constant query, not a proof of arbitrary constant evaluation or
  shadowing behavior in every program.
* A write set must conservatively include the relevant writes before a
  successful known-cut decision can justify stable source bounds.
  The recursive visitor has separate finite concrete native controls
  for assignment, call, child traversal, scratch restoration and
  shared parameter checks. Its larger emitted Lean module is a
  distinct source fixture; only the compact read-only fixture is
  imported in the proof. This is not a kernel theorem for the
  recursive visitor, arbitrary mutation epochs, whole CFG, complete
  alias checking or native slice safety.
* The public rebound program may still be rejected at native lowering
  despite accepting in earlier stages. The proof does not change or
  waive that rejection.

## Exact source closure

Copy the following unchanged declarations into a standalone Vesper
module in order, retaining the exact field types and production bodies.

1. From linear.ves: `NONE32`, `NONE64`, `X_LITERAL` through
   `X_HANDLE` (all expression kind declarations in source order),
   `PAIR_WORDS`, `HALF_WORD_MASK`.
2. From [ast.ves](../../vesper-place-ir-lower/src/ast.ves):
   `X_FOREIGN`, `MATCH_ROW_WORDS`, `MATCH_BODY_WORD`,
   `CALL_ARG_WORDS`, `CALL_ARG_VALUE_OFFSET`; and
   `FILL_UNKNOWN` from [drain.ves](../../vesper-check-data/src/drain.ves).
3. `TyPass` from [types.ves](../../vesper-check-data/src/types.ves),
   `BindingKind` from linear.ves, `Own` from
   [linear_transfer.ves](../src/linear_transfer.ves), `Lb` from linear.ves,
   and `Ex`, `FnR`, `Pm`, `Hd`, `Cl` from ast.ves.
4. Use the storage-field projections below. Include the original
   ast.ves implementations inside `impl Ast`, in this order:
   `ex`, `x`, `function`, `param`, `fn_index`, `is_constant`,
   `first_match_row`, `match_body`.
5. From [util.ves](../../vesper-check-data/src/util.ves):
   `add`, `inc`, `w`, `n32`, `u32_at`, `u64_at`.
6. From [fact_domain.ves](../../vesper-check-core-typing/src/fact_domain.ves):
   `note_written`, `contains_name`.
7. From linear.ves: `find`, `binding`, `known_cut`, `bound_name`,
   `constant_cut`.

```vesper
struct Ast {
    exs: ChunkSeq[Ex],
    xs: ChunkSeq[u64],
    fns: ChunkSeq[FnR],
    pms: ChunkSeq[Pm],
    fn_by_key: ChunkSeq[u32],
    hds: ChunkSeq[Hd],
    cls: ChunkSeq[Cl],
}

struct Lc {
    pending: ChunkSeq[u64],
    env: ChunkSeq[Lb],
    func: u32,
    cut_writes: ChunkSeq[u32],
    cuts_scanned: bool,
}
```

| Source | Blob SHA |
| --- | --- |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |
| ast.ves | 8bb521bbaf2440318e7a616deef7563c80b5ee61 |
| fact_domain.ves | a80754b764df8eeb303fb5d95d16bf7b7891279c |
| facts.ves | 887ed1b3dac358a9b3fcc53ff5188e82f376af72 |
| util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |
| types.ves | b3222345e83dff5ccdb1f3143fa49781048576cd |
| drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |
| linear_transfer.ves | 99f33982c0af48986205563240ff1ef87d719618 |

## Read-only proof fixture

Append the following executable observations and the read-only entry
point. Check the Vesper source and run it on evaluator, JIT and Linux
native; the expected result is 42. Emit Lean under the module name
`StabilityExtract.lean`, compile the module with the pinned Lean
version, and check [StableCutProof.lean](StableCutProof.lean) with that
module on its import path. The emitted module is unchanged. The proof
includes all theorem axiom inspections, which must report only standard
Lean axioms, not sorryAx. The named `replayFuel` applies only to the
concrete finite observations.

```vesper
const BASE_CASES: u64 = 18;
fn expr(k: u8, a: u64, b: u64, c: u64, n: u64) -> Ex {
    Ex { kind:k, s0:0, s1:0, a,b,c,n,m:0,x:0 }
}
fn lb(name: u32, s0: u64, s1: u64) -> Lb {
    Lb { name, owner_type:0, continuation:false, tracked:false, stream:false, strict_linear:false, required:false, region:false, ty:NONE32, kind:BindingKind::BorrowedParameter, lent:false, state:Own::Unknown, fill:FILL_UNKNOWN,s0,s1 }
}
fn pm(name: u32, pass: u8, s0: u64, s1: u64) -> Pm {
    Pm {name,pass,lent_inout:false,proj_start:0,proj_count:0,ty:0,s0,s1}
}
fn fr(key: u32, constant: bool, body: u64, start: u64, count: u64) -> FnR {
    FnR {key,name:key,has_body:body != NONE64,constant,fip:false,body,param_start:start,param_count:count,result:0,effects:0,generic_start:0,generic_count:0,cap_start:0,cap_count:0,owner:0,ext_start:0,ext_count:0}
}
fn shell_ast() -> Ast {
    let mut a = Ast {exs:ChunkSeq::new[Ex](),xs:ChunkSeq::new[u64](),fns:ChunkSeq::new[FnR](),pms:ChunkSeq::new[Pm](),fn_by_key:ChunkSeq::new[u32](),hds:ChunkSeq::new[Hd](),cls:ChunkSeq::new[Cl]()};
    a.fns.push(fr(2,true,NONE64,0,0));
    a.fns.push(fr(3,false,NONE64,0,0));
    a.fn_by_key.push(0); a.fn_by_key.push(0); a.fn_by_key.push(1); a.fn_by_key.push(2);
    a.exs.push(expr(X_NAME,2,NONE64,NONE64,0));
    a.exs.push(expr(X_NAME,3,NONE64,NONE64,0));
    a
}
fn shell_lc(scanned:bool) -> Lc {
    let mut lc = Lc {pending:ChunkSeq::new[u64](), env:ChunkSeq::new[Lb](),func:4,cut_writes:ChunkSeq::new[u32](),cuts_scanned:scanned};
    lc.env.push(lb(1,10,20)); lc.env.push(lb(3,30,40)); lc.env.push(lb(1,50,60));
    lc
}
fn base_control(c:u64) -> bool {
    let a = shell_ast();
    let mut lc = shell_lc(c != 0);
    if c == 0 { return known_cut(in lc,1) == NONE64; }
    if c == 1 { return known_cut(in lc,1) == 2; }
    if c == 2 { return known_cut(in lc,3) == 1; }
    if c == 3 { return known_cut(in lc,7) == NONE64; }
    if c == 4 { lc.cut_writes.push(1); return known_cut(in lc,1) == NONE64; }
    if c == 5 { lc.cut_writes.push(3); return known_cut(in lc,1) == 2; }
    if c == 6 { return constant_cut(0) == 4294967296; }
    if c == 7 { return constant_cut(NONE32) == 8589934591; }
    if c == 8 { return bound_name(in lc,in a,a.ex(0)) == constant_cut(2); }
    if c == 9 { return bound_name(in lc,in a,a.ex(1)) == 1; }
    if c == 10 { return bound_name(in lc,in a,expr(X_CALL,0,0,NONE64,0)) == constant_cut(2); }
    if c == 11 { return bound_name(in lc,in a,expr(X_CALL,0,0,NONE64,1)) == NONE64; }
    if c == 12 { return bound_name(in lc,in a,expr(X_CALL,1,0,NONE64,0)) == NONE64; }
    if c == 13 { return bound_name(in lc,in a,expr(X_FIELD,0,0,NONE64,0)) == NONE64; }
    if c == 14 { lc.cut_writes.push(3); return bound_name(in lc,in a,a.ex(1)) == NONE64; }
    if c == 15 { lc.env.push(lb(2,0,1)); return bound_name(in lc,in a,a.ex(0)) == 3; }
    if c == 16 { lc.env.push(lb(2,0,1)); lc.cut_writes.push(2); return bound_name(in lc,in a,a.ex(0)) == constant_cut(2); }
    note_written(inout lc.cut_writes,NONE32);
    lc.cut_writes.len() == 0
}

fn main() -> i32 { for c in 0..BASE_CASES { if !base_control(c) { return wrapping_i32(c +% 1); } } 42 }
```

## Full native write-summary fixture

For a separate full native observation, extend the source closure
(before the observation functions) with the unchanged `xs`,
`call_arg` and `children` declarations from
[facts.ves](../src/facts.ves), followed by `place_root`, `cut_writes`,
`scan_cut_writes`, `stable_cut`, `shared_cut` from linear.ves.
Keep the read-only observations, replace their entry point with the
following fixture and entry point. Expected result: 42. This full
fixture supplies native visitor evidence only.

```vesper
const WALK_CASES: u64 = 20;
// The root is a block whose children include a field assignment, a method
// receiver, an ordinary call with explicit and declared writable passes,
// and a nested write in an if arm. The initial worklist prefix is retained.
fn write_ast() -> Ast {
    let mut a = shell_ast();
    a.exs.push(expr(X_NAME,1,NONE64,NONE64,0)); // 2
    a.exs.push(expr(X_FIELD,2,99,NONE64,0)); // 3
    a.exs.push(expr(X_LITERAL,0,NONE64,NONE64,0)); // 4
    a.exs.push(expr(X_ASSIGN,0,3,4,0)); // 5: root 1
    a.exs.push(expr(X_NAME,5,NONE64,NONE64,0)); // 6
    a.exs.push(expr(X_FIELD,6,90,NONE64,0)); // 7
    a.exs.push(expr(X_CALL,7,0,NONE64,0)); // 8: receiver 5
    a.exs.push(expr(X_NAME,6,NONE64,NONE64,0)); // 9
    a.exs.push(expr(X_NAME,7,NONE64,NONE64,0)); // 10
    a.exs.push(expr(X_NAME,8,NONE64,NONE64,0)); // 11
    a.exs.push(expr(X_NAME,9,NONE64,NONE64,0)); // 12
    a.exs.push(expr(X_NAME,10,NONE64,NONE64,0)); // 13
    a.exs.push(expr(X_NAME,11,NONE64,NONE64,0)); // 14
    a.exs.push(expr(X_CALL,14,0,NONE64,5)); // 15
    a.exs.push(expr(X_NAME,12,NONE64,NONE64,0)); // 16
    a.exs.push(expr(X_ASSIGN,0,16,4,0)); // 17
    a.exs.push(expr(X_IF,4,17,NONE64,0)); // 18
    a.exs.push(expr(X_BLOCK,10,NONE64,NONE64,4)); // 19
    a.xs.push(widen_u64(TyPass::Inout)); a.xs.push(9); // explicit 6
    a.xs.push(widen_u64(TyPass::Out)); a.xs.push(10); // explicit 7
    a.xs.push(widen_u64(TyPass::In)); a.xs.push(11); // declared inout 8
    a.xs.push(widen_u64(TyPass::In)); a.xs.push(12); // declared out 9
    a.xs.push(widen_u64(TyPass::Sink)); a.xs.push(13); // shared/sink 10 not written
    a.xs.push(0); a.xs.push(0); a.xs.push(5);
    a.xs.push(0); a.xs.push(0); a.xs.push(8);
    a.xs.push(0); a.xs.push(0); a.xs.push(15);
    a.xs.push(0); a.xs.push(0); a.xs.push(18);
    a.pms.push(pm(0,TyPass::In,0,0)); a.pms.push(pm(0,TyPass::In,0,0));
    a.pms.push(pm(0,TyPass::Inout,0,0)); a.pms.push(pm(0,TyPass::Out,0,0)); a.pms.push(pm(0,TyPass::In,0,0));
    a.pms.push(pm(1,TyPass::In,10,20)); a.pms.push(pm(3,TyPass::In,30,40)); a.pms.push(pm(10,TyPass::Inout,70,80)); a.pms.push(pm(13,TyPass::In,100,110));
    a.fns.push(fr(11,false,NONE64,0,5)); a.fns.push(fr(4,false,19,5,4));
    // fn_by_key currently contains keys 0..3.
    a.fn_by_key.push(4);
    for key in 5..11 { a.fn_by_key.push(0); }
    a.fn_by_key.push(3);
    a
}
fn walk_control(c:u64) -> bool {
    let a = write_ast();
    let mut lc = shell_lc(false);
    lc.pending.push(123);
    lc.env.push(lb(10,70,80)); lc.env.push(lb(13,100,110)); lc.env.push(lb(13,120,130));
    if c == 0 { return place_root(in a,3) == 1; }
    if c == 1 { return place_root(in a,4) == NONE32; }
    if c == 2 { return stable_cut(inout lc,in a,3) == 1 && lc.cuts_scanned; }
    if c == 3 { return stable_cut(inout lc,in a,1) == NONE64; }
    scan_cut_writes(inout lc,in a);
    if c == 4 { return lc.pending.len() == 1 && lc.pending.try_get(0).unwrap_or(0) == 123; }
    if c == 5 { return contains_name(in lc.cut_writes,5); }
    if c == 6 { return contains_name(in lc.cut_writes,6); }
    if c == 7 { return contains_name(in lc.cut_writes,7); }
    if c == 8 { return contains_name(in lc.cut_writes,8); }
    if c == 9 { return contains_name(in lc.cut_writes,9); }
    if c == 10 { return !contains_name(in lc.cut_writes,10); }
    if c == 11 { return contains_name(in lc.cut_writes,12); }
    if c == 12 { return lc.cut_writes.len() == 7; }
    if c == 13 { let old = lc.cut_writes.len(); scan_cut_writes(inout lc,in a); return lc.cut_writes.len() == old; }
    if c == 14 { return shared_cut(in a,inout lc,a.function(3),3) == 1; }
    if c == 15 { return shared_cut(in a,inout lc,a.function(3),10) == NONE64; }
    if c == 16 { return shared_cut(in a,inout lc,a.function(3),13) == NONE64; }
    if c == 17 { lc.env.truncate(5); return shared_cut(in a,inout lc,a.function(3),13) == 4; }
    if c == 18 { return shared_cut(in a,inout lc,a.function(1),3) == NONE64; }
    lc.func = 99; lc.cuts_scanned = false; return stable_cut(inout lc,in a,3) == NONE64 && !lc.cuts_scanned;
}

fn main() -> i32 { for c in 0..BASE_CASES { if !base_control(c) { return wrapping_i32(c +% 1); } } for c in 0..WALK_CASES { if !walk_control(c) { return wrapping_i32(c +% 20); } } 42 }
```

## Actual source mutations

Independently change each production source declaration before extraction.
All rows are native failure controls. For the read-only rows, separately
emit the mutant as `StabilityExtract.lean` and kernel-check its
`base_control$fuel` observation at the named replay fuel: the expected
result changes to `some false`, rather than `some true`. The recursive
visitor rows are native-only.

| Mutation | Observation function | Case | Native exit |
| --- | --- | ---: | ---: |
| unscanned | `base_control` | 0 | 1 |
| written | `base_control` | 4 | 5 |
| latest | `base_control` | 1 | 2 |
| constant tag | `base_control` | 6 | 7 |
| constant fallback | `base_control` | 15 | 16 |
| call arity | `base_control` | 11 | 12 |
| sentinel record | `base_control` | 17 | 18 |
| assignment | `walk_control` | 3 | 23 |
| receiver | `walk_control` | 5 | 25 |
| explicit out | `walk_control` | 7 | 27 |
| declared inout | `walk_control` | 8 | 28 |
| declared out | `walk_control` | 9 | 29 |
| skip child | `walk_control` | 3 | 23 |
| scratch | `walk_control` | 4 | 24 |
| rescan | `walk_control` | 13 | 33 |
| shared mode | `walk_control` | 15 | 35 |
| shadow span | `walk_control` | 16 | 36 |

* **unscanned**: replace `!lc.cuts_scanned || index > HALF_WORD_MASK` with `index > HALF_WORD_MASK` (whitespace normalized here).
* **written**: replace `|| contains_name(in lc.cut_writes, name)` with `|| false` (whitespace normalized here).
* **latest**: replace `if b.name == name { return i;` with `if b.name == name { return 0;` (whitespace normalized here).
* **constant tag**: replace `add(inc(HALF_WORD_MASK), w(name))` with `w(name)` (whitespace normalized here).
* **constant fallback**: replace `if cut == NONE64 && a.is_constant(n32(value.a))` with `if a.is_constant(n32(value.a))` (whitespace normalized here).
* **call arity**: replace `if value.kind == X_CALL && value.n == 0` with `if value.kind == X_CALL` (whitespace normalized here).
* **sentinel record**: replace `if name != NONE32 { written.push(name);` with `if true { written.push(name);` (whitespace normalized here).
* **assignment**: replace `note_written(inout written, place_root(in a, e.b));` with `note_written(inout written, place_root(in a, e.c));` (whitespace normalized here).
* **receiver**: replace `note_written(inout written, place_root(in a, target.a));` with `note_written(inout written, NONE32);` (whitespace normalized here).
* **explicit out**: replace `if pass == TyPass::Inout || pass == TyPass::Out` with `if pass == TyPass::Inout` (whitespace normalized here).
* **declared inout**: replace `if pm.pass == TyPass::Inout || pm.pass == TyPass::Out` with `if pm.pass == TyPass::Out` (whitespace normalized here).
* **declared out**: replace `if pm.pass == TyPass::Inout || pm.pass == TyPass::Out` with `if pm.pass == TyPass::Inout` (whitespace normalized here).
* **skip child**: replace `cut_writes(in a, child, inout written, inout kids);` with `let ignored = child;` (whitespace normalized here).
* **scratch**: replace `kids.truncate(base);` with `kids.truncate(0);` (whitespace normalized here).
* **rescan**: replace `if lc.cuts_scanned { return;` with `if false { return;` (whitespace normalized here).
* **shared mode**: replace `pm.name == name && pm.pass == TyPass::In && pm.s0` with `pm.name == name && pm.s0` (whitespace normalized here).
* **shadow span**: replace `&& pm.s0 == b.s0 && pm.s1 == b.s1` with `&& true` (whitespace normalized here).

## Public source controls

These independent public programs illustrate expected acceptance,
conservative refusal and the remaining rebound native-lowering limitation.
They are distinct from the kernel proof.

### stable

Expected: check and evaluator/JIT/native result 42.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in b:u64) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if a <= b { put_two(inout v[0..a],inout v[b..4]) } else { 0 }
}
pub fn main()->u64 { guarded(1,3) }
```

### shadow

Expected: E0301 refusal.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in b:u64) -> u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    if a <= b { let a = 3u64; put_two(inout v[0..a],inout v[b..4]) } else { 0 }
}
pub fn main()->u64 { guarded(1,2) }
```

### rebound

Expected: check, evaluator and JIT acceptance (42 on execution), native E0301 refusal.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
pub fn main()->u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    let mut m = 2u64; m = 3u64;
    put_two(inout v[0..m],inout v[m..4])
}
```

### explicit write

Expected: E0301 refusal.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn change(inout a:u64) { a = 3; }
fn guarded(in a:u64,in b:u64)->u64 {
    let mut v = ChunkSeq::new[u64](); v.push(0); v.push(7); v.push(8); v.push(0);
    let mut m = a;
    if m <= b { change(inout m); put_two(inout v[0..m],inout v[b..4]) } else { 0 }
}
pub fn main()->u64 { guarded(1,2) }
```
