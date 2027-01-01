# Actual branch order harvesting and direct-return recognition

This source-linked proof checks the actual Stage 2 `refine_slice_order`
walker and the `direct_return` predicate from
[linear.ves](../src/linear.ves). The former uses unary negation to
reverse the selected truth, visits both children of a true conjunction
or false disjunction, and only admits ordinary atom edges when both
operands are named stable shared cuts. It appends forward and reverse
edges in the source order while retaining the old table prefix. A
direct return is either a return expression, the tail return of a
block, or the final statement return of a nonempty block lacking a tail.

The existing [CutCorrespondence](CutCorrespondence.lean) reasons about
comparison validity and a transcribed guard model. The source
observations here exercise the actual walker and its table append
decisions rather than substituting that model.

## Scope

* The compact extraction retains unchanged production
  `refine_slice_order`, `direct_return`, `cut_relation`,
  the decision functions from cut_transfer.ves and actual AST row
  getters. The two storage-field projections and adapters below
  explicitly restrict the boundary: the supplied shared-cut result
  table must agree with production `shared_cut` for every consulted
  name at the actual function/span and scan state. It returns the
  absent sentinel for unadmitted names.
* The one-/two-byte comparison adapter is used only for the actual
  operator spellings queried by this walker: six comparisons, not,
  conjunction and disjunction. It requires valid name slices and
  agreement with production `Names::spells` on those queries. It is
  not a universal proof of the name table, interning or arbitrary
  string equality. The real Names byte comparison and shared-cut
  collector also have a full separate native fixture.
* The source append theorem quantifies the actual emitted final append
  block with sufficient fuel. The inert-kind theorem checks the actual
  entry behavior. The relation-priority theorem uses the conditional
  spelling queries. The finite observations exercise both admitted and
  refused paths and preserve the initial table prefix. No arbitrary
  AST induction, source stability, write-summary completeness, or
  universal harvesting theorem is asserted.
* The independent minimal direct-return extraction has neither a
  name-spelling nor a shared-cut adapter. Its theorems describe the
  exact word arithmetic and AST getters; interpreting those getters
  as actual control flow requires present, correctly classified AST
  rows, in-range nonwrapping statement locations, and appropriate
  source CFG assumptions. A direct return predicate is not a complete
  termination or CFG-reachability analysis.

## Exact source closure: compact adapter module

Copy the following unchanged production declarations in order.

1. From linear.ves: `NONE32`, `NONE64`, `X_LITERAL` through
   `X_HANDLE` in source order, `STATEMENT_WORDS`, `SHORT_AND`,
   `SHORT_OR`, and all `CUT_*` string spelling constants in
   source order. From [ast.ves](../../vesper-place-ir-lower/src/ast.ves):
   `X_FOREIGN`, then `Ex` and `FnR`.
2. Use the storage-field projections below for Ast and Lc. Inside
   `impl Ast`, copy the actual ast.ves `ex`, `x`, `function`,
   `fn_index` functions, in that order. Follow them with the
   Lc projection and the explicit shared-cut result adapter below.
3. From [util.ves](../../vesper-check-data/src/util.ves):
   `add`, `inc`, `w`, `n32`, `u32_at`, `u64_at`.
4. From linear.ves: `CutOrder`. Use the Names storage projection,
   copy the actual `start` and `end` methods from
   [names.ves](../../vesper-check-data/src/names.ves), then use the
   explicit finite spelling adapter within the same impl.
5. From [cut_transfer.ves](../src/cut_transfer.ves):
   `CutRelation`, `both_tests`, `remaining_arm`, `cut_edges`.
   From linear.ves: `cut_relation`, `refine_slice_order`,
   `direct_return`.

```vesper
struct Ast { exs: ChunkSeq[Ex], xs: ChunkSeq[u64], fns: ChunkSeq[FnR], fn_by_key: ChunkSeq[u32] }
struct Lc {func: u32, admitted: ChunkSeq[u64], cut_order: ChunkSeq[CutOrder]}

// Explicit finite shared-cut result adapter; not a production write scan.
fn shared_cut(in a: Ast, inout lc: Lc, f: FnR, name: u32) -> u64 {
    lc.admitted.try_get(w(name)).unwrap_or(NONE64)
}

struct Names {text: ChunkSeq[u8], starts: ChunkSeq[u64]}
```

Inside impl Names after the unchanged start/end methods:

```vesper
    // Finite one-/two-byte comparison adapter for the operator spellings.
    // Exact source Names::spells is validated separately by native controls.
    pub fn spells(in self, sym: u32, in bytes: Slice[u8]) -> bool {
        let start = self.start(sym);
        let end = self.end(sym);
        if end -% start != bytes.len() || start > end || end > self.text.len() {
            false
        } else if bytes.len() == 1 {
            self.text.try_get(start).unwrap_or(0) == bytes.try_get(0).unwrap_or(0)
        } else if bytes.len() == 2 {
            self.text.try_get(start).unwrap_or(0) == bytes.try_get(0).unwrap_or(0)
                && self.text.try_get(start +% 1).unwrap_or(0) == bytes.try_get(1).unwrap_or(0)
        } else {
            false
        }
    }
```

| Source | Blob SHA |
| --- | --- |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |
| cut_transfer.ves | 2420d713e721b5c72972be30aab76200289b7f2a |
| ast.ves | 8bb521bbaf2440318e7a616deef7563c80b5ee61 |
| names.ves | 8bde4f8a97050bcb9151284790bc189de0183145 |
| util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |
| facts.ves | 887ed1b3dac358a9b3fcc53ff5188e82f376af72 |
| fact_domain.ves | a80754b764df8eeb303fb5d95d16bf7b7891279c |
| types.ves | b3222345e83dff5ccdb1f3143fa49781048576cd |
| drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |
| linear_transfer.ves | 99f33982c0af48986205563240ff1ef87d719618 |

Append the following exact finite observations. The fixture's separate
row initialization helpers keep the generated Lean elaboration small
without altering any production walker. The expected result is 42
on evaluator, JIT and native execution. Emit Lean as
`CutHarvestSplitExtract.lean`, compile it using pinned Lean, and check
[CutHarvestProof.lean](CutHarvestProof.lean) with that module on its search
path. The unmodified emitted module supplies the source terms. All axiom
inspections must report standard Lean axioms only.

```vesper
fn make_ast(c:u64)->Ast {
    let mut a=Ast {exs:ChunkSeq::new[Ex](),xs:ChunkSeq::new[u64](),fns:ChunkSeq::new[FnR](),fn_by_key:ChunkSeq::new[u32]()};
    add_rows(inout a); a.fns.push(function_row(if c==18 {24}else{3})); a
}
fn make_lc(c:u64)->Lc {
    let mut lc=Lc {func:if c==16 {99}else{4}, admitted:ChunkSeq::new[u64](),cut_order:ChunkSeq::new[CutOrder]()};
    lc.admitted.resize(24,NONE64); let a=lc.admitted.try_set(20,0); let b=lc.admitted.try_set(21,if c==17 || c==18 {NONE64}else{1}); let d=lc.admitted.try_set(22,2); lc
}

const EDGE_CASES: u64 = 21;
const RELATION_CASES:u64 = 10;
const RETURN_CASES:u64 = 8;
fn exp(kind:u8,a:u64,b:u64,c:u64,n:u64)->Ex {
    Ex { kind,s0:0,s1:0,a,b,c,n,m:0,x:0 }
}
fn function_row(body:u64)->FnR {
    FnR {key:4,name:4,has_body:body != NONE64,constant:false,fip:false,body,param_start:0,param_count:3,result:0,effects:0,generic_start:0,generic_count:0,cap_start:0,cap_count:0,owner:0,ext_start:0,ext_count:0}
}
fn add_name(inout n:Names,in bytes:Slice[u8]) {
    n.text.extend(in bytes); n.starts.push(n.text.len());
}
fn make_names()->Names {
    let mut n = Names {text:ChunkSeq::new[u8](),starts:ChunkSeq::new[u64]()};
    n.starts.push(0);
    add_name(inout n,in "".as_bytes());
    add_name(inout n,in "==".as_bytes());
    add_name(inout n,in "!=".as_bytes());
    add_name(inout n,in "<".as_bytes());
    add_name(inout n,in "<=".as_bytes());
    add_name(inout n,in ">".as_bytes());
    add_name(inout n,in ">=".as_bytes());
    add_name(inout n,in "&&".as_bytes());
    add_name(inout n,in "||".as_bytes());
    add_name(inout n,in "!".as_bytes());
    add_name(inout n,in "<x".as_bytes());
    n
}
fn add_rows_0(inout a:Ast) {
    a.exs.push(exp(X_NAME,20,NONE64,NONE64,0)); // 0
    a.exs.push(exp(X_NAME,21,NONE64,NONE64,0)); // 1
    a.exs.push(exp(X_NAME,22,NONE64,NONE64,0)); // 2
    a.exs.push(exp(X_LITERAL,21,NONE64,NONE64,0)); // 3
    a.exs.push(exp(X_BINARY,1,0,1,0)); // 4 equals
}

fn add_rows_1(inout a:Ast) {
    a.exs.push(exp(X_BINARY,2,0,1,0)); // 5 differs
    a.exs.push(exp(X_BINARY,3,0,1,0)); // 6 less
    a.exs.push(exp(X_BINARY,4,0,1,0)); // 7 at most
    a.exs.push(exp(X_BINARY,5,0,1,0)); // 8 greater
    a.exs.push(exp(X_BINARY,6,0,1,0)); // 9 at least
}

fn add_rows_2(inout a:Ast) {
    a.exs.push(exp(X_BINARY,10,0,1,0)); // 10 unknown
    a.exs.push(exp(X_BINARY,3,1,2,0)); // 11 second comparison
    a.exs.push(exp(X_BINARY,7,6,11,0)); // 12 and
    a.exs.push(exp(X_BINARY,8,6,11,0)); // 13 or
    a.exs.push(exp(X_UNARY,9,6,NONE64,0)); // 14 not
}

fn add_rows_3(inout a:Ast) {
    a.exs.push(exp(X_BINARY,3,0,3,0)); // 15 non-name
    a.exs.push(exp(X_NAME,23,NONE64,NONE64,0)); // 16 absent name
    a.exs.push(exp(X_BINARY,3,0,16,0)); // 17 absent comparison
    a.exs.push(exp(X_RETURN,3,NONE64,NONE64,0)); // 18 direct return
    a.exs.push(exp(X_BLOCK,0,18,NONE64,0)); // 19 block tail return
}

fn add_rows_4(inout a:Ast) {
    a.exs.push(exp(X_BLOCK,0,NONE64,NONE64,1)); // 20 last statement return
    a.exs.push(exp(X_BLOCK,0,NONE64,NONE64,0)); // 21 empty block
    a.exs.push(exp(X_BLOCK,0,3,NONE64,1)); // 22 tail outweighs last statement
    a.exs.push(exp(X_BLOCK,3,NONE64,NONE64,1)); // 23 nonreturn statement
    a.exs.push(exp(X_ASSIGN,0,1,3,0)); // 24 write to param 21
}

fn add_rows(inout a:Ast) {
    add_rows_0(inout a);
    add_rows_1(inout a);
    add_rows_2(inout a);
    add_rows_3(inout a);
    add_rows_4(inout a);
    a.xs.push(0); a.xs.push(0); a.xs.push(18); a.xs.push(0); a.xs.push(0); a.xs.push(3);
    a.fn_by_key.push(0); a.fn_by_key.push(0); a.fn_by_key.push(0); a.fn_by_key.push(0); a.fn_by_key.push(1);
}
fn edge_observe(c:u64)->bool {
    let names=make_names();
    let a = make_ast(c);
    let mut lc=make_lc(c);
    lc.cut_order.push(CutOrder{lower:99,upper:100});
    let id:u64 = if c<=1 {4} else if c==2 {5} else if c<=4 {6} else if c==5 {7} else if c==6 {8} else if c==7 {9} else if c<=9 {12} else if c<=11 {13} else if c==12 {14} else if c==13 {10} else if c==14 {15} else if c==15 {17} else if c==19 {3} else if c==20 {11} else {6};
    let truth = c!=1 && c!=2 && c!=4 && c!=5 && c!=7 && c!=9 && c!=10;
    refine_slice_order(in names,inout lc,in a,a.ex(id),truth);
    let expected:u64 = if c==0 || c==2 || c==8 || c==10 {3} else if c==3 || c==4 || c==5 || c==6 || c==7 || c==12 || c==20 {2} else {1};
    if lc.cut_order.len()!=expected { return false; }
    let Some(prefix) = lc.cut_order.try_get(0) else {return false;};
    if prefix.lower!=99 || prefix.upper!=100 {return false;}
    if expected==1 {return true;}
    let Some(first)=lc.cut_order.try_get(1) else {return false;};
    let reverse=c==4 || c==5 || c==6 || c==10 || c==12;
    let x:u64=if c==20 {1}else if reverse {1}else{0}; let y:u64=if c==20 {2}else if reverse {0}else{1};
    if first.lower!=x || first.upper!=y {return false;}
    if expected==2 {return true;}
    let Some(second)=lc.cut_order.try_get(2) else {return false;};
    if c==8 {second.lower==1 && second.upper==2}
    else if c==10 {second.lower==2 && second.upper==1}
    else {second.lower==1 && second.upper==0}
}
fn relation_observe(c:u64)->bool {
    let names=make_names();
    let op = if c==0 {1u32} else if c==1 {2u32} else if c==2 {3u32} else if c==3 {4u32} else if c==4 {5u32} else if c==5 {6u32} else if c==6 {7u32} else if c==7 {10u32} else if c==8 {0u32} else {NONE32};
    cut_relation(in names,op) == (if c<6 {wrapping_u8(c)} else {CutRelation::Other})
}
fn return_observe(c:u64)->bool {
    let a=make_ast(0);
    let id:u64=if c==0 {18} else if c==1 {19} else if c==2 {20} else if c==3 {21} else if c==4 {22} else if c==5 {23} else if c==6 {NONE64} else {3};
    direct_return(in a,id)==(c<3)
}
fn main()->i32 {
    for c in 0..EDGE_CASES {if !edge_observe(c) {return wrapping_i32(c+%1);}}
    for c in 0..RELATION_CASES {if !relation_observe(c) {return wrapping_i32(c+% EDGE_CASES+%1);}}
    for c in 0..RETURN_CASES {if !return_observe(c) {return wrapping_i32(c+% EDGE_CASES+% RELATION_CASES+%1);}}
    42
}
```

## Full production native fixture

For separate native evidence using actual Names::spells and shared_cut,
replace the compact closure with the following closure:

1. From linear.ves: `NONE32`, `NONE64`, `X_LITERAL` through
   `X_HANDLE`, `PAIR_WORDS`, `HALF_WORD_MASK` in source order;
   from ast.ves: `X_FOREIGN`, `MATCH_ROW_WORDS`, `MATCH_BODY_WORD`,
   `CALL_ARG_WORDS`, `CALL_ARG_VALUE_OFFSET`; from drain.ves:
   `FILL_UNKNOWN`.
2. From types.ves: `TyPass`; from linear.ves `BindingKind`,
   from linear_transfer.ves `Own`, from linear.ves `Lb`;
   from ast.ves `Ex`, `FnR`, `Pm`, `Hd`, `Cl`.
3. Use the following Ast storage projection and the unchanged
   `CutOrder` from linear.ves, then the full Lc field projection.
   Include original Ast methods `ex`, `x`, `function`, `param`,
   `fn_index`, `is_constant`, `first_match_row`, `match_body`.
4. Copy `add`, `inc`, `w`, `n32`, `u32_at`, `u64_at` from
   util.ves; `note_written`, `contains_name` from fact_domain.ves;
   then `find`, `binding`, `known_cut`, `bound_name`,
   `constant_cut` from linear.ves.
5. From facts.ves `xs`, `call_arg`, `children`; from linear.ves
   `place_root`, `cut_writes`, `scan_cut_writes`, `stable_cut`,
   `shared_cut`, using unchanged bodies.
6. From linear.ves, `STATEMENT_WORDS`, `SHORT_AND`, `SHORT_OR`,
   all `CUT_*` string spelling constants in source order. Use Names
   projection above with original names.ves methods `start`, `end`,
   `spells` (not the finite adapter).
7. From cut_transfer.ves `CutRelation`, `both_tests`,
   `remaining_arm`, `cut_edges`; from linear.ves `cut_relation`,
   `refine_slice_order`, `direct_return`.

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
    cut_order: ChunkSeq[CutOrder],
    pending: ChunkSeq[u64],
    env: ChunkSeq[Lb],
    func: u32,
    cut_writes: ChunkSeq[u32],
    cuts_scanned: bool,
}
```

Append the following alternate fixture constructors, then the common
fixture above starting at `const EDGE_CASES`. For exact full native
fixture replay, inline the five add_rows helpers into add_rows in
order, retaining the final xs and fn-by-key pushes. The expected
result is 42. These are independent native full composition controls
under explicit AST tables, not a full production Lean extraction.

```vesper
fn make_ast(c:u64)->Ast {
    let mut a=Ast {exs:ChunkSeq::new[Ex](),xs:ChunkSeq::new[u64](),fns:ChunkSeq::new[FnR](),pms:ChunkSeq::new[Pm](),fn_by_key:ChunkSeq::new[u32](),hds:ChunkSeq::new[Hd](),cls:ChunkSeq::new[Cl]()};
    add_rows(inout a); a.fns.push(function_row(if c==18 {24}else{3}));
    a.pms.push(Pm {name:20,pass:TyPass::In,lent_inout:false,proj_start:0,proj_count:0,ty:0,s0:10,s1:20});
    a.pms.push(Pm {name:21,pass:TyPass::In,lent_inout:false,proj_start:0,proj_count:0,ty:0,s0:30,s1:40});
    a.pms.push(Pm {name:22,pass:TyPass::In,lent_inout:false,proj_start:0,proj_count:0,ty:0,s0:50,s1:60});
    a
}
fn bind_row(name:u32,s0:u64,s1:u64)->Lb {
    Lb {name,owner_type:0,continuation:false,tracked:false,stream:false,strict_linear:false,required:false,region:false,ty:NONE32,kind:BindingKind::BorrowedParameter,lent:false,state:Own::Unknown,fill:FILL_UNKNOWN,s0,s1}
}
fn make_lc(c:u64)->Lc {
    let mut lc=Lc {func:if c==16 {99}else{4},pending:ChunkSeq::new[u64](),env:ChunkSeq::new[Lb](),cut_writes:ChunkSeq::new[u32](),cuts_scanned:false,cut_order:ChunkSeq::new[CutOrder]()};
    lc.env.push(bind_row(20,10,20)); lc.env.push(bind_row(21,if c==17 {31}else{30},40));lc.env.push(bind_row(22,50,60));lc
}
```

## Independent direct-return kernel fixture

For this smaller adapter-free proof, create a separate source module:
all `X_LITERAL` through `X_HANDLE`, `NONE64`, `STATEMENT_WORDS`
from linear.ves in source order, `X_FOREIGN` and `Ex` from ast.ves.
Define the projection `struct Ast { exs: ChunkSeq[Ex], xs: ChunkSeq[u64] }`.
Copy actual `ex` and `x` in impl Ast, then actual `add`, `u64_at`
from util.ves and `direct_return` from linear.ves.
Append the following fixture. Emit under `ReturnMinimalExtract.lean`,
compile it with pinned Lean, and separately check
[CutDirectReturnProof.lean](CutDirectReturnProof.lean). It uses a distinct
import module, not a combined import alongside CutHarvestSplitExtract.

```vesper
const RETURN_CASES:u64=8;
fn expr(kind:u8,a:u64,b:u64,n:u64)->Ex {
    Ex {kind,s0:0,s1:0,a,b,c:NONE64,n,m:0,x:0}
}
fn return_observe(c:u64)->bool {
    let mut a=Ast{exs:ChunkSeq::new[Ex](),xs:ChunkSeq::new[u64]()};
    a.exs.push(expr(X_RETURN,0,NONE64,0));
    a.exs.push(expr(X_LITERAL,0,NONE64,0));
    let leaf=if c==0 {expr(X_RETURN,0,NONE64,0)}
        else if c==1 {expr(X_BLOCK,0,0,0)}
        else if c==2 {expr(X_BLOCK,0,NONE64,1)}
        else if c==3 {expr(X_BLOCK,0,NONE64,0)}
        else if c==4 {expr(X_BLOCK,0,1,1)}
        else if c==5 {expr(X_BLOCK,0,NONE64,1)}
        else {expr(X_LITERAL,0,NONE64,0)};
    a.exs.push(leaf);
    a.xs.push(0); a.xs.push(0); a.xs.push(if c==5 {1}else{0});
    direct_return(in a,if c==6 {NONE64}else{2})==(c<3)
}
fn main()->i32 { for c in 0..RETURN_CASES { if !return_observe(c) { return wrapping_i32(c+%1); }} 42 }
```

## Production mutation controls

Each mutation changes production source independently; all must fail
the full native fixture as indicated. Compact kernel mutation replays for negation, and false, or true,
both right, span order, symbol exact and unknown right use the same
fixture-only split and actual production change under the stated adapter
premises. The expected finite edge observation becomes `some false`
at `replayFuel` rather than `some true`; the relation observation
becomes `false` rather than `true`. The length check
is a genuine production Names::spells mutation in the full native
fixture, not a proof of the adapter's correspondence. Three direct
return mutations also use the independent minimal source module and
must change the indicated observation from `true` to `false`.

| Mutation | Observation | Case | Expected full native exit |
| --- | --- | ---: | ---: |
| negation | `edge_observe` | 12 | 13 |
| and false | `edge_observe` | 9 | 10 |
| or true | `edge_observe` | 11 | 12 |
| both right | `edge_observe` | 8 | 9 |
| comparison equal | `edge_observe` | 0 | 1 |
| forward reverse | `edge_observe` | 3 | 4 |
| span order | `edge_observe` | 3 | 1 |
| symbol exact | `relation_observe` | 0 | 1 |
| len spelling | `relation_observe` | 0 | 1 |
| nonname gate | `edge_observe` | 14 | 15 |
| unknown right | `edge_observe` | 15 | 16 |
| direct leaf | `return_observe` | 0 | 32 |
| direct tail | `return_observe` | 1 | 33 |
| direct last | `return_observe` | 2 | 34 |

* **negation**: replace `a.ex(test.b), !truth` with `a.ex(test.b), truth` (whitespace normalized).
* **and false**: replace `(conjunction && truth)` with `conjunction` (whitespace normalized).
* **or true**: replace `(disjunction && !truth)` with `disjunction` (whitespace normalized).
* **both right**: replace `refine_slice_order(in names, inout lc, in a, y, truth);` with `let ignored = y;` (whitespace normalized).
* **comparison equal**: replace `(truth, truth)` with `(truth, false)` (whitespace normalized).
* **forward reverse**: replace `(truth, !truth)` with `(!truth, truth)` (whitespace normalized).
* **span order**: replace `CutOrder { lower: left, upper: right }` with `CutOrder { lower: right, upper: left }` (whitespace normalized).
* **symbol exact**: replace `if names.spells(op, in CUT_EQ.as_bytes())` with `if names.spells(op, in CUT_NE.as_bytes())` (whitespace normalized).
* **len spelling**: replace `if end -% start != bytes.len()` with `if end -% start == bytes.len()` (whitespace normalized).
* **nonname gate**: replace `if x.kind != X_NAME || y.kind != X_NAME` with `if x.kind != X_NAME && y.kind != X_NAME` (whitespace normalized).
* **unknown right**: replace `if right == NONE64 { return;` with `if false { return;` (whitespace normalized).
* **direct leaf**: replace `return branch.kind == X_RETURN;` with `return false;` (whitespace normalized).
* **direct tail**: replace `return a.ex(branch.b).kind == X_RETURN;` with `return false;` (whitespace normalized).
* **direct last**: replace `a.ex(a.x(end -% 1)).kind == X_RETURN` with `a.ex(a.x(end -% 1)).kind != X_RETURN` (whitespace normalized).

## Public source controls

The two proved guard polarities should accept and return 42; the
branches that cannot establish both comparisons must be rejected
with E0301. These are actual source checker controls, distinct from
universal AST or source stability claims.

### negated

Expected: 42.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in m:u64,in b:u64) -> u64 {
    let mut v=ChunkSeq::new[u64](); v.push(0);v.push(7);v.push(8);v.push(0);
    if !(a > b) { put_two(inout v[0..a],inout v[b..4]) } else {0}
}
pub fn main()->u64 {guarded(1,2,3)}
```

### false or

Expected: 42.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in m:u64,in b:u64) -> u64 {
    let mut v=ChunkSeq::new[u64](); v.push(0);v.push(7);v.push(8);v.push(0);
    if a > m || m > b {return 0;}
    put_two(inout v[0..a],inout v[b..4])
}
pub fn main()->u64 {guarded(1,2,3)}
```

### true or

Expected: E0301.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in m:u64,in b:u64) -> u64 {
    let mut v=ChunkSeq::new[u64](); v.push(0);v.push(7);v.push(8);v.push(0);
    if a <= m || m <= b {put_two(inout v[0..a],inout v[b..4])} else {0}
}
pub fn main()->u64 {guarded(3,3,1)}
```

### false and

Expected: E0301.

```vesper
fn put_two(inout a: Slice[u64], inout b: Slice[u64]) -> u64 {
    let p = a.try_set(0,20); let q = b.try_set(0,22);
    a.try_get(0).unwrap_or(0) +% b.try_get(0).unwrap_or(0)
}
fn guarded(in a:u64,in m:u64,in b:u64) -> u64 {
    let mut v=ChunkSeq::new[u64](); v.push(0);v.push(7);v.push(8);v.push(0);
    if a > m && m > b {return 0;}
    put_two(inout v[0..a],inout v[b..4])
}
pub fn main()->u64 {guarded(3,3,1)}
```
