# Observed ordinary two-scalar ready arena

This finite certificate is a trace-level witness for two ordinary Vesper call shapes: distinct mutable local roots, and two disjoint fields of one initialized product. The witness uses the actual source symbolic verifier's post-admission/pre-writeback ready boundary and the same actual arena through both selected postcondition assumptions and publications.

The source-verifier component retains the complete source_proof implementation at repository commit 0a8d588426680a69e41ece3ce2015af12d829984, source blob 50c405dba5d549578633d4dd3bfd522c913bd22a. The observation boundary is immediately before the writer loop following the complete call_places and precondition checks; actual private loan rows are collected at loans.push(next). Fresh descriptor, predicate encoding, held fact, assume_under result, holder and final publication are collected at their original call sites. The observer does not substitute a model checker or a guessed numeric value for the source transition. The support source is an explicit finite selection of exact imported declarations, not an alternate solver. This is a source-verifier component observation, not a full compiler theorem.

## Concrete source fixtures

Distinct roots:

```vesper
fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }
```

Disjoint fields:

```vesper
struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }
```

The source fixtures produce the same wire arena at ready and final publication, although their source-root and loan-path identities are different. The distinct root source uses x/y with actual raw slots 0/1 and empty paths; the field case uses one product root with actual paths [0]/[1]. Their checked unoptimized IR independently identifies typed scalar initializers and matches source binding spans and the actual call.

The ready arena has 4,096 reserved input variables, 32 gates, and 32 stored wire literal ids; the final arena has 95 gates and 48 stored ids. Each literal carries a variable id and an inversion bit. The old initialized values are preexisting constant wire segments at offsets 16 and 24 (not fresh allocations and not numeric offsets). Renewed segments at offsets 32 and 40 are fresh scalar wires. The reached valuation assigns the actual fresh input variables 9–16 to 42 and 17–24 to 3, and all unspecified inputs false. The actual falsity literal 8194 is false, reach literal 8195 true, selected held facts 8318 and 8380 true, and final assumed literal 8382 true. The unexchanged fresh assignment 3,42 fails both selected facts. The finite arrays and kernel decision procedures are in ObservedReadyArena.lean.

## Replay boundaries

The independent Lean certificate checks actual captured gate operand bounds, each finite gate equation under the chosen valuation, ready-to-final prefixes, reached/held facts, old/new words, and the unexchanged assignment control. Replay with a pinned Lean kernel:

```
lean --trust=0 lean/ObservedReadyArena.lean
```

The source fixtures can be checked and executed with the pinned Vesper CLI. Capture checked unoptimized IR with vesper emit --emit ir --no-opt. A refined-result main can be evaluated and JIT-run but is not a native executable entry on this pin; this is not a source-verifier rejection.

The finite certificate does not prove arbitrary source typing, an arbitrary solver run, universal swap semantics, arbitrary runtime ownership, or the full generated Summary proof. The dependent source-model adapter must separately supply the exact same-phase common Prover/Frame association. Synthetic reduced fixture bookkeeping is not observed in the native compiler. A caller with an incorrect contracted callee can be manually probed after the module itself fails verification: this separate probe is not a successful full-module run. Duplicate mutable root/field refusal is before the ready boundary, not a numeric failure. Decoded-record mutation controls test the trace consumer rather than the source compiler.

The complete native trace and independent unoptimized IR are retained as evidence with exact digests. The observer's complete temporary source reconstruction is given below. It is not a production compiler change. Do not claim the Lean file itself executes the native observer; it kernel-checks the supplied exact observed arrays.

## Reconstruct the native observation

Use the exact pinned repository commit identified above and Vesper bootstrap-4 x86_64 Linux executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`. Work in a separate scratch copy of the `packages` tree, not the checked-in production package. Use ordinary original external package sources and their required data, prelude and system-interface files from that commit. The source observer keeps the complete source_proof.ves function bodies except for the explicit trace hooks below. The original package's lib.ves and unrelated diagnostics are outside this component.

Create sibling scratch packages `packages/vesper-check-diagnostics-ready` and `packages/ready-slice`. Copy the original source_proof.ves into the first package's src directory. The supporting modules are the exact source declarations shown in this document, with only their required imports. All source text is UTF-8 with LF line endings; copy the complete contents of each fenced module block including its trailing LF. The source locks below identify their original repository blobs; omitted unrelated declarations never serve as a stub or alternate implementation.

### Diagnostic component manifest: Loom.toml

```toml
[package]
name = "@vesper/check-diagnostics"
version = "0.1.0"
edition = "2026"
license = "MIT OR Apache-2.0"
# The checked diagnostics only compute: no I/O, clock or network (design §42.3).
capability_ceiling = ["Fail", "Alloc"]

[dependencies]
"@vesper-std/sugar" = { version = "^0.1", path = "../vesper-std/sugar" }
"@vesper/ast" = { version = "^0.1", path = "../vesper-ast" }
"@vesper/check-collect" = { version = "^0.1", path = "../vesper-check-collect" }
"@vesper/check-data" = { version = "^0.1", path = "../vesper-check-data" }
"@vesper/sundance" = { version = "^0.1", path = "../vesper-sundance" }
"@vesper-std/arena" = { version = "^0.1", path = "../vesper-std/arena" }
"@vesper-std/intern" = { version = "^0.1", path = "../vesper-std/intern" }
"@vesper-std/sort" = { version = "^0.1", path = "../vesper-std/sort" }

[lints.vesper.groups]
sugar = "deny"
```

### Diagnostic component entry: src/lib.ves

```vesper
use @vesper/ast::Ast;

pub fn item7_ready_trace(in a: Ast,user_end:u64,inout buffer:ChunkSeq[u64])->u64 {
    self::source_proof::item7_ready_trace(in a,user_end,inout buffer)
}
```

### Exact supporting declarations

#### src/ghost.ves

Original blob `f535c3fed3f2e6b6ebac55d18ea113e45d7fcc6d`; retained declarations: `marked`, `erased`.

```vesper
use @vesper/ast::{
    Ast,
    EX_UNARY,
    expr_at,
};
use self::modes_4axis::{
    ERASED,
    annotation,
    symbol,
};

pub fn marked(in a: Ast, e: u32, in op: Str) -> bool {
    let ex = expr_at(in a, e);
    ex.kind == EX_UNARY && ex.a == symbol(in a, op)
}

pub fn erased(in a: Ast, ty: u32) -> bool {
    (annotation(in a, ty) & ERASED) != 0
}
```

#### src/ghost_purity.ves

Original blob `4bf17134d2c99297cddfd4af7ce41890b63aa877`; retained declarations: `TRY_SET_METHOD`, `pure_signature`, `ghost_result_of_runtime`, `runtime_ghost_call`.

```vesper
use @vesper/ast::{
    Ast,
    EX_CALL,
    EX_NAME,
    GHOST_LET_OPERATOR,
    expr_at,
    list_at,
    list_len,
    none,
};
use @vesper/check-data::types::TyPass;
use self::ghost::{
    erased,
    marked,
};
use self::ghost_transfer::proof_header;
use self::modal_rows::function_row;
use self::unknown_types::{
    fn_node,
    param_node,
};

pub const TRY_SET_METHOD: Str = "try_set";

pub fn pure_signature(in a: Ast, id: u32) -> bool {
    let f = fn_node(in a, id);
    if let Option::Some(row) = a.effects.at(widen_u64(f.effects)) {
        return proof_header(f.body, none(), row.tail, list_len(in a, row.instances));
    }
    proof_header(f.body, none(), none(), 0)
}

pub fn ghost_result_of_runtime(in a: Ast, id: u32) -> bool {
    let f = fn_node(in a, id);
    if f.body == none() || !erased(in a, f.result) {
        return false;
    }
    if !pure_signature(in a, id) {
        return true;
    }
    for j in 0..list_len(in a, f.params) {
        let p = param_node(in a, list_at(in a, f.params, j));
        if (p.pass == TyPass::Inout || p.pass == TyPass::Out) && !erased(in a, p.ty) {
            return true;
        }
    }
    false
}

pub fn runtime_ghost_call(in a: Ast, value: u32) -> bool {
    if !marked(in a, value, GHOST_LET_OPERATOR) {
        return false;
    }
    let call = expr_at(in a, expr_at(in a, value).b);
    if call.kind != EX_CALL {
        return false;
    }
    let target = expr_at(in a, call.a);
    if target.kind != EX_NAME {
        return false;
    }
    let f = function_row(in a.m_items, in a.items.items, in a.fns.items, target.a, none());
    f != none() && ghost_result_of_runtime(in a, f)
}
```

#### src/linear.ves

Original blob `2ba9b1f9144c597a3232af0b1a8a93d1dd8165be`; retained declarations: `SEQ_PUSH`, `SEQ_TRY_GET`, `SEQ_LEN`, `SEQ_NEW`, `SEQ_WITH_CAPACITY`.

```vesper


pub const SEQ_PUSH: Str = "push";

pub const SEQ_TRY_GET: Str = "try_get";

pub const SEQ_LEN: Str = "len";

pub const SEQ_NEW: Str = "ChunkSeq::new";

pub const SEQ_WITH_CAPACITY: Str = "ChunkSeq::with_capacity";
```

#### src/atomics.ves

Original blob `3e8d8715000c0f07e071b3d00f7849b8af98ac6e`; retained declarations: `ALLOC_EFFECT_NAME`.

```vesper


pub const ALLOC_EFFECT_NAME: Str = "Alloc";
```

#### src/fission.ves

Original blob `0afd72352eff590c1ea9f5e261009b5c96b38709`; retained declarations: `FAIL_EFFECT`.

```vesper


pub const FAIL_EFFECT: Str = "Fail";
```

#### src/modal_builtins.ves

Original blob `7635ac7f8a8a3a69203d295732e902590cc51cdc`; retained declarations: `RESIZE`.

```vesper


pub const RESIZE: Str = "resize";
```

#### src/modes_4axis.ves

Original blob `680d8d4ee612dcb7bd5d51138038427b2b7cf304`; retained declarations: `SEQUENCE_NAME`, `ERASED`, `symbol`, `mask`, `wrapper`, `annotation`.

```vesper
use @vesper/ast::{
    Ast,
    GHOST_MEASURE_TYPE_NAME,
    GHOST_TYPE_NAME,
    MODE_SPEC_TYPE_NAME,
    TYPE_NAMED,
    list_at,
    lit_at,
    none,
    type_at,
};
use self::modal_transfer::{
    Wrapper,
    type_wrapper,
};

pub const SEQUENCE_NAME: Str = "ChunkSeq";

pub const ERASED: u64 = 1024;

pub fn symbol(in a: Ast, in text: Str) -> u32 {
    match a.names.lookup(in text) {
        Option::Some(s) => s.id(),
        Option::None => none(),
    }
}

pub fn mask(in a: Ast, t: u32) -> u64 {
    lit_at(in a, type_at(in a, t).a).bits
}

fn wrapper(in a: Ast, kind: u8, name: u32) -> Wrapper {
    if kind != TYPE_NAMED {
        return Wrapper::Plain;
    }
    type_wrapper(
        name,
        symbol(in a, MODE_SPEC_TYPE_NAME),
        symbol(in a, GHOST_TYPE_NAME),
        symbol(in a, GHOST_MEASURE_TYPE_NAME),
    )
}

pub fn annotation(in a: Ast, t: u32) -> u64 {
    let ty = type_at(in a, t);
    match wrapper(in a, ty.kind, ty.a) {
        Wrapper::Plain => 0,
        Wrapper::Modes =>
            mask(in a, list_at(in a, ty.b, 1)) | annotation(in a, list_at(in a, ty.b, 0)),
        Wrapper::Ghost => annotation(in a, list_at(in a, ty.b, 0)) | ERASED,
    }
}
```

#### src/out_dest.ves

Original blob `8d3c4b2aa56726fdca551e973acfadc369bac64c`; retained declarations: `RAISE`, `NEVER_TYPE`.

```vesper


pub const RAISE: Str = "Fail::raise";

pub const NEVER_TYPE: Str = "Never";
```

#### src/pact_ast.ves

Original blob `856af2a09970f2e0a62dd82ece75c63847d8d397`; retained declarations: `NO_BUILTINS`.

```vesper


pub const NO_BUILTINS: u64 = 18446744073709551615;
```

#### src/source_contracts.ves

Original blob `a99ec19764a78386f7e7873bdd01b7460d2ec433`; retained declarations: `Decision`, `named`, `base`, `before`, `after`, `storage`.

```vesper
use @vesper/ast::{
    Ast,
    EX_UNARY,
    ExprNode,
    OUT_STORAGE,
    ParamNode,
    STRONG_UPDATE_TYPE_NAME,
    SUBSET_REFINEMENT_TYPE_NAME,
    list_at,
    type_at,
    type_name,
};

pub copy enum Decision {
    ContractVerified,
    ContractUnsupported,
    MissingOutput(ParamNode),
    RepeatedOutput(u32, u32),
    ReadOutput(u32, u32),
    CapturedOutput(u32, u32, u32, u32),
    InvalidTransition(ParamNode),
    FailedProof(u32, u32, u32),
    // Neither proved nor refuted. The flag: a counterexample was found, over
    // a summarised state that need not be a run of the program. Without it the
    // solver reached a work limit.
    UnprovedRefinement(u32, u32, u32, bool),
}

pub fn named(in a: Ast, name: u32, in spelling: Str) -> bool {
    match a.names.lookup(in spelling) {
        Option::Some(s) => s.id() == name,
        Option::None => false,
    }
}

pub fn base(in a: Ast, ty: u32) -> u32 {
    if named(in a, type_name(in a, ty), in SUBSET_REFINEMENT_TYPE_NAME) {
        list_at(in a, type_at(in a, ty).b, 0)
    } else {
        ty
    }
}

pub fn before(in a: Ast, ty: u32) -> u32 {
    if named(in a, type_name(in a, ty), in STRONG_UPDATE_TYPE_NAME) {
        list_at(in a, type_at(in a, ty).b, 0)
    } else {
        ty
    }
}

pub fn after(in a: Ast, ty: u32) -> u32 {
    if before(in a, ty) != ty {
        list_at(in a, type_at(in a, ty).b, 1)
    } else {
        ty
    }
}

pub fn storage(in a: Ast, e: ExprNode) -> bool {
    e.kind == EX_UNARY && named(in a, e.a, in OUT_STORAGE)
}
```

#### src/update_transfer.ves

Original blob `76a7fd8b30266b80d4fdf332c0256f7ad0824f51`; retained declarations: `update_competes`, `update_shared_prefix`, `update_same_version`.

```vesper


pub fn update_competes(left: u64, right: u64, left_writes: bool, right_writes: bool) -> bool {
    left == right && (left_writes || right_writes)
}

pub fn update_shared_prefix(overlap: bool, left: u64, right: u64) -> bool {
    overlap && left == right
}

pub fn update_same_version(
    old_kind: u64,
    old_width: u64,
    old_at: u64,
    new_kind: u64,
    new_width: u64,
    new_at: u64,
) -> bool {
    old_kind == new_kind && old_width == new_width && old_at == new_at
}
```

#### src/ghost_transfer.ves

Original blob `350a166176579230b1d7478c362f6710982749d4`; retained declarations: `proof_header`.

```vesper


pub fn proof_header(body: u32, absent: u32, tail: u32, effects: u64) -> bool {
    body != absent && tail == absent && effects == 0
}
```

#### src/modal_rows.ves

Original blob `b7ca8f1279627ee2d0865e1236348b0ce23b2951`; retained declarations: `top_level_entry`, `TableCursor`, `item_probe`, `item_scan`, `function_row`.

```vesper
use @vesper/ast::{
    FnNode,
    ItemNode,
};
use self::modal_transfer::ITEM_FUNCTION;

pub fn top_level_entry(
    in order: ChunkSeq[u32],
    in items: ChunkSeq[ItemNode],
    in functions: ChunkSeq[FnNode],
    at: u64,
    key: u32,
    absent: u32,
) -> u32 {
    match order.try_get(at) {
        Some(id) => match items.try_get(widen_u64(id)) {
            Some(item) => if item.kind == ITEM_FUNCTION {
                let index = item.node;
                match functions.try_get(widen_u64(index)) {
                    Some(row) => if row.name == key { index } else { absent },
                    None => absent,
                }
            } else {
                absent
            },
            None => absent,
        },
        None => absent,
    }
}

copy struct TableCursor {
    position: u64,
}

fn item_probe(
    in order: ChunkSeq[u32],
    in items: ChunkSeq[ItemNode],
    in functions: ChunkSeq[FnNode],
    key: u32,
    absent: u32,
    cursor: TableCursor,
) -> Option[TableCursor] {
    if top_level_entry(in order, in items, in functions, cursor.position, key, absent) != absent {
        Option::None
    } else {
        Some(TableCursor { position: cursor.position +% 1 })
    }
}

fn item_scan(
    in order: ChunkSeq[u32],
    in items: ChunkSeq[ItemNode],
    in functions: ChunkSeq[FnNode],
    key: u32,
    absent: u32,
    remaining: u64,
    cursor: TableCursor,
) -> TableCursor {
    if remaining == 0 {
        cursor
    } else {
        match item_probe(in order, in items, in functions, key, absent, cursor) {
            Option::Some(next) =>
                item_scan(in order, in items, in functions, key, absent, remaining -% 1, next),
            Option::None => cursor,
        }
    }
}

pub fn function_row(
    in order: ChunkSeq[u32],
    in items: ChunkSeq[ItemNode],
    in functions: ChunkSeq[FnNode],
    key: u32,
    absent: u32,
) -> u32 {
    let start = TableCursor { position: 0 };
    let i = item_scan(in order, in items, in functions, key, absent, order.len(), start).position;
    top_level_entry(in order, in items, in functions, i, key, absent)
}
```

#### src/unknown_types.ves

Original blob `8f22cb353dfdeea0f209c0b84c25ca88d8fceb6c`; retained declarations: `fn_node`, `param_node`.

```vesper
use @vesper-std/arena::idx_from_raw;
use @vesper/ast::{
    Ast,
    FnNode,
    ParamNode,
    none,
};

pub fn fn_node(in a: Ast, i: u32) -> FnNode {
    a.fns.get_or(
        idx_from_raw[FnNode](i),
        FnNode {
            name: none(),
            fip: false,
            generics: none(),
            params: none(),
            result: none(),
            effects: none(),
            body: none(),
            start: 0,
            end: 0,
        },
    )
}

pub fn param_node(in a: Ast, i: u32) -> ParamNode {
    a.params.get_or(
        idx_from_raw[ParamNode](i),
        ParamNode {
            name: none(),
            pass: 0,
            projections: 0,
            projection_passes: 0,
            ty: none(),
            start: 0,
            end: 0,
        },
    )
}
```

#### src/modal_transfer.ves

Original blob `460640aa6be2fdf8d29e198ea75ea5faa025116c`; retained declarations: `Wrapper`, `type_wrapper`, `ITEM_FUNCTION`.

```vesper


pub copy enum Wrapper {
    Plain,
    Modes,
    Ghost,
}

pub fn type_wrapper(name: u32, modes: u32, ghost: u32, measure: u32) -> Wrapper {
    if name == modes {
        Wrapper::Modes
    } else if name == ghost || name == measure {
        Wrapper::Ghost
    } else {
        Wrapper::Plain
    }
}

pub const ITEM_FUNCTION: u8 = 2;
```

### Exact source_proof observation hooks

Apply these replacements in order to the unmodified original source_proof.ves. Match the complete original block (with its original indentation), replacing it with the following block. Replacement blocks do not have an implied extra trailing LF. All but the three explicitly scoped anchors occur once in the source. Within a named function, use the unique matching anchor in that function, not a matching statement elsewhere. The appended helper uses `buffer` rather than the reserved `out` identifier. Keep the other source byte-for-byte unchanged.

#### 1. observer-only field

Original:

```vesper
struct Prover {
    loan_path: ChunkSeq[u64],
```

Replacement:

```vesper
struct Prover {
    item7_trace: ChunkSeq[u64],
    loan_path: ChunkSeq[u64],
```

#### 2. only Prover ctor

Original:

```vesper
let mut p = Prover {
        loan_path: ChunkSeq::new[u64](),
```

Replacement:

```vesper
let mut p = Prover {
        item7_trace: ChunkSeq::new[u64](),
        loan_path: ChunkSeq::new[u64](),
```

#### 3. actual admitted private row

Original:

```vesper
        loans.push(next);
```

Replacement:

```vesper
        loans.push(next);
        item7_loan(in a,inout p,i,arg,root,in steps,next,old.try_get(i).unwrap_or(Local{name:none(),val:unknown()}).val,value);
```

#### 4. actual encoded/held fact before assume

Original:

```vesper
    if !assume_under(inout p.ctx, reach, fact) {
```

Replacement:

```vesper
    let item7_before_assumed = p.ctx.assumed;
    item7_assumption(inout p,20,reach,in pred,value,in old,in goal,fact,item7_before_assumed);
    if !assume_under(inout p.ctx, reach, fact) {
```

#### 5. actual assume success

Within `fn assume_pred(` only.

Original:

```vesper
    }
    true
}
```

Replacement:

```vesper
    }
    item7_assumption(inout p,21,reach,in pred,value,in old,in goal,fact,item7_before_assumed);
    true
}
```

#### 6. initial prep phase

Original:

```vesper
    let mut writes = false;
```

Replacement:

```vesper
    let mut writes = false;
    item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,1,U64_ALL_ONES,unknown(),unknown(),unknown());
```

#### 7. actual ordinary prep row complete

Original:

```vesper
        let _ = moved.try_set(i, pm.pass == TyPass::Inout);
```

Replacement:

```vesper
        let _ = moved.try_set(i, pm.pass == TyPass::Inout);
        item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,2,i,unknown(),unknown(),unknown());
```

#### 8. pre approval after recheck

Original:

```vesper
    if writes
        && !call_places(
```

Replacement:

```vesper
    item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,3,U64_ALL_ONES,unknown(),unknown(),unknown());
    if writes
        && !call_places(
```

#### 9. actual approval/rejection

Original:

```vesper
    {
        return unknown();
    }
    // Every precondition sees the same snapshot of the arguments.
```

Replacement:

```vesper
    {
        item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,40,U64_ALL_ONES,unknown(),unknown(),unknown());
        return unknown();
    }
    item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,4,U64_ALL_ONES,unknown(),unknown(),unknown());
    // Every precondition sees the same snapshot of the arguments.
```

#### 10. real READY immediately after precheck and before publication loop

Original:

```vesper
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        if erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out) {
```

Replacement:

```vesper
    item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,5,U64_ALL_ONES,unknown(),unknown(),unknown());
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        if erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out) {
```

#### 11. actual fresh descriptor and fields assumptions

Within `fn apply_function(` only.

Original:

```vesper
        let post = pred_of(in a, after(in a, pm.ty));
```

Replacement:

```vesper
        item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,6,i,renewed,unknown(),unknown());
        let post = pred_of(in a, after(in a, pm.ty));
```

#### 12. actual selected post assumed

Original:

```vesper
        // A field handed out as `inout` or `out` must come back satisfying
```

Replacement:

```vesper
        item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,7,i,renewed,unknown(),unknown());
        // A field handed out as `inout` or `out` must come back satisfying
```

#### 13. actual writeback completion

Original:

```vesper
        if post_slot(in p, index) {
            p.dirty = true;
        }
    }
    // A callee holding a shared view can change the cells behind it.
```

Replacement:

```vesper
        if post_slot(in p, index) {
            p.dirty = true;
        }
        item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,8,i,holder.val,renewed,whole);
    }
    // A callee holding a shared view can change the cells behind it.
```

#### 14. actual summary before result

Original:

```vesper
    if unit_type(in a, f.result) || erased(in a, f.result) {
```

Replacement:

```vesper
    item7_phase(in a,inout p,in fr,e,f,in params,in passed,in old,in moved,9,U64_ALL_ONES,unknown(),unknown(),unknown());
    if unit_type(in a, f.result) || erased(in a, f.result) {
```

#### 15. observed actual verifier wrapper

Original:

```vesper
fn verify_function(
    in a: Ast,
    f: FnNode,
    builtin_from: u64,
    user_end: u64,
    inout proofs: ChunkSeq[ArithmeticProof],
) -> Decision {
```

Replacement:

```vesper
fn item7_verify_observed(
    in a: Ast,
    f: FnNode,
    builtin_from: u64,
    user_end: u64,
    inout proofs: ChunkSeq[ArithmeticProof],
    inout item7_output: ChunkSeq[u64],
) -> Decision {
```

#### 16. initial real pass

Original:

```vesper
verify_pass(in a, f, builtin_from, user_end, inout proofs, inout pass)
```

Replacement:

```vesper
verify_pass(in a, f, builtin_from, user_end, inout proofs, inout pass,inout item7_output)
```

#### 17. real fallback pass

Original:

```vesper
verify_pass(in a, f, builtin_from, user_end, inout discarded, inout pass)
```

Replacement:

```vesper
verify_pass(in a, f, builtin_from, user_end, inout discarded, inout pass,inout item7_output)
```

#### 18. trace output only

Within `fn verify_pass(` only.

Original:

```vesper
    inout pass: ProofPass,
) -> Decision {
```

Replacement:

```vesper
    inout pass: ProofPass,
    inout item7_output: ChunkSeq[u64],
) -> Decision {
```

#### 19. retain actual trace even if body declined

Original:

```vesper
    let value = evaluate(in a, inout p, inout fr, in entry, f.body, result_shape, 0);
    if p.failure.is_some()
```

Replacement:

```vesper
    let value = evaluate(in a, inout p, inout fr, in entry, f.body, result_shape, 0);
    item7_output.extend(in p.item7_trace.as_slice());
    if p.failure.is_some()
```

Insert this wrapper immediately before the renamed `item7_verify_observed` definition. Keep its two terminating LFs, one for the final brace line and one for the blank line.

```vesper
fn verify_function(
    in a: Ast,
    f: FnNode,
    builtin_from: u64,
    user_end: u64,
    inout proofs: ChunkSeq[ArithmeticProof],
) -> Decision {
    let mut observer_discard=ChunkSeq::new[u64]();
    item7_verify_observed(in a,f,builtin_from,user_end,inout proofs,inout observer_discard)
}

```

Append the following observer code at the end of source_proof.ves, including its initial and final LF. The resulting complete scratch source has SHA-256 `55b2287b68260e918afaf8aa81b94bc92d7522221c03e9ebb0370ffe198a5285`. The observer queries source facts, serializes them into the trace buffer, and returns only the original verifier decision; it never changes an approval or publishes a substitute value.

```vesper

// item7 scratch-only observation helpers. No proof state is changed
// except the added trace buffer. A missing read is recorded explicitly;
// the native observer's output cannot decide the original source pass.
fn item7_b(v:bool)->u64 { if v {1} else {0} }
fn item7_val(inout buffer:ChunkSeq[u64],v:Val){
    buffer.push(v.kind);buffer.push(v.width);buffer.push(v.at);
}
fn item7_words(inout buffer:ChunkSeq[u64],in values:Slice[u64]){
    buffer.push(values.len());
    for i in 0..values.len(){buffer.push(values.try_get(i).unwrap_or(U64_ALL_ONES));}
}
fn item7_locals(inout buffer:ChunkSeq[u64],in values:Slice[Local]){
    buffer.push(values.len());
    for i in 0..values.len(){
        let v=values.try_get(i).unwrap_or(Local{name:none(),val:unknown()});
        buffer.push(widen_u64(v.name));item7_val(inout buffer,v.val);
    }
}
fn item7_pred(inout buffer:ChunkSeq[u64],p:Pred){
    buffer.push(p.state);buffer.push(widen_u64(p.binder));buffer.push(widen_u64(p.expr));
    buffer.push(p.shape.kind);buffer.push(p.shape.width);buffer.push(widen_u64(p.ty));
}
fn item7_term(inout buffer:ChunkSeq[u64],in p:Prover,v:Val){
    match term_of(in p,v) {
        Option::Some(t)=>{buffer.push(1);buffer.push(t.kind);buffer.push(t.defined);item7_words(inout buffer,in t.bits.as_slice());},
        Option::None=>{buffer.push(0);},
    }
}
fn item7_pool(inout buffer:ChunkSeq[u64],in p:Prover){
    buffer.push(widen_u64(p.start));buffer.push(widen_u64(p.end));
    buffer.push(p.fuel);buffer.push(p.proofs);buffer.push(widen_u64(p.while_proof));buffer.push(p.unrolled);
    buffer.push(item7_b(p.declined));buffer.push(item7_b(p.quiet));buffer.push(item7_b(p.approximate));
    buffer.push(item7_b(p.dirty));buffer.push(item7_b(p.failure.is_some()));
    buffer.push(p.ctx.g.inputs);buffer.push(p.ctx.next);buffer.push(p.ctx.falsity);buffer.push(p.ctx.assumed);
    buffer.push(item7_b(p.ctx.products));buffer.push(p.ctx.g.operations.len());
    // Literal ids, NOT numeric values. Gate rows are the actual AIG
    // conjunction operands; operations count is not an operation replay.
    item7_words(inout buffer,in p.ctx.g.left.as_slice());
    item7_words(inout buffer,in p.ctx.g.right.as_slice());
    item7_words(inout buffer,in p.wires.as_slice());
    item7_words(inout buffer,in p.loan_path.as_slice());
    buffer.push(p.kids.len());
    for i in 0..p.kids.len(){item7_val(inout buffer,p.kids.try_get(i).unwrap_or(unknown()));}
    buffer.push(p.labels.len());
    for i in 0..p.labels.len(){buffer.push(widen_u64(p.labels.try_get(i).unwrap_or(none())));}
    buffer.push(p.pending_kids.len());
    for i in 0..p.pending_kids.len(){item7_val(inout buffer,p.pending_kids.try_get(i).unwrap_or(unknown()));}
    buffer.push(p.pending_labels.len());
    for i in 0..p.pending_labels.len(){buffer.push(widen_u64(p.pending_labels.try_get(i).unwrap_or(none())));}
    buffer.push(p.wide_lits.len());
    for i in 0..p.wide_lits.len(){
        let v=p.wide_lits.try_get(i).unwrap_or(WideLit{lo:U64_ALL_ONES,hi:U64_ALL_ONES});
        buffer.push(v.lo);buffer.push(v.hi);
    }
    buffer.push(p.owned.len());
    for i in 0..p.owned.len(){
        let o=p.owned.try_get(i).unwrap_or(OwnedLocal{name:none(),index:U64_ALL_ONES});
        buffer.push(widen_u64(o.name));buffer.push(o.index);
    }
    buffer.push(p.result.kind);buffer.push(p.result.width);buffer.push(widen_u64(p.result_ty));
    item7_pred(inout buffer,p.result_pred);
    buffer.push(p.posts.len());
    for i in 0..p.posts.len(){
        let o=p.posts.try_get(i).unwrap_or(Post{name:none(),slot:U64_ALL_ONES,pred:p.result_pred});
        buffer.push(widen_u64(o.name));buffer.push(o.slot);item7_pred(inout buffer,o.pred);
    }
}
fn item7_spelling(in a:Ast,sym:u32,inout buffer:ChunkSeq[u64]){
    let mut text=String::new();
    let ok=a.names.resolve_into(@vesper-std/intern::symbol_from_id(sym),inout text);
    buffer.push(item7_b(ok));buffer.push(widen_u64(sym));
    let bytes=text.as_bytes();
    buffer.push(bytes.len());
    for i in 0..bytes.len(){buffer.push(widen_u64(bytes.try_get(i).unwrap_or(0)));}
}
// Actual source binding metadata. An inferred annotation remains none;
// do not use the symbolic descriptor to guess a checked type.
fn item7_binding(in a:Ast,in p:Prover,name:u32,inout buffer:ChunkSeq[u64]){
    let mut bind=none();let mut stmt=none();let mut count:u64=0;
    let mut begin:u32=0;let mut end:u32=0;
    for i in 0..a.pats.len(){
        let pat=pat_at(in a,wrapping_u32(i));
        if pat.kind==PAT_BIND && pat.a==name && pat.start>=p.start && pat.end<=p.end {
            count=count+%1;bind=wrapping_u32(i);begin=pat.start;end=pat.end;
        }
    }
    for i in 0..a.stmts.len(){
        if let Option::Some(st)=a.stmts.get(idx_from_raw[StmtNode](wrapping_u32(i))){
            if st.kind==STMT_LET && st.pat==bind && bind!=none(){stmt=wrapping_u32(i);}
        }
    }
    buffer.push(count);buffer.push(widen_u64(bind));buffer.push(widen_u64(stmt));
    buffer.push(widen_u64(begin));buffer.push(widen_u64(end));
    match local_binding(in a,name,p.start,p.end){
        Option::Some(b)=>{
            buffer.push(1);buffer.push(widen_u64(b.ty));buffer.push(widen_u64(b.value));
            item7_type(in a,b.ty,0,inout buffer);
        },
        Option::None=>buffer.push(0),
    }
}
// Scope: ordinary unsigned scalars and direct ordinary named product
// declarations only. Refusal is observer metadata refusal, never a
// decision used by the source verifier.
fn item7_type(in a:Ast,written:u32,depth:u64,inout buffer:ChunkSeq[u64]){
    buffer.push(widen_u64(written));
    if written==none() || depth>=PRODUCT_DEPTH {buffer.push(0);return;}
    let plain=base(in a,resolve(in a,written));
    let node=type_at(in a,plain);
    let sh=type_shape(in a,written);
    buffer.push(1);buffer.push(widen_u64(plain));buffer.push(widen_u64(node.kind));
    buffer.push(widen_u64(node.a));buffer.push(widen_u64(node.b));buffer.push(widen_u64(node.c));buffer.push(widen_u64(node.d));
    item7_spelling(in a,node.a,inout buffer);buffer.push(sh.kind);buffer.push(sh.width);
    if node.kind!=TYPE_NAMED || list_len(in a,node.b)!=0 {buffer.push(0);return;}
    if sh.kind==KIND_UNSIGNED && sh.width>0 && sh.width<=64 {buffer.push(1);return;}
    if sh.kind!=V_PRODUCT || cell_type(in a,plain) || box_type(in a,plain){buffer.push(0);return;}
    let Option::Some(ad)=find_struct(in a,node.a) else {buffer.push(0);return;};
    let Option::Some(v)=struct_variant(in a,ad) else {buffer.push(0);return;};
    if ad.tiled || !v.named || ad.mode!=1 {buffer.push(0);return;}
    let count=element_count(in a,plain);
    buffer.push(2);buffer.push(count);
    for i in 0..count{
        let field=field_at(in a,v,i);
        buffer.push(widen_u64(element_label(in a,plain,i)));
        buffer.push(widen_u64(field.modality));buffer.push(widen_u64(field.temperature));
        item7_type(in a,element_type(in a,plain,i),depth+%1,inout buffer);
    }
}
fn item7_frame(in a:Ast,in p:Prover,in fr:Frame,inout buffer:ChunkSeq[u64]){
    buffer.push(fr.reach);buffer.push(fr.locals.len());
    for i in 0..fr.locals.len(){
        let l=fr.locals.try_get(i).unwrap_or(Local{name:none(),val:unknown()});
        buffer.push(i);item7_spelling(in a,l.name,inout buffer);item7_val(inout buffer,l.val);
        item7_term(inout buffer,in p,l.val);item7_binding(in a,in p,l.name,inout buffer);
    }
}
fn item7_arg(in a:Ast,in p:Prover,in fr:Frame,arg:ArgNode,inout buffer:ChunkSeq[u64]){
    buffer.push(widen_u64(arg.pass));buffer.push(item7_b(arg.explicit));
    buffer.push(widen_u64(arg.expr));buffer.push(widen_u64(arg.projections));
    let mut steps=ChunkSeq::new[Step]();
    let root=place_root(in a,arg.expr,inout steps);
    item7_spelling(in a,root,inout buffer);
    let slot=lookup(in fr.locals.as_slice(),root);buffer.push(slot);
    let mut value=fr.locals.try_get(slot).unwrap_or(Local{name:none(),val:unknown()}).val;
    item7_val(inout buffer,value);buffer.push(steps.len());
    for i in 0..steps.len(){
        let st=steps.try_get(i).unwrap_or(Step{label:none(),index:U64_ALL_ONES});
        buffer.push(widen_u64(st.label));buffer.push(st.index);
        let ordinal=kid_index(in p,value,st);buffer.push(ordinal);
        value=kid(in p,value,ordinal);item7_val(inout buffer,value);
    }
    item7_val(inout buffer,value);item7_term(inout buffer,in p,value);
}
fn item7_record(inout p:Prover,tag:u64,in body:Slice[u64]){
    p.item7_trace.push(tag);p.item7_trace.push(body.len());p.item7_trace.extend(in body);
}
fn item7_phase(in a:Ast,inout p:Prover,in fr:Frame,e:ExprNode,f:FnNode,
    in params:ChunkSeq[ParamNode],in passed:ChunkSeq[ArgNode],in old:ChunkSeq[Local],
    in moved:ChunkSeq[bool],tag:u64,index:u64,extra0:Val,extra1:Val,extra2:Val){
    let mut body=ChunkSeq::new[u64]();
    body.push(index);body.push(widen_u64(e.start));body.push(widen_u64(e.end));
    body.push(widen_u64(e.a));body.push(widen_u64(e.b));body.push(widen_u64(e.c));
    item7_spelling(in a,f.name,inout body);body.push(widen_u64(f.start));body.push(widen_u64(f.end));
    item7_val(inout body,extra0);item7_val(inout body,extra1);item7_val(inout body,extra2);
    item7_pool(inout body,in p);item7_frame(in a,in p,in fr,inout body);
    item7_locals(inout body,in old.as_slice());
    body.push(moved.len());
    for i in 0..moved.len(){body.push(item7_b(moved.try_get(i).unwrap_or(false)));}
    body.push(params.len());
    for i in 0..params.len(){
        let Option::Some(pm)=params.try_get(i) else {continue;};
        body.push(i);body.push(widen_u64(list_at(in a,f.params,i)));
        item7_spelling(in a,pm.name,inout body);body.push(widen_u64(pm.pass));
        body.push(widen_u64(pm.ty));body.push(widen_u64(pm.projections));
        body.push(widen_u64(pm.projection_passes));body.push(widen_u64(pm.start));body.push(widen_u64(pm.end));
        body.push(widen_u64(before(in a,pm.ty)));body.push(widen_u64(after(in a,pm.ty)));
        item7_pred(inout body,pred_of(in a,before(in a,pm.ty)));
        item7_pred(inout body,pred_of(in a,after(in a,pm.ty)));
    }
    body.push(passed.len());
    for i in 0..passed.len(){
        let Option::Some(arg)=passed.try_get(i) else {continue;};
        item7_arg(in a,in p,in fr,arg,inout body);
    }
    item7_record(inout p,tag,in body.as_slice());
}
fn item7_loan(in a:Ast,inout p:Prover,index:u64,arg:ArgNode,root:u32,
    in steps:ChunkSeq[Step],next:ContractLoan,saved:Val,current:Val){
    let mut body=ChunkSeq::new[u64]();
    body.push(widen_u64(p.start));body.push(widen_u64(p.end));
    body.push(index);body.push(widen_u64(arg.expr));item7_spelling(in a,root,inout body);
    body.push(next.slot);body.push(next.first);body.push(next.count);body.push(item7_b(next.writes));
    item7_val(inout body,saved);item7_val(inout body,current);
    body.push(steps.len());
    for i in 0..steps.len(){
        let st=steps.try_get(i).unwrap_or(Step{label:none(),index:U64_ALL_ONES});
        body.push(widen_u64(st.label));body.push(st.index);
    }
    item7_words(inout body,in p.loan_path.as_slice());
    item7_record(inout p,10,in body.as_slice());
}
fn item7_assumption(inout p:Prover,tag:u64,reach:u64,in pred:Pred,value:Val,
    in old:ChunkSeq[Local],in goal:Term,fact:u64,before_assumed:u64){
    let mut body=ChunkSeq::new[u64]();
    body.push(reach);item7_pred(inout body,pred);item7_val(inout body,value);
    item7_locals(inout body,in old.as_slice());
    body.push(goal.kind);body.push(goal.defined);item7_words(inout body,in goal.bits.as_slice());
    body.push(fact);body.push(before_assumed);body.push(p.ctx.assumed);
    item7_pool(inout body,in p);
    item7_record(inout p,tag,in body.as_slice());
}

fn item7_decision(d:Decision)->u64 {
    match d {
        Decision::ContractVerified=>1,
        Decision::ContractUnsupported=>2,
        Decision::FailedProof(_,_,_)=>3,
        Decision::UnprovedRefinement(_,_,_,_)=>4,
        _=>5,
    }
}
// Full module status plus actual selected main verification. A rejected
// module may stop before main; the additional main probe is labeled
// separately, never claimed to be a traversal already performed.
pub fn item7_ready_trace(in a:Ast,user_end:u64,inout buffer:ChunkSeq[u64])->u64{
    let module=prove_module(in a,NO_BUILTINS,user_end);
    buffer.push(item7_decision(module));
    let injected=builtin_flags(in a,NO_BUILTINS,user_end);
    let contracts=contracts_of(in a);
    let relevant=stepped_functions(in a,in contracts,in injected.as_slice());
    let mut selected:u64=U64_ALL_ONES;let mut count:u64=0;
    for i in 0..a.fns.len(){
        if let Option::Some(f)=a.fns.at(i){
            if named(in a,f.name,in "main"){selected=i;count=count+%1;}
        }
    }
    buffer.push(count);buffer.push(selected);
    if count!=1 {return 0;}
    let Option::Some(f)=a.fns.at(selected) else {return 0;};
    buffer.push(item7_b(relevant.try_get(selected).unwrap_or(false)));
    buffer.push(widen_u64(f.name));buffer.push(widen_u64(f.start));buffer.push(widen_u64(f.end));
    let mut proofs=ChunkSeq::new[ArithmeticProof]();
    let mut trace=ChunkSeq::new[u64]();
    let answer=item7_verify_observed(in a,f,NO_BUILTINS,user_end,inout proofs,inout trace);
    buffer.push(item7_decision(answer));item7_words(inout buffer,in trace.as_slice());1
}
```

### Native harness manifest: packages/ready-slice/Loom.toml

```toml
[package]
name = "@local/item7-ready-observer"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail","Alloc","Ffi[StdFs]"]

[dependencies]
"@vesper/ast" = { version = "^0.1", path = "../vesper-ast" }
"@vesper/check-diagnostics" = { version = "^0.1", path = "../vesper-check-diagnostics-ready" }
"@vesper-std/fs" = { version = "^0.1", path = "../vesper-std/fs" }
```

### Native harness source: packages/ready-slice/src/main.ves

```vesper
use @vesper/ast::lower::lower_source;
use @vesper/check-diagnostics::item7_ready_trace;
use @vesper-std/fs::{IoError,write_stdout};
const MAGIC:u64=73819044218;
fn item7_out_word(inout bytes:ChunkSeq[u8],x:u64){
    for i in 0..8{bytes.push(wrapping_u8(wrapping_shr_u64(x,wrapping_u32(i*%8))));}
}
fn item7_case(in source:Str,id:u64,inout rows:ChunkSeq[u64]){
    let parsed=lower_source(in source);
    let mut trace=ChunkSeq::new[u64]();
    let clean=parsed.p.d.code.is_empty();
    let recorded=if clean {item7_ready_trace(in parsed.ast,source.len(),inout trace)} else {0};
    rows.push(id);rows.push(source.len());rows.push(if clean{1}else{0});rows.push(recorded);
    rows.push(trace.len());rows.extend(in trace.as_slice());
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",0,inout rows);
    item7_case(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",1,inout rows);
    item7_case(in "fn swap(inout left: u64 ~> { result: u64 | result == right }, inout right: u64 ~> { result: u64 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u64; let mut y=42u64; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",2,inout rows);
    item7_case(in "type Byte = u8; fn swap(inout left: Byte ~> { result: u8 | result == right }, inout right: Byte ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",3,inout rows);
    item7_case(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }",10,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",11,inout rows);
    item7_case(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; swap(inout x, inout x); x }",12,inout rows);
    item7_case(in "fn swap(inout left: u8 ~> { result: u8 | result == left }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }",13,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.a); p.a }",14,inout rows);
    let mut bytes=ChunkSeq::new[u8]();
    item7_out_word(inout bytes,MAGIC);item7_out_word(inout bytes,1);
    item7_out_word(inout bytes,rows.len());
    for i in 0..rows.len(){item7_out_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    handle Fail[IoError] in {write_stdout(in bytes.as_slice());42}
       with {return v=>v,raise(e,_)=>98,}
}
```


#### Exact scratch and fixture locks

The original diagnostic entry and manifest blobs at the locked commit are `20ee9d1dd3aa5c59ca4aab5cf52925cf53232bea` and `1f143891fefd7f53e78485fcf01fb154dbb4506d`. The scratch files above have these SHA-256 digests:

| Scratch path | SHA-256 |
| --- | --- |
| vesper-check-diagnostics-ready/Loom.toml | `6d2732942031fd333c82abf96c51e790ad0fabc62e1f0d26e2bb16776226e09b` |
| vesper-check-diagnostics-ready/src/lib.ves | `139dc924aa5e1ffa1407605a89b95c988f1936a3d2921f2d2edf5413c4725233` |
| vesper-check-diagnostics-ready/src/source_proof.ves | `55b2287b68260e918afaf8aa81b94bc92d7522221c03e9ebb0370ffe198a5285` |
| ready-slice/Loom.toml | `0733063171355e233e37c95e2d7a8192dec611aad34c32c041d745dee59d852b` |
| ready-slice/src/main.ves | `5d2df7d9aa8aa72ef5c7540fef5e0d877d8772cc7328f2c970cc882225c0c05c` |

The fixture strings inside the harness contain no trailing LF. Their exact SHA-256 digests are:

| Fixture id | SHA-256 |
| --- | --- |
| 0 | `5b58eefebb5a4822b383769843b3d3cf218a927f0150f3d72c1b13676cd02ffb` |
| 1 | `ff0440a751d20ca648d6ad0d5c3b155345dfe0e5310911176438d36a97341a22` |
| 2 | `544985fa8f2c10f039efe684136407e11cb4fd225162283e154f073da2d30f62` |
| 3 | `1c25d133a690a8412a2fdc437311ba51e01e91ba7d2f630c51fe928166379589` |
| 10 | `ca45e7f6e681b1f851c31854b1fa8da2aa6117059dc4d93ca705866a51ad247b` |
| 11 | `a170863e41805274b9a67823b7928aa0a2fa50fa4cbdc18b1441075aa604a4ee` |
| 12 | `16e567845bfd1cc4bd9eb983bcab4db87b6ab9150eb564dfdf9a59444f206491` |
| 13 | `39be46dca996972d6a10d860517c0cd1726216694a3d964ab9b7dd5f3440a8db` |
| 14 | `5f880185919d344f3b6b51d08278fccf068fbe3717db78e098d20eb782a3b7de` |

From the scratch tree, build the harness with the native compiler entry point:

```
vesper build --no-opt packages/ready-slice -o ready-native
```

Execute the resulting native program and retain its binary stdout without terminal decoding. Exit status 42 is serializer success, not a source contract decision. The expected source fixture set emits 464,088 bytes with SHA-256 `d4dde2467988176b62f14e6f66c60218ef4a89177d54ef7001404e682e4d0e72`. The harness writes little-endian unsigned 64-bit words. The file starts with magic 73819044218, version 1, and the exact remaining word count. Each fixture record contains id, source byte length, parse-clean flag, recorded flag, trace-word count, and trace. A trace starts with the module decision, selected-main count and index, followed (if unique) by relevance, name id, start/end span, separately probed main decision, and event-word count. Each event has tag, payload length, and exactly that payload; the helper functions above give the ordered payload fields. Reject unknown records, missing data, invalid booleans, impossible lengths and trailing words. The six accepted source fixtures have complete preparation, recheck, admitted-row, ready, both renewal/assumption/publication and summary events. Duplicate-root/field controls terminate in admission refusal before ready. A deliberately wrong postcondition has a failing module decision despite the separate caller probe producing its own assumption trace.

The Lean witness uses the phase-5 and phase-9 pool left/right/wires arrays from fixture ids 10 and 11, which coincide exactly, and the actual recorded reach, falsity, held and assumed literal ids. The actual persisted raw root/loan rows, decoded mutation controls, independent IR and native capture establish provenance; they are not a claim that a changed source compiler passed a mutant corpus. The standalone proof checks the exact finite arrays under the chosen valuation. Reconstructing the complete general source-to-model theorem requires the separate prepared-call and model-association proof.
