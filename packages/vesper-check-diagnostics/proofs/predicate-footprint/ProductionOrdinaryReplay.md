# Actual production ordinary metadata observer

This finite observer uses the original parsed Ast and source_proof metadata
functions, including original type_shape_at/product_type/spelled_shape/find_struct,
actual resolve/base, actual element_count/type/label and original ordinary
parameter fresh_typed invocation. The original verify_pass initial literal is
observed immediately before the first parameter loop; each actual nonerased
parameter producer return is observed before its unknown-refusal guard. The
observer appends only read-only scratch records; no observation enters the
source proof decision. The direct selected verify_pass invocations are separate
from prove_module traversal. The captured data is finite source metadata and
physical arena evidence, not arbitrary production metadata correctness, a
complete source-return kernel replay or a solver soundness proof.

## Exact source and scratch package

Use the source checkout whose tree has the following locked declarations:
source_proof.ves blob `50c405dba5d549578633d4dd3bfd522c913bd22a`, UTF-8 SHA-256
`c06e4a27ccb7b13da3ac1a0c0139fb8fd0fc3f670fe7aa43c83ea0edbe048c2c`. The selected support modules below retain the
actual source declarations, with their original source blob locks. The
support package's 43 selected declarations are only the transitive source
helpers required by source_proof. The ordinary linked parser, collector,
Sundance and arena packages come from the same source checkout, not stubs.
The source checkout reference is `0a8d588426680a69e41ece3ce2015af12d829984`. Keep its real relative
dependencies under `packages/`. Create scratch package
`packages/vesper-check-diagnostics-md`; do not replace repository production
files. Copy the original exact `packages/vesper-check-diagnostics/src/source_proof.ves`
into its `src/` and apply only the unique substring edits below, then
append the exact observation helper block. Reverse the five substitutions
and remove the helper to recover the original bytes. The complete scratch
source SHA-256 is `886497955ed343c0c34f20195e196a806a491d31a28ecfbf432d82d9a3fedff9`.

| Support file | Original source blob | Selected UTF-8 SHA-256 |
|---|---|---|
| `src/ghost.ves` | `f535c3fed3f2e6b6ebac55d18ea113e45d7fcc6d` | `e7052af80e7635c082be44e15f94c75dfdcceaea8e7aef6fa3ab3065b700210e` |
| `src/ghost_purity.ves` | `4bf17134d2c99297cddfd4af7ce41890b63aa877` | `02bf8c34032da05b5d6bc35cbd5472b6ce5e71c0ac32c0f5474c98452a11f03f` |
| `src/linear.ves` | `2ba9b1f9144c597a3232af0b1a8a93d1dd8165be` | `2c5af8ae4af06d44d1cc2f9970f84f909451f1e9551ff0a0d7928623692c83cb` |
| `src/atomics.ves` | `3e8d8715000c0f07e071b3d00f7849b8af98ac6e` | `246177599cb6fa8511768cc47fa2800aee744b3481a126f87758f0b127b79791` |
| `src/fission.ves` | `0afd72352eff590c1ea9f5e261009b5c96b38709` | `e02b39f22797845c3de2682bee7502c639369814cf439678e553ea917f2ea81a` |
| `src/modal_builtins.ves` | `7635ac7f8a8a3a69203d295732e902590cc51cdc` | `6f121bc471f58a62d17b50faeccb1e7ca71ea07e2d8e49d79b57d3df54725cee` |
| `src/modes_4axis.ves` | `680d8d4ee612dcb7bd5d51138038427b2b7cf304` | `acf7b3a6d04b22567360f637616f63e45b29b317ae7853c0f4c4f2be36b266c6` |
| `src/out_dest.ves` | `8d3c4b2aa56726fdca551e973acfadc369bac64c` | `58961a2031301342e81c13c40bdd718df65e8ff858f81b43612e411c0b3f892f` |
| `src/pact_ast.ves` | `856af2a09970f2e0a62dd82ece75c63847d8d397` | `5a391eced98398ca16ff013d0c9333c404b0d677d92ad43bdac4610f219884e3` |
| `src/source_contracts.ves` | `a99ec19764a78386f7e7873bdd01b7460d2ec433` | `9393aaf8f321f5cc422a863e881c2e5c62dd50ee32ad2cec05a3b2d249b5e5e0` |
| `src/update_transfer.ves` | `76a7fd8b30266b80d4fdf332c0256f7ad0824f51` | `66844ae472353133ddc2687e5a2d71d974c6b4611683192642d0077b8ac6d9bc` |
| `src/ghost_transfer.ves` | `350a166176579230b1d7478c362f6710982749d4` | `f6bd6766d522dc2da64fd8a48cd2fd8eaa1cf5c21c0a0046a5c6784e6fcb099d` |
| `src/modal_rows.ves` | `b7ca8f1279627ee2d0865e1236348b0ce23b2951` | `754e7d63413ae144477f8ef07d14a9db9934432b762eda329250fbd068604751` |
| `src/unknown_types.ves` | `8f22cb353dfdeea0f209c0b84c25ca88d8fceb6c` | `5e1b33e334229baea2825b2ce3c45d2307017e8589b32931c312174d2fe6512a` |
| `src/modal_transfer.ves` | `460640aa6be2fdf8d29e198ea75ea5faa025116c` | `45ea5f2e059c8fff4449af824807d0f584f514187799b671aa131605a33a31d0` |

Copy these scratch manifests and exports. The package manifest uses the
ordinary source dependencies listed here, with all relative paths
resolved to the genuine checkout.

`packages/vesper-check-diagnostics-md/Loom.toml`:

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

`packages/vesper-check-diagnostics-md/src/lib.ves`:

```vesper
use @vesper/ast::Ast;

pub fn item7_metadata_trace(in a:Ast,user_end:u64,inout buffer:ChunkSeq[u64])->u64 {
    self::source_proof::item7_metadata_trace(in a,user_end,inout buffer)
}
```

`packages/ordinary-metadata/Loom.toml`:

```toml
[package]
name = "@local/item7-ordinary-metadata"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail","Alloc","Ffi[StdFs]"]

[dependencies]
"@vesper/ast" = { version = "^0.1", path = "../vesper-ast" }
"@vesper/check-diagnostics" = { version = "^0.1", path = "../vesper-check-diagnostics-md" }
"@vesper-std/fs" = { version = "^0.1", path = "../vesper-std/fs" }
```

The following support modules are the complete selected scratch modules,
not replacements for any repository production module.

### `src/ghost.ves`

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

### `src/ghost_purity.ves`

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

### `src/linear.ves`

```vesper


pub const SEQ_PUSH: Str = "push";

pub const SEQ_TRY_GET: Str = "try_get";

pub const SEQ_LEN: Str = "len";

pub const SEQ_NEW: Str = "ChunkSeq::new";

pub const SEQ_WITH_CAPACITY: Str = "ChunkSeq::with_capacity";
```

### `src/atomics.ves`

```vesper


pub const ALLOC_EFFECT_NAME: Str = "Alloc";
```

### `src/fission.ves`

```vesper


pub const FAIL_EFFECT: Str = "Fail";
```

### `src/modal_builtins.ves`

```vesper


pub const RESIZE: Str = "resize";
```

### `src/modes_4axis.ves`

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

### `src/out_dest.ves`

```vesper


pub const RAISE: Str = "Fail::raise";

pub const NEVER_TYPE: Str = "Never";
```

### `src/pact_ast.ves`

```vesper


pub const NO_BUILTINS: u64 = 18446744073709551615;
```

### `src/source_contracts.ves`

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

### `src/update_transfer.ves`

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

### `src/ghost_transfer.ves`

```vesper


pub fn proof_header(body: u32, absent: u32, tail: u32, effects: u64) -> bool {
    body != absent && tail == absent && effects == 0
}
```

### `src/modal_rows.ves`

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

### `src/unknown_types.ves`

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

### `src/modal_transfer.ves`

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


## Reversible observation-only source edits

### Edit 1

Before (exact unique substring):

```vesper
    let result = verify_pass(in a, f, builtin_from, user_end, inout proofs, inout pass);
```

After:

```vesper
    let mut ignored_initial=ChunkSeq::new[u64]();
    let result = verify_pass(in a, f, builtin_from, user_end, inout proofs, inout pass, inout ignored_initial);
```

### Edit 2

Before (exact unique substring):

```vesper
match verify_pass(in a, f, builtin_from, user_end, inout discarded, inout pass) {
```

After:

```vesper
match verify_pass(in a, f, builtin_from, user_end, inout discarded, inout pass, inout ignored_initial) {
```

### Edit 3

Before (exact unique substring):

```vesper
    inout pass: ProofPass,
) -> Decision {
    let unsupported = Decision::ContractUnsupported;
```

After:

```vesper
    inout pass: ProofPass,
    inout item7_initial: ChunkSeq[u64],
) -> Decision {
    let unsupported = Decision::ContractUnsupported;
```

### Edit 4

Before (exact unique substring):

```vesper
    let mut entry = ChunkSeq::new[Local]();
```

After:

```vesper
    item7_md_initial(in p,f,inout item7_initial);
    let mut entry = ChunkSeq::new[Local]();
```

### Edit 5

Before (exact unique substring):

```vesper
        let v = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
```

After:

```vesper
        let v = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
        item7_md_param(in p,f,i,pm,before(in a,pm.ty),v,inout item7_initial);
```


Append this exact scratch helper block to the modified source_proof file
(its first character is LF; helper SHA-256 `3bdafa748cef1c316d09b90c307715c87ca24c56a3ec103ffe7b026d828e215e`).

```vesper

// Scratch-only read-only ordinary metadata projection and actual initial
// verifier arena observation. No observer result enters a source decision.
fn item7_md_bool(v:bool)->u64 {if v {1}else{0}}
fn item7_md_val(inout buffer:ChunkSeq[u64],v:Val) {
    buffer.push(v.kind);buffer.push(v.width);buffer.push(v.at);
}
fn item7_md_frame(inout buffer:ChunkSeq[u64],tag:u64,in body:Slice[u64]) {
    buffer.push(tag);buffer.push(body.len());buffer.extend(in body);
}
fn item7_md_spelling(in a:Ast,sym:u32,inout buffer:ChunkSeq[u64]){
    let mut text=String::new();
    let ok=a.names.resolve_into(@vesper-std/intern::symbol_from_id(sym),inout text);
    buffer.push(item7_md_bool(ok));buffer.push(widen_u64(sym));let bytes=text.as_bytes();
    buffer.push(bytes.len());
    for i in 0..bytes.len(){buffer.push(widen_u64(bytes.try_get(i).unwrap_or(0)));}
}
fn item7_md_arena(in p:Prover,inout buffer:ChunkSeq[u64]){
    buffer.push(p.ctx.g.inputs);buffer.push(p.ctx.next);buffer.push(p.ctx.falsity);buffer.push(p.ctx.assumed);buffer.push(p.fuel);
    buffer.push(p.wires.len());
    for i in 0..p.wires.len(){buffer.push(p.wires.try_get(i).unwrap_or(U64_ALL_ONES));}
    buffer.push(p.kids.len());
    for i in 0..p.kids.len(){item7_md_val(inout buffer,p.kids.try_get(i).unwrap_or(unknown()));}
    buffer.push(p.labels.len());
    for i in 0..p.labels.len(){buffer.push(widen_u64(p.labels.try_get(i).unwrap_or(none())));}
    buffer.push(p.pending_kids.len());
    for i in 0..p.pending_kids.len(){item7_md_val(inout buffer,p.pending_kids.try_get(i).unwrap_or(unknown()));}
    buffer.push(p.pending_labels.len());
    for i in 0..p.pending_labels.len(){buffer.push(widen_u64(p.pending_labels.try_get(i).unwrap_or(none())));}
}
fn item7_md_initial(in p:Prover,f:FnNode,inout buffer:ChunkSeq[u64]){
    let mut body=ChunkSeq::new[u64]();
    body.push(widen_u64(f.name));body.push(widen_u64(f.start));body.push(widen_u64(f.end));
    item7_md_arena(in p,inout body);
    item7_md_frame(inout buffer,30,in body.as_slice());
}
fn item7_md_param(in p:Prover,f:FnNode,i:u64,pm:ParamNode,written:u32,v:Val,inout buffer:ChunkSeq[u64]){
    let mut body=ChunkSeq::new[u64]();
    body.push(widen_u64(f.name));body.push(widen_u64(f.start));body.push(widen_u64(f.end));
    body.push(i);body.push(widen_u64(pm.name));body.push(widen_u64(pm.ty));
    body.push(widen_u64(written));body.push(widen_u64(pm.pass));item7_md_val(inout body,v);
    item7_md_arena(in p,inout body);
    item7_md_frame(inout buffer,31,in body.as_slice());
}
fn item7_md_decision(d:Decision)->u64 {
    match d {Decision::ContractVerified=>1,Decision::ContractUnsupported=>2,
        Decision::FailedProof(_,_,_)=>3,Decision::UnprovedRefinement(_,_,_,_)=>4,_=>5,}
}
fn item7_md_type(in a:Ast,id:u32,inout buffer:ChunkSeq[u64])->bool {
    let mut b=ChunkSeq::new[u64]();
    let n=type_at(in a,id);
    b.push(widen_u64(id));b.push(widen_u64(n.kind));b.push(widen_u64(n.a));b.push(widen_u64(n.b));b.push(widen_u64(n.c));b.push(widen_u64(n.d));
    let resolved=resolve(in a,id);let bas=base(in a,id);let plain=base(in a,resolved);
    b.push(widen_u64(resolved));b.push(widen_u64(bas));b.push(widen_u64(plain));
    let node=type_at(in a,plain);
    b.push(widen_u64(node.kind));b.push(widen_u64(node.a));b.push(widen_u64(node.b));b.push(list_len(in a,node.b));
    item7_md_spelling(in a,n.a,inout b);item7_md_spelling(in a,node.a,inout b);
    let shape0=type_shape(in a,id);let shapePlain=type_shape(in a,plain);
    let spell=spelled_shape(in a,type_name(in a,plain));
    b.push(shape0.kind);b.push(shape0.width);b.push(shapePlain.kind);b.push(shapePlain.width);b.push(spell.kind);b.push(spell.width);
    b.push(widen_u64(option_payload(in a,id)));
    b.push(widen_u64(result_arg(in a,id,RESULT_OK_ARG)));b.push(item7_md_bool(result_type(in a,id)));
    b.push(widen_u64(sequence_element(in a,id)));
    for d in 0..7 {
        match enum_of_type_at(in a,id,d){
            Option::Some(e)=>{b.push(1);b.push(e.at);b.push(widen_u64(e.name));b.push(widen_u64(e.args));},
            Option::None=>{b.push(0);b.push(U64_ALL_ONES);b.push(widen_u64(none()));b.push(widen_u64(none()));},
        }
    }
    let cell=cell_type(in a,id);let boxed=box_type(in a,id);let prod=product_struct(in a,id);
    b.push(item7_md_bool(cell));b.push(item7_md_bool(boxed));b.push(item7_md_bool(prod));
    // Run the actual finite product test only on ordinary candidate
    // tuple/nongeneric product structures; its result is observer data.
    if !cell && !boxed && (n.kind==TYPE_TUPLE || prod){
        let mut budget=MAX_STORE;
        let accepted=product_type(in a,id,0,inout budget);
        b.push(1);b.push(item7_md_bool(accepted));b.push(budget);
    }else{b.push(0);b.push(0);b.push(0);}
    let count=element_count(in a,id);
    if count>MAX_KIDS {return false;}
    b.push(count);
    for i in 0..count{
        let ty=element_type(in a,id,i);let label=element_label(in a,id,i);
        b.push(i);b.push(widen_u64(ty));b.push(widen_u64(label));item7_md_spelling(in a,label,inout b);
    }
    // The actual source declaration lookup is repeated read-only and
    // records raw selected variant/field-list identity, not a guessed list.
    if n.kind==TYPE_TUPLE {
        b.push(1);b.push(widen_u64(n.a));b.push(list_len(in a,n.a));
        for i in 0..list_len(in a,n.a){b.push(widen_u64(list_at(in a,n.a,i)));}
    }else if !cell && !boxed {
        match find_struct(in a,n.a){
            Option::Some(ad)=>{
                let Option::Some(v)=struct_variant(in a,ad) else {return false;};
                b.push(2);b.push(widen_u64(ad.name));b.push(widen_u64(ad.mode));b.push(item7_md_bool(ad.is_enum));
                b.push(widen_u64(ad.generics));b.push(widen_u64(ad.variants));b.push(widen_u64(list_at(in a,ad.variants,0)));
                b.push(widen_u64(v.fields));b.push(item7_md_bool(v.named));
                let len=list_len(in a,v.fields);b.push(len);
                if len>MAX_KIDS{return false;}
                for i in 0..len{
                    let field_id=list_at(in a,v.fields,i);
                    let Option::Some(field)=a.fields.get(idx_from_raw[FieldNode](field_id)) else {return false;};
                    b.push(widen_u64(field_id));b.push(widen_u64(field.name));b.push(widen_u64(field.ty));b.push(widen_u64(field.modality));b.push(widen_u64(field.temperature));
                }
            },
            Option::None=>{b.push(0);},
        }
    }else{b.push(0);}
    item7_md_frame(inout buffer,10,in b.as_slice());true
}
pub fn item7_metadata_trace(in a:Ast,user_end:u64,inout buffer:ChunkSeq[u64])->u64 {
    if a.types.len()>512 || a.lists.len()>1024 || a.pool.len()>8192 {return 0;}
    let mut h=ChunkSeq::new[u64]();h.push(a.types.len());h.push(a.lists.len());h.push(a.pool.len());
    for i in 0..a.lists.len(){
        let Option::Some(row)=a.lists.at(i) else{return 0;};
        h.push(i);h.push(widen_u64(row.first));h.push(widen_u64(row.len));
    }
    for i in 0..a.pool.len(){
        let Option::Some(w)=a.pool.try_get(i) else{return 0;};h.push(widen_u64(w));
    }
    item7_md_frame(inout buffer,1,in h.as_slice());
    for i in 0..a.types.len(){if !item7_md_type(in a,wrapping_u32(i),inout buffer){return 0;}}
    // Direct separately labelled verifier calls. The original verify_pass
    // logic decides whether it reaches its literal or returns early.
    for i in 0..a.fns.len(){
        let Option::Some(f)=a.fns.at(i) else{continue;};
        let mut b=ChunkSeq::new[u64]();
        b.push(i);item7_md_spelling(in a,f.name,inout b);b.push(widen_u64(f.start));b.push(widen_u64(f.end));
        b.push(widen_u64(f.result));b.push(list_len(in a,f.params));
        for j in 0..list_len(in a,f.params){
            let pid=list_at(in a,f.params,j);
            let Option::Some(pm)=a.params.get(idx_from_raw[ParamNode](pid)) else{return 0;};
            b.push(widen_u64(pid));b.push(widen_u64(pm.name));b.push(widen_u64(pm.ty));
            b.push(widen_u64(before(in a,pm.ty)));b.push(widen_u64(after(in a,pm.ty)));b.push(widen_u64(pm.pass));
            b.push(widen_u64(pm.start));b.push(widen_u64(pm.end));item7_md_spelling(in a,pm.name,inout b);
        }
        item7_md_frame(inout buffer,20,in b.as_slice());
        if named(in a,f.name,in "main") || named(in a,f.name,in "swap") || named(in a,f.name,in "relay") || named(in a,f.name,in "inspect"){
            let mut proofs=ChunkSeq::new[ArithmeticProof]();
            let mut pass=ProofPass{mode:WhileProof::Infer,fuel:WORK_LIMIT,proofs:0,unrolled:0};
            let decision=verify_pass(in a,f,NO_BUILTINS,user_end,inout proofs,inout pass,inout buffer);
            let mut rec=ChunkSeq::new[u64]();rec.push(i);rec.push(item7_md_decision(decision));
            item7_md_frame(inout buffer,32,in rec.as_slice());
        }
    }
    for i in 0..a.stmts.len(){
        let Option::Some(st)=a.stmts.at(i) else{continue;};
        if st.kind==STMT_LET {
            let pt=pat_at(in a,st.pat);
            let mut b=ChunkSeq::new[u64]();b.push(i);b.push(widen_u64(st.pat));b.push(widen_u64(st.ty));b.push(widen_u64(st.value));
            b.push(widen_u64(pt.kind));b.push(widen_u64(pt.start));b.push(widen_u64(pt.end));item7_md_spelling(in a,pt.a,inout b);
            item7_md_frame(inout buffer,21,in b.as_slice());
        }
    }
    1
}
```

## Native fixture harness

Copy the following Vesper source verbatim to
`packages/ordinary-metadata/src/main.ves` (SHA-256 `62b56a75cbf79bf720fdf6cbcc8f60bfa5dbac933621db43a6dfbd32074ef326`).
The seven fixture sources are the string arguments to item7_case.
The native build uses the official bootstrap-4 executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
For the individual source strings, check and run Vesper on a scratch file
containing exactly the string bytes. The expected checker result is empty
diagnostics and the expected evaluator result is 42, including the
Option/Bool/signed case: that case is a negative for the ordinary domain,
not a language rejection. Build the scratch harness without optimization
with `vesper build packages/ordinary-metadata --no-opt -o ordinary-md-native`.
Execute it, capture binary stdout without text conversion, and check
exit42 and the exact reference output in [ProductionOrdinaryCapture.md](ProductionOrdinaryCapture.md).
No repository automation script is needed.

```vesper
use @vesper/ast::lower::lower_source;
use @vesper/check-diagnostics::item7_metadata_trace;
use @vesper-std/fs::{IoError,write_stdout};
const MAGIC:u64=73819044219;
fn item7_out_word(inout bytes:ChunkSeq[u8],x:u64){
    for i in 0..8{bytes.push(wrapping_u8(wrapping_shr_u64(x,wrapping_u32(i*%8))));}
}
fn item7_case(in source:Str,id:u64,inout rows:ChunkSeq[u64]){
    let parsed=lower_source(in source);
    let mut trace=ChunkSeq::new[u64]();
    let clean=parsed.p.d.code.is_empty();
    let recorded=if clean {item7_metadata_trace(in parsed.ast,source.len(),inout trace)} else {0};
    rows.push(id);rows.push(source.len());rows.push(if clean{1}else{0});rows.push(recorded);
    rows.push(trace.len());rows.extend(in trace.as_slice());
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    item7_case(in "fn swap(inout left: u64 ~> { result: u64 | result == right }, inout right: u64 ~> { result: u64 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u64; let mut y=42u64; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",2,inout rows);
    item7_case(in "type Byte = u8; fn swap(inout left: Byte ~> { result: u8 | result == right }, inout right: Byte ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main()->i32 { let mut x=3u8; let mut y=42u8; swap(inout x,inout y); if x==42 && y==3 {42}else{0} }",3,inout rows);
    item7_case(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }",10,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",11,inout rows);
    item7_case(in "struct Pair { a: u8, b: u16 } struct Outer { p: Pair, tail: u32 } fn inspect(in x: Outer) -> { n: u8 | n == 42 } { 42u8 } fn main()->i32 { let x: Outer = Outer { tail: 9u32, p: Pair { b: 3u16, a: 42u8 } }; if inspect(in x)==42 {42}else{0} }",20,inout rows);
    item7_case(in "struct Pair { a: u8, b: u16 } fn inspect(in x: (Pair,u32)) -> { n: u8 | n == 42 } { 42u8 } fn main()->i32 { let x: (Pair,u32) = (Pair { a: 42u8, b: 3u16 },9u32); if inspect(in x)==42 {42}else{0} }",21,inout rows);
    item7_case(in "fn inspect(in p: Option[u8],in q: bool,in r: i32) -> { n: u8 | n == 42 } { 42u8 } fn main()->i32 {42}",22,inout rows);
    let mut bytes=ChunkSeq::new[u8]();
    item7_out_word(inout bytes,MAGIC);item7_out_word(inout bytes,1);
    item7_out_word(inout bytes,rows.len());
    for i in 0..rows.len(){item7_out_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    handle Fail[IoError] in {write_stdout(in bytes.as_slice());42}
       with {return v=>v,raise(e,_)=>98,}
}
```

The adjacent ObservedOrdinaryMetadata proof modules are the finite
read-only Common-table projection of the captured source metadata (see
[Proof.md](Proof.md)). Their source table rows use actual captured type
IDs, original list and pool arrays, observed source resolution and shape
answers, and derived adapter-only child/label lists from observed
element_type/element_label. Unused expression/field metadata is empty in
the Common fixture and not equated to production. They derive actual
ordinary-domain certificates and initial selected arena room, and do not
claim a kernel equality replay of the entire original production
parameter return.
