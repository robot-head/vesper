# Tuple wildcard debt admission

This proof covers the tuple wildcard admission decision in the modal checker, part of the Chapter 1 ownership boundary ([tracking issue](https://github.com/robot-head/vesper/issues/7802)). It connects the actual pattern walk, aligned expression or type children, lexical local classification and conservative fallback.

## Production source and premises

The relevant source files and content identities are:

| Source | Git blob |
|---|---|
| `packages/vesper-check-diagnostics/src/modal_patterns.ves` | `327e82a0e0644691ef1aee63990f439dd5ff876b` |
| `packages/vesper-check-diagnostics/src/modal_control.ves` | `6580a00385d425c589766ababf2a21c5568ec642` |
| `packages/vesper-check-diagnostics/src/modal_state.ves` | `f58daea7b9e690ab33c31d9db43affed77bc4fca` |
| `packages/vesper-check-diagnostics/src/modal_rows.ves` | `b7ca8f1279627ee2d0865e1236348b0ce23b2951` |
| `packages/vesper-ast/src/lib.ves` | `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a` |
| `packages/vesper-check-diagnostics/src/modes_4axis.ves` | `680d8d4ee612dcb7bd5d51138038427b2b7cf304` |

The actual checker calls `drops_linear` from `modal_control.block` when a nonproof binding's value includes the linear bit; that gate refuses a dropped obligation before registering the pattern. The proof's source unit uses unchanged `discards`, `linear_part`, `drops_linear`, and `may_be_linear` (only the scalar-name expression is projected). It preserves actual `local_hit`, `local_probe`, `local_scan`, `local_row` and `find_local`. The read-only AST projection represents the actual decoded pattern/expression/type/list rows and pool, with the original missing-row defaults. The per-type annotation, base type and facts tables, and per-name scalar classification must agree with the real checker; `scalar_name(a,t.a)` represents precisely the result of `is_scalar_text(name_text(a,t.a).as_str())`. The total program's AST/list indices must be valid, counts and indices nonwrapping, child trees finite, local rows equivalent to the current lexical environment, and the recursive calls must give the specified answers at the stated fuels. The proof does not derive these premises for arbitrary source, prove the caller's complete block traversal, or certify actual type inference, pattern registration, consumption or all backends.

## Statements

- `disc_leaf`, `disc_fold` and its exact finite loop lemmas characterize wildcard presence for non-tuple leaves and arbitrary finite tuple child answers.
- `part_leaf`, `may_literal`, `may_local`, `may_type` cover the polarity and actual mode/classification result for present literals, the resolved local row, and a named scalar base under non-linear supplied facts.
- `expr_entry` selects aligned written expression tuple before type fallback; `type_entry` selects the aligned type tuple when no value expression is supplied and no whole-tuple linear annotation is present. `expr_fold` and `type_fold` characterize their actual finite child scans as any selected child, with each premise referring to the actual recursive decision on the paired row at its required fuel. These are finite compositional scan results, not a universal source graph proof.
- `whole_linear` and `no_split` preserve the whole-annotation/fallback conservative decision: a wildcard can drop a linear obligation; an unmatched shape does not establish a retained linear child.
- `drop_no_wild` and `drop_tuple` compose the actual final gate with the actual recursive answers. Without a wildcard, no drop. For tuple with a wildcard, drop iff the dropped side may be linear or the retained side does not establish a linear obligation.

The concrete fixture covers 22 cases of the full emitted decision and classifier, including nested tuples, both wildcard positions, no wildcard and whole wildcard, scalar dropping, linear annotation, unknown/mismatched shape, no retained debt, newest binding shadowing, and the retained/dropped polarity. The axiom audit covers every declaration; only standard axioms are allowed. Concrete terms use `decide +kernel`.

## Source unit

Use Vesper bootstrap-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` (executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`) and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The exact standalone projection is `tuple.ves` (SHA-256 `df17bf8e2b8add12e7cca3cd7ecafd44fd8c86d61a75271fb8eb51f844d75a9b`); the emitted Lean module is `TupleDebtExtract.lean` (SHA-256 `4989213c1d40caf659f4e3a164644ef5f4a8a826fcbd914ca8b47e5b647195e6`).

For interactive manual verification, check with `vesper check tuple.ves --json`, emit with `vesper emit tuple.ves --emit lean -o TupleDebtExtract.lean`, and compile the emitted module with `lean -o TupleDebtExtract.olean TupleDebtExtract.lean`. Lean's import path must include the generated module when checking `TupleDebtProof.lean`. The checker reports no diagnostics and the kernel accepts the statements under the premises.

```vesper
const MODE_LINEAR_BIT: u64 = 4;
const EX_LITERAL: u8 = 1;
const EX_NAME: u8 = 2;
const EX_TUPLE: u8 = 3;
const TYPE_NAMED: u8 = 1;
const TYPE_TUPLE: u8 = 2;
const PAT_WILD: u8 = 1;
const PAT_TUPLE: u8 = 4;
const ABSENT_CHILD: u32 = 4294967295;
fn none() -> u32 { ABSENT_CHILD }

pub copy struct PatNode {
    kind: u8,
    start: u32,
    end: u32,
    a: u32,
    b: u32,
    c: u32,
}

pub copy struct ExprNode {
    kind: u8,
    start: u32,
    end: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
}

pub copy struct TypeNode {
    kind: u8,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

pub copy struct ListRef {
    first: u32,
    len: u32,
}

pub copy struct Value {
    name: u32,
    ty: u32,
    callable: u32,
    closure: u32,
    bits: u64,
    payload: u32,
    payload_bits: u64,
    // The type of the element that an `Option` from `try_get_mut` holds.
    element: u32,
}

pub copy struct Local {
    name: u32,
    value: Value,
    ghost: bool,
    borrowed: bool,
    immutable_alias: u32,
}
pub struct Flow { locals: ChunkSeq[Local] }
pub struct Ast {
    pats: ChunkSeq[PatNode],
    exprs: ChunkSeq[ExprNode],
    types: ChunkSeq[TypeNode],
    lists: ChunkSeq[ListRef],
    pool: ChunkSeq[u32],
    annotations: ChunkSeq[u64],
    bases: ChunkSeq[u32],
    scalar_names: ChunkSeq[bool],
}
fn pat_at(in a: Ast, i: u32) -> PatNode {
    a.pats.try_get(widen_u64(i)).unwrap_or(PatNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0 })
}
fn expr_at(in a: Ast, i: u32) -> ExprNode {
    a.exprs.try_get(widen_u64(i)).unwrap_or(ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 })
}
fn type_at(in a: Ast, i: u32) -> TypeNode {
    a.types.try_get(widen_u64(i)).unwrap_or(TypeNode { kind: 0, a: 0, b: 0, c: 0, d: 0 })
}
fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}
fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => match a.pool.try_get(widen_u64(r.first) +% i) {
            Option::Some(v) => v,
            Option::None => none(),
        },
        Option::None => none(),
    }
}
fn annotation(in a: Ast, t: u32) -> u64 {
    a.annotations.try_get(widen_u64(t)).unwrap_or(0)
}
fn base_type(in a: Ast, t: u32) -> u32 {
    a.bases.try_get(widen_u64(t)).unwrap_or(none())
}
fn scalar_name(in a: Ast, name: u32) -> bool {
    a.scalar_names.try_get(widen_u64(name)).unwrap_or(false)
}
fn facts(in a: Ast, in g: ChunkSeq[u64], t: u32) -> u64 {
    g.try_get(widen_u64(t)).unwrap_or(0)
}

fn local_hit(in rows: ChunkSeq[Local], i: u64, key: u32) -> bool {
    match rows.try_get(i) {
        Some(row) => row.name == key,
        None => false,
    }
}

copy struct TableCursor {
    position: u64,
}

fn local_probe(in rows: ChunkSeq[Local], key: u32, cursor: TableCursor) -> Option[TableCursor] {
    if local_hit(in rows, cursor.position -% 1, key) {
        Option::None
    } else {
        Some(TableCursor { position: cursor.position -% 1 })
    }
}

fn local_scan(
    in rows: ChunkSeq[Local],
    key: u32,
    remaining: u64,
    cursor: TableCursor,
) -> TableCursor {
    if remaining == 0 {
        cursor
    } else {
        match local_probe(in rows, key, cursor) {
            Option::Some(next) => local_scan(in rows, key, remaining -% 1, next),
            Option::None => cursor,
        }
    }
}

pub fn local_row(in rows: ChunkSeq[Local], key: u32) -> u64 {
    let count = rows.len();
    let last = local_scan(in rows, key, count, TableCursor { position: count }).position;
    if last == 0 { count } else { last -% 1 }
}

pub fn find_local(in s: Flow, name: u32) -> u64 {
    local_row(in s.locals, name)
}

pub fn discards(in a: Ast, id: u32) -> bool {
    let p = pat_at(in a, id);
    if p.kind == PAT_TUPLE {
        for i in 0..list_len(in a, p.a) {
            if discards(in a, list_at(in a, p.a, i)) {
                return true;
            }
        }
    }
    p.kind == PAT_WILD
}

// Whether a `_` in `id` throws away something linear. In a tuple pattern it does
// not when no part it drops may be linear and a part it binds carries what the
// whole owes.
pub fn drops_linear(
    in a: Ast,
    in g: ChunkSeq[u64],
    in s: Flow,
    id: u32,
    value: u32,
    ty: u32,
) -> bool {
    discards(in a, id)
        && (pat_at(in a, id).kind != PAT_TUPLE
            || linear_part(in a, in g, in s, id, value, ty, true)
            || !linear_part(in a, in g, in s, id, value, ty, false))
}

// Whether `id` has a part that may be linear and that it drops, or with `dropped`
// unset one that it binds. The parts are those of the tuple written at `value`,
// or of the type `ty`. Where neither splits the tuple, a `_` in it may drop one.
fn linear_part(
    in a: Ast,
    in g: ChunkSeq[u64],
    in s: Flow,
    id: u32,
    value: u32,
    ty: u32,
    dropped: bool,
) -> bool {
    let p = pat_at(in a, id);
    if p.kind != PAT_TUPLE {
        return (p.kind == PAT_WILD) == dropped && may_be_linear(in a, in g, in s, value, ty);
    }
    let count = list_len(in a, p.a);
    if value != none() {
        let e = expr_at(in a, value);
        if e.kind == EX_TUPLE && list_len(in a, e.a) == count {
            for i in 0..count {
                let item = list_at(in a, p.a, i);
                let part = list_at(in a, e.a, i);
                if linear_part(in a, in g, in s, item, part, none(), dropped) {
                    return true;
                }
            }
            return false;
        }
    }
    if ty != none() {
        // A tuple that is linear as a whole owes every part.
        if (annotation(in a, ty) & MODE_LINEAR_BIT) != 0 {
            return dropped && discards(in a, id);
        }
        let t = type_at(in a, base_type(in a, ty));
        if t.kind == TYPE_TUPLE && list_len(in a, t.a) == count {
            for i in 0..count {
                let item = list_at(in a, p.a, i);
                let part = list_at(in a, t.a, i);
                if linear_part(in a, in g, in s, item, none(), part, dropped) {
                    return true;
                }
            }
            return false;
        }
    }
    dropped && discards(in a, id)
}

// A literal, a local with no linear part and a scalar type are not linear.
fn may_be_linear(in a: Ast, in g: ChunkSeq[u64], in s: Flow, value: u32, ty: u32) -> bool {
    if value != none() {
        let e = expr_at(in a, value);
        if e.kind == EX_LITERAL {
            return false;
        }
        if e.kind == EX_NAME {
            let slot = find_local(in s, e.a);
            if let Option::Some(local) = s.locals.try_get(slot) {
                return (local.value.bits & MODE_LINEAR_BIT) != 0;
            }
        }
        return true;
    }
    if ty == none() || (facts(in a, in g, ty) & MODE_LINEAR_BIT) != 0 {
        return true;
    }
    let t = type_at(in a, base_type(in a, ty));
    t.kind != TYPE_NAMED || !scalar_name(in a, t.a)
}

```

## Native and source controls

The projected checker test fixture below exercises the same 22 decisions in the evaluator, JIT, and native build. Append the fixture to the source unit as `native.ves`; the expected return is 42. The source control examples in the following table exercise real compiler source checking separately. A linear value must be consumed; a wildcard may drop a scalar where the tuple retains its linear obligation. An owned value left unconsumed is rejected even when wildcard admission succeeds.

```vesper
fn pat(k: u8, a: u32) -> PatNode { PatNode { kind:k, start:0, end:0, a, b:0, c:0 } }
fn ex(k: u8, a: u32) -> ExprNode { ExprNode { kind:k, start:0, end:0, a, b:0, c:0, d:0, e:0 } }
fn typ(k: u8, a: u32) -> TypeNode { TypeNode {kind:k, a, b:0, c:0, d:0} }
fn val(bits:u64) -> Value { Value {name:0,ty:0,callable:0,closure:0,bits,payload:0,payload_bits:0,element:0} }
fn row(name:u32,bits:u64) -> Local { Local {name,value:val(bits),ghost:false,borrowed:false,immutable_alias:0} }
fn fixture() -> Ast {
    let mut a = Ast {
        pats:ChunkSeq::new[PatNode](), exprs:ChunkSeq::new[ExprNode](),
        types:ChunkSeq::new[TypeNode](), lists:ChunkSeq::new[ListRef](),
        pool:ChunkSeq::new[u32](), annotations:ChunkSeq::new[u64](),
        bases:ChunkSeq::new[u32](), scalar_names:ChunkSeq::new[bool](),
    };
    let ps:[PatNode;7] = [pat(4,0),pat(1,0),pat(2,9),pat(4,1),pat(4,2),pat(4,8),pat(4,9)];
    let es:[ExprNode;9] = [ex(3,3),ex(1,0),ex(7,0),ex(3,4),ex(3,5),ex(2,9),ex(3,10),ex(3,11),ex(3,12)];
    let ts:[TypeNode;5] = [typ(2,6),typ(1,1),typ(1,2),typ(2,7),typ(2,6)];
    let pool:[u32;25] = [1,2,2,1,0,1,1,2,2,1,0,1,1,2,2,1,2,2,1,1,1,5,5,2,1];
    let ann:[u64;5] = [0,0,0,0,4];
    let bases:[u32;5] = [0,1,2,3,4];
    let scalars:[bool;3] = [false,true,false];
    a.pats.extend(in ps[0..ps.len()]); a.exprs.extend(in es[0..es.len()]); a.types.extend(in ts[0..ts.len()]);
    for i in 0..12 { a.lists.push(ListRef {first:wrapping_u32(i *% 2),len:2}); }
    a.lists.push(ListRef {first:24,len:1});
    a.pool.extend(in pool[0..pool.len()]); a.annotations.extend(in ann[0..ann.len()]);
    a.bases.extend(in bases[0..bases.len()]); a.scalar_names.extend(in scalars[0..scalars.len()]);
    a
}
pub fn main() -> u64 {
    let a = fixture();
    let mut g = ChunkSeq::new[u64]();
    let gs:[u64;5] = [0,0,4,0,4];
    g.extend(in gs[0..gs.len()]);
    let mut f = Flow {locals:ChunkSeq::new[Local]()};
    f.locals.push(row(9,4)); f.locals.push(row(9,0));
    let mut l = Flow {locals:ChunkSeq::new[Local]()};
    l.locals.push(row(9,0)); l.locals.push(row(9,4));
    if drops_linear(in a,in g,in f,5,0,none()) { return 1; }
    if !drops_linear(in a,in g,in f,1,1,none()) { return 2; }
    if drops_linear(in a,in g,in f,0,0,none()) { return 3; }
    if !drops_linear(in a,in g,in f,0,3,none()) { return 4; }
    if drops_linear(in a,in g,in f,3,3,none()) { return 5; }
    if !drops_linear(in a,in g,in f,3,0,none()) { return 6; }
    if drops_linear(in a,in g,in f,4,4,none()) { return 7; }
    if !drops_linear(in a,in g,in f,4,3,none()) { return 8; }
    if drops_linear(in a,in g,in f,0,none(),0) { return 9; }
    if !drops_linear(in a,in g,in f,0,none(),3) { return 10; }
    if !drops_linear(in a,in g,in f,0,none(),4) { return 11; }
    if !drops_linear(in a,in g,in f,0,none(),none()) { return 12; }
    if !drops_linear(in a,in g,in f,0,8,none()) { return 13; }
    if !drops_linear(in a,in g,in f,6,0,none()) { return 14; }
    if drops_linear(in a,in g,in l,0,6,none()) { return 15; }
    if !drops_linear(in a,in g,in f,0,6,none()) { return 16; }
    if drops_linear(in a,in g,in f,0,7,none()) { return 17; }
    if !drops_linear(in a,in g,in l,0,7,none()) { return 18; }
    if may_be_linear(in a,in g,in f,5,none()) { return 19; }
    if !may_be_linear(in a,in g,in l,5,none()) { return 20; }
    if linear_part(in a,in g,in f,0,6,none(),false) { return 21; }
    if linear_part(in a,in g,in f,0,none(),0,true) { return 22; }
    42
}
```

| Source control | Expected result |
|---|---|
| expr_keep, type_keep, local_keep, nested_keep, no_wild, copy_wild | check succeeds; evaluator, JIT and native return 42 |
| expr_drop, type_drop, local_drop, nested_drop, whole_drop | E0302: wildcard cannot discard a linear value |
| unspent | E0302: linear value must be consumed exactly once |

The standalone source controls are:

### expr_keep

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let (ticket, _) = (Ticket { id: 42 }, 7u64); let Ticket { id } = ticket; id }
```

### expr_drop

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let (_, k) = (Ticket { id: 7 }, 42u64); k }
```

### type_keep

```vesper
linear struct Ticket { id: u64 }
fn make() -> (Ticket, u64) { (Ticket { id: 42 }, 7u64) }
pub fn main() -> u64 { let (ticket, _) = make(); let Ticket { id } = ticket; id }
```

### type_drop

```vesper
linear struct Ticket { id: u64 }
fn make() -> (Ticket, u64) { (Ticket { id: 7 }, 42u64) }
pub fn main() -> u64 { let (_, k) = make(); k }
```

### local_keep

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let t = Ticket { id: 42 }; let n = 7u64; let (ticket, _) = (t, n); let Ticket { id } = ticket; id }
```

### local_drop

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let t = Ticket { id: 7 }; let n = 42u64; let (_, k) = (t, n); k }
```

### nested_keep

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let ((ticket, _), _) = ((Ticket { id: 42 }, 7u64), 9u64); let Ticket { id } = ticket; id }
```

### nested_drop

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let ((_, k), _) = ((Ticket { id: 7 }, 42u64), 9u64); k }
```

### no_wild

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let (ticket, n) = (Ticket { id: 42 }, 0u64); let Ticket { id } = ticket; id +% n }
```

### whole_drop

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let _ = Ticket { id: 7 }; 42 }
```

### unspent

```vesper
linear struct Ticket { id: u64 }
pub fn main() -> u64 { let (ticket, _) = (Ticket { id: 7 }, 42u64); 42 }
```

### copy_wild

```vesper
pub fn main() -> u64 { let (_, n) = (7u64, 42u64); n }
```


## Mutation sensitivity

Each isolated source variation changes the named observation; the unchanged concrete checker fixture refuses that variation. The mutation witnesses are evaluated with the actual emitted code, not with a rewritten model. Native control returns identify the first failing fixture case.

| Variation | Observation | Expected original | Expected changed | Fixture return |
|---|---|---|---|---:|
| Ignore wildcard leaves | whole_wild | true | false | 2 |
| Reverse retained-debt guard | expr_keep | false | true | 3 |
| Reverse leaf ownership polarity | expr_keep | false | true | 3 |
| Reverse expression arity selection | expr_keep | false | true | 3 |
| Reverse type arity selection | type_keep | false | true | 9 |
| Select outer row on local hit | local_kept_linear | false | true | 15 |
| Reverse whole-linear annotation guard | type_whole_linear | true | false | 9 |

The exact substitutions (single occurrence per variation) and expected observations are:
```json
[
  [
    "wild",
    "    p.kind == PAT_WILD\n}",
    "    false\n}",
    "obs flow 1 1 Vesper.none",
    "true",
    "false"
  ],
  [
    "retained",
    "|| !linear_part(in a, in g, in s, id, value, ty, false)",
    "|| linear_part(in a, in g, in s, id, value, ty, false)",
    "obs flow 0 0 Vesper.none",
    "false",
    "true"
  ],
  [
    "polarity",
    "(p.kind == PAT_WILD) == dropped",
    "(p.kind == PAT_WILD) != dropped",
    "obs flow 0 0 Vesper.none",
    "false",
    "true"
  ],
  [
    "exprarity",
    "e.kind == EX_TUPLE && list_len(in a, e.a) == count",
    "e.kind == EX_TUPLE && list_len(in a, e.a) != count",
    "obs flow 0 0 Vesper.none",
    "false",
    "true"
  ],
  [
    "typearity",
    "t.kind == TYPE_TUPLE && list_len(in a, t.a) == count",
    "t.kind == TYPE_TUPLE && list_len(in a, t.a) != count",
    "obs flow 0 Vesper.none 0",
    "false",
    "true"
  ],
  [
    "shadow",
    "if last == 0 { count } else { last -% 1 }",
    "if last == 0 { count } else { 0 }",
    "obs linearFlow 0 6 Vesper.none",
    "false",
    "true"
  ],
  [
    "annotation",
    "if (annotation(in a, ty) & MODE_LINEAR_BIT) != 0 {",
    "if (annotation(in a, ty) & MODE_LINEAR_BIT) == 0 {",
    "obs flow 0 Vesper.none 4",
    "true",
    "false"
  ]
]
```

The scope is the actual tuple debt decision with the stated read-only checker and finite recursion premises. No general checker soundness or runtime ownership theorem is inferred from the finite source controls.
