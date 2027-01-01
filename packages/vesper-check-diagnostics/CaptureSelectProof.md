# Lent callback capture selection correspondence

The source-to-extraction rewrite in [lent_state.ves](src/lent_state.ves)
selects which changed places become explicit closure environments.
This proof follows the actual capture-registration and environment
selection routines from the checked AST tables to the capture registry.
The downstream [source edit applier](src/callbacks.ves) is separate.
This is not a general typing, loan checking or rewrite preservation proof.

## Scope

The Vesper projection retains the actual expression, pattern, parameter,
function, argument and list row layouts, and the actual Stateful, Lent
and Rewrite records. Its accessors represent decoded table observations
of the real arena/slab, including missing-row defaults and the original
absent-child sentinel. The list pool is flat, with the original
word-sized offsets and lengths. AST and list indices, lengths and
capture offsets must fit their source widths; source spans and list
intervals are valid. The supplied mutator-name table must agree with
the actual `mutates_receiver` resolver, and supplied Stateful parameter
rows must agree with the real discovery and sole-method checks. The
projection does not prove parsing, symbol equality, source loan checking,
mutator resolution or the admission of arbitrary methods. Root paths
are finite field/index chains. Fuel counts actual emitted blocks,
not machine instruction estimates or termination of arbitrary ASTs.

The finite path theorem describes `root_of` for an explicit chain
ending at a name; non-place rows return None. The duplicate scan
theorem traverses the complete supplied finite prefix with no word
wrap. The four exact `note_write` branches retain the capture vector for
non-places, duplicates and closure-local names, and append the rooted
name otherwise, conditional on the actual lookup results.
The argument trace theorem connects first-match scanning of the
actual Stateful rows to the plain and method entry paths, accounting
for the method receiver offset. The exact `changing` transitions
refuse the skipped closure and either outside span; eligible rows scan
their capture window, replacing the best only for the requested name
and a later or equal start (or no previous best). The concrete
registration and direct-use controls cover the full
`changed_captures`, `find_lent`, `uses_are_direct` and `changing` entries,
including lockstep publication of capture windows and fresh numbers.
The symbolic results are source steps and finite trace theorems,
not an induction over every possible compiler traversal or a proof of
general source program semantic preservation.

## Source projection

For the Vesper unit whose Lean module is `CaptureSelectExtract`,
copy these declarations in order from the current production sources:

- `EX_NAME`, `EX_CALL`, `EX_FIELD` from
  [AST](../vesper-ast/src/lib.ves); `EX_INDEX`, `EX_ASSIGN`,
  `EX_CLOSURE`, `PAT_BIND` from [AST generators](../vesper-ast/src/generators.ves);
  `PASS_INOUT` from lent_state.
- `ExprNode`, `ArgNode`, `ParamNode`, `FnNode`, `PatNode`,
  `ListRef` from AST; `Stateful`, `Lent`, `Rewrite` from lent_state.
- `add`, `inc`, `n32` from [check-data/util](../vesper-check-data/src/util.ves).

Use the decoded table accessors below:

```vesper
// Decoded AST table projection; mutator names supplied by the actual resolver.
struct Ast {
    exprs: ChunkSeq[ExprNode],
    pats: ChunkSeq[PatNode],
    params: ChunkSeq[Option[ParamNode]],
    fns: ChunkSeq[Option[FnNode]],
    args: ChunkSeq[ArgNode],
    lists: ChunkSeq[Option[ListRef]],
    pool: ChunkSeq[u32],
    mutators: ChunkSeq[u32],
}
fn node_of(in ast: Ast, i: u64) -> Option[FnNode] {
    ast.fns.try_get(widen_u64(n32(i))).unwrap_or(Option::None)
}
fn expr_at(in ast: Ast, i: u32) -> ExprNode {
    ast.exprs.try_get(widen_u64(i)).unwrap_or(ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 })
}
fn pat_at(in ast: Ast, i: u32) -> PatNode {
    ast.pats.try_get(widen_u64(i)).unwrap_or(PatNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0 })
}
fn arg_at(in ast: Ast, i: u32) -> ArgNode {
    ast.args.try_get(widen_u64(i)).unwrap_or(ArgNode { pass: 0, explicit: false, expr: 0, projections: 0 })
}
fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.try_get(widen_u64(list)).unwrap_or(Option::None) {
        Option::Some(r) => match a.pool.try_get(widen_u64(r.first) +% i) {
            Option::Some(v) => v,
            Option::None => u32::MAX,
        },
        Option::None => u32::MAX,
    }
}
fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.try_get(widen_u64(list)).unwrap_or(Option::None) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}
fn mutates_receiver(in ast: Ast, name: u32) -> bool {
    contains(in ast.mutators.as_slice(), name)
}
```

Then copy the actual lent_state functions in order: `contains`,
`stateful_argument`, `owner_of`, `stateful_param`,
`is_stateful_function`, `within_closure`, `binds_within`,
`uses_are_direct`, `root_of`, `note_write`,
`changed_captures`, `find_lent`, `changing`.
In `binds_within` only, use
`ast.params.try_get(i).unwrap_or(Option::None)` in place of the
arena/slab lookup. All of the other decision bodies stay unchanged.

The proof imports the real emitted module, including the fuel entries,
and audits its named theorems. Append the following fixture to the
same projected Vesper unit to replay the concrete boundary.
It returns 42 on the evaluator, JIT and Linux x86-64 native execution.

```vesper
fn ex(kind: u8, start: u32, end: u32, a: u32, b: u32, c: u32) -> ExprNode {
    ExprNode { kind, start, end, a, b, c, d: 0, e: 0 }
}
fn empty_ast() -> Ast {
    Ast { exprs: ChunkSeq::new[ExprNode](), pats: ChunkSeq::new[PatNode](),
        params: ChunkSeq::new[Option[ParamNode]](), fns: ChunkSeq::new[Option[FnNode]](),
        args: ChunkSeq::new[ArgNode](), lists: ChunkSeq::new[Option[ListRef]](),
        pool: ChunkSeq::new[u32](), mutators: ChunkSeq::new[u32]() }
}
fn fixture() -> Ast {
    let mut a = empty_ast();
    a.exprs.push(ex(2, 11, 12, 10, 0, 0));
    a.exprs.push(ex(7, 12, 13, 0, 0, 0));
    a.exprs.push(ex(8, 13, 14, 1, 0, 0));
    a.exprs.push(ex(2, 14, 15, 20, 0, 0));
    a.exprs.push(ex(2, 15, 16, 30, 0, 0));
    a.exprs.push(ex(2, 16, 17, 40, 0, 0));
    a.exprs.push(ex(2, 80, 81, 50, 0, 0));
    a.exprs.push(ex(2, 18, 19, 60, 0, 0));
    a.exprs.push(ex(7, 20, 21, 7, 99, 0));
    a.exprs.push(ex(12, 22, 23, 0, 2, 0));
    a.exprs.push(ex(12, 24, 25, 0, 4, 0));
    a.exprs.push(ex(12, 26, 27, 0, 5, 0));
    a.exprs.push(ex(12, 80, 82, 0, 6, 0));
    a.exprs.push(ex(6, 28, 29, 8, 0, 0));
    a.exprs.push(ex(2, 1, 2, 100, 0, 0));
    a.exprs.push(ex(15, 10, 70, 0, 0, 0));
    a.exprs.push(ex(6, 1, 75, 14, 0, 1));
    a.exprs.push(ex(7, 2, 3, 0, 101, 0));
    a.exprs.push(ex(6, 2, 75, 17, 0, 1));
    a.exprs.push(ex(12, 30, 31, 0, 2, 0));
    a.exprs.push(ex(2, 34, 35, 70, 0, 0));
    a.pats.push(PatNode { kind: 2, start: 10, end: 11, a: 30, b: 0, c: 0 });
    a.params.push(Option::Some(ParamNode { name: 40, pass: 0, projections: 0, projection_passes: 0, ty: 0, start: 69, end: 70 }));
    a.fns.push(Option::Some(FnNode { name: 100, fip: false, generics: 0, params: 0, result: 0, effects: 0, body: 15, start: 0, end: 100 }));
    a.args.push(ArgNode { pass: 1, explicit: true, expr: 3, projections: 0 });
    a.args.push(ArgNode { pass: 0, explicit: true, expr: 20, projections: 0 });
    a.args.push(ArgNode { pass: 1, explicit: true, expr: 15, projections: 0 });
    a.lists.push(Option::Some(ListRef { first: 0, len: 2 }));
    a.lists.push(Option::Some(ListRef { first: 2, len: 1 }));
    a.pool.push(0); a.pool.push(1); a.pool.push(2);
    a.mutators.push(99);
    a
}
fn rewrite_fixture() -> Rewrite {
    let mut r = Rewrite { params: ChunkSeq::new[Stateful](), lent: ChunkSeq::new[Lent](),
        changed: ChunkSeq::new[u32](), allowed: ChunkSeq::new[u32](), renamed: ChunkSeq::new[u32](), fresh: 7 };
    r.params.push(Stateful { func: 0, func_name: 100, index: 0, name: 200, method: false });
    r.params.push(Stateful { func: 0, func_name: 101, index: 1, name: 201, method: true });
    r
}
fn main() -> i32 {
    let mut a = fixture();
    let closure = expr_at(in a, 15);
    if root_of(in a, 2) != Option::Some(10) || root_of(in a, 999).is_some() { return 1; }
    if !binds_within(in a, 30, 10, 70) || !binds_within(in a, 40, 10, 70) || binds_within(in a, 40, 10, 69) { return 2; }
    let changed = changed_captures(in a, closure);
    if changed.len() != 3 || changed.try_get(2) != Option::Some(60) || changed.try_get(0) != Option::Some(10) || changed.try_get(1) != Option::Some(20) { return 3; }
    let mut r = rewrite_fixture();
    if stateful_argument(in a, in r, expr_at(in a, 16), 0) != Option::Some(0) { return 4; }
    if stateful_argument(in a, in r, expr_at(in a, 18), 0) != Option::Some(1) || stateful_argument(in a, in r, expr_at(in a, 18), 1).is_some() { return 5; }
    if !uses_are_direct(in a, inout r) { return 6; }
    find_lent(in a, inout r);
    if r.fresh != 9 || r.lent.len() != 2 || r.changed.len() != 6 { return 7; }
    let first = r.lent.try_get(0).unwrap_or(Lent { id: 0, start: 0, end: 0, first: 0, count: 0, number: 0 });
    let second = r.lent.try_get(1).unwrap_or(first);
    if first.id != 15 || first.first != 0 || first.count != 3 || first.number != 7 || second.id != 15 || second.first != 3 || second.count != 3 || second.number != 8 { return 8; }
    if changing(in r, 10, 30, 31, 999) != Option::Some(1) || changing(in r, 10, 30, 31, 15).is_some() || changing(in r, 50, 30, 31, 999).is_some() { return 9; }
    r.lent.push(Lent { id: 99, start: 20, end: 40, first: 0, count: 1, number: 9 });
    if changing(in r, 10, 30, 31, 999) != Option::Some(2) || changing(in r, 10, 30, 45, 999) != Option::Some(1) || changing(in r, 20, 30, 31, 999) != Option::Some(1) { return 10; }
    a.exprs.push(ex(2, 90, 91, 100, 0, 0));
    let mut other = rewrite_fixture();
    if uses_are_direct(in a, inout other) { return 11; }
    42
}
```

Each source substitution changes the named kernel observation and
rejects the original fixture at the first affected case.

| Source substitution | Observation | Expected native case |
| --- | --- | ---: |
| Refuse index roots | `observed_root` | 1 |
| Include upper binding endpoint | `observed_half_open` | 2 |
| Bypass duplicate exclusion | `observed_capture_order` | 3 |
| Ignore closure end | `observed_capture_order` | 3 |
| Omit method receiver offset | `observed_method_argument` | 5 |
| Use strict latest-start comparison | `observed_tie` | 9 |
| Admit an unlisted stateful function reference | `observed_bare_refused` | 11 |
| Omit receiver-mutation writes | `observed_capture_order` | 3 |
| Bypass local binding exclusion | `observed_capture_order` | 3 |
| Select non-inout arguments instead of inout | `observed_capture_order` | 3 |

## Actual source consumer controls

Each independent Vesper module below returns 42. The actual emitted
Lean module has a `Vesper.main = 42` theorem checked by the kernel.
The generated lambdas explicitly receive their captured environment;
the local declared inside the closure is not a capture. These examples
do not establish a general rewrite theorem.

### field capture

```vesper
struct Pair { x: u64, y: u64 }
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
pub fn main() -> u64 {
  let mut p = Pair { x: 0, y: 9 };
  let r = twice(inout |v:u64| { p.x = p.x +% v; p.x });
  if p.y == 9 { p.x } else { 0 }
}
```

### arg capture

```vesper
fn add_to(inout total: u64, amount: u64) { total = total +% amount; }
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
pub fn main() -> u64 {
  let mut total = 0u64;
  let r = twice(inout |v:u64| { add_to(inout total, v); total });
  total
}
```

### local exclusion

```vesper
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
pub fn main() -> u64 {
  let mut total = 0u64;
  let r = twice(inout |v:u64| { let mut local = v; local = local +% 1; total = total +% (local -% 1); total });
  total
}
```

### scope forward

```vesper
fn twice(inout f: fn(u64) -> u64) -> u64 { let a = f(20); f(22) }
fn forward(inout f: fn(u64) -> u64) -> u64 { twice(inout f) }
pub fn main() -> u64 { let mut t = 0u64; let r = forward(inout |x:u64| { t = t +% x; t }); t }
```
