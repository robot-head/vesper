# Modular caller source summary complete-state fixture

Copy the exact Vesper code block to Summary.ves. The independent complete-state
expectations exercise the actual projected apply_function body. See
[CallSummaryProof.md](CallSummaryProof.md) for the exact source locks, adapters,
normal emission and mutation replay. The expected result is 42.

```vesper
const V_UNKNOWN: u64 = 5;

const V_PRODUCT: u64 = 7;

const V_LITERAL: u64 = 3;

const MAX_KIDS: u64 = 256;

const MAX_STORE: u64 = 65536;

pub const ABSENT_CHILD: u32 = 4294967295;

pub fn none() -> u32 { ABSENT_CHILD }

copy struct Val {
    kind: u64,
    width: u64,
    at: u64,
}

copy struct Local {
    name: u32,
    val: Val,
}

copy struct Step {
    label: u32,
    index: u64,
}

struct Prover {
    loan_path: ChunkSeq[u64],
    kids: ChunkSeq[Val],
    labels: ChunkSeq[u32],
    pending_kids: ChunkSeq[Val],
    pending_labels: ChunkSeq[u32],
    fuel: u64,
    declined: bool,
    dirty: bool,
    posts: ChunkSeq[Post],
    unpacking: ChunkSeq[u32],
    fresh: u64,
    seen_pre: ChunkSeq[Local],
    seen_post: ChunkSeq[Local],
    seen_checks: ChunkSeq[u64],
}

struct Frame {
    locals: ChunkSeq[Local],
    reach: u64,
}

fn unknown() -> Val {
    Val { kind: V_UNKNOWN, width: 0, at: 0 }
}

fn lookup(in locals: Slice[Local], name: u32) -> u64 {
    let mut i = locals.len();
    while i != 0 {
        i = i -% 1;
        if let Option::Some(l) = locals.try_get(i) {
            if l.name == name {
                return i;
            }
        }
    }
    locals.len()
}

fn restore(inout target: ChunkSeq[Local], in saved: Slice[Local]) {
    target.clear();
    for i in 0..saved.len() {
        if let Option::Some(l) = saved.try_get(i) {
            target.push(l);
        }
    }
}

fn copy_locals(in source: Slice[Local]) -> ChunkSeq[Local] {
    let mut copy = ChunkSeq::new[Local]();
    for i in 0..source.len() {
        if let Option::Some(l) = source.try_get(i) {
            copy.push(l);
        }
    }
    copy
}

fn spend(inout p.{declined, fuel}: Prover) -> bool {
    if p.fuel == 0 {
        p.declined = true;
        return false;
    }
    p.fuel = p.fuel -% 1;
    true
}

fn abandon_product(inout p.{pending_kids, pending_labels}: Prover, mark: u64) -> Val {
    p.pending_kids.truncate(mark);
    p.pending_labels.truncate(mark);
    unknown()
}

fn make_product(inout p.{kids, labels, pending_kids, pending_labels}: Prover, mark: u64) -> Val {
    let end = p.pending_kids.len();
    let width = end -% mark;
    if width == 0 || width > MAX_KIDS || p.kids.len() > MAX_STORE {
        return abandon_product(inout p, mark);
    }
    let at = p.kids.len();
    p.kids.extend(in p.pending_kids[mark..end]);
    p.labels.extend(in p.pending_labels[mark..end]);
    p.pending_kids.truncate(mark);
    p.pending_labels.truncate(mark);
    Val { kind: V_PRODUCT, width, at }
}

fn kid(in p: Prover, v: Val, index: u64) -> Val {
    if v.kind != V_PRODUCT || index >= v.width {
        return unknown();
    }
    p.kids.try_get(v.at +% index).unwrap_or(unknown())
}

fn kid_index(in p: Prover, v: Val, step: Step) -> u64 {
    if v.kind != V_PRODUCT {
        return MAX_STORE;
    }
    if step.label == none() {
        // A position names an element of a tuple or array, never a field.
        if v.width != 0 && p.labels.try_get(v.at) != Option::Some(none()) {
            return MAX_STORE;
        }
        return step.index;
    }
    for i in 0..v.width {
        if p.labels.try_get(v.at +% i) == Option::Some(step.label) {
            return i;
        }
    }
    MAX_STORE
}

fn project(in p: Prover, v: Val, in steps: Slice[Step]) -> Val {
    let mut current = v;
    for i in 0..steps.len() {
        let step = steps.try_get(i).unwrap_or(Step { label: none(), index: 0 });
        current = kid(in p, current, kid_index(in p, current, step));
    }
    current
}

fn update(inout p: Prover, v: Val, in steps: ChunkSeq[Step], at: u64, new: Val) -> Val {
    if at == steps.len() {
        return new;
    }
    let step = steps.try_get(at).unwrap_or(Step { label: none(), index: 0 });
    let index = kid_index(in p, v, step);
    let old = kid(in p, v, index);
    if old.kind == V_UNKNOWN {
        return unknown();
    }
    let renewed = update(inout p, old, in steps, at +% 1, new);
    if renewed.kind == V_UNKNOWN {
        return unknown();
    }
    let mark = p.pending_kids.len();
    for i in 0..v.width {
        let child = if i == index { renewed } else { kid(in p, v, i) };
        p.pending_kids.push(child);
        p.pending_labels.push(p.labels.try_get(v.at +% i).unwrap_or(none()));
    }
    make_product(inout p, mark)
}

// Contracts in source_proof retain the symbolic slot and the ordinal
// of each projection within its parent. Distinct source spellings do
// not establish separation. A proper prefix still overlaps.
pub fn update_competes(left: u64, right: u64, left_writes: bool, right_writes: bool) -> bool {
    left == right && (left_writes || right_writes)
}

pub fn update_shared_prefix(overlap: bool, left: u64, right: u64) -> bool {
    overlap && left == right
}

// Product children and scalar wires are append-only. Rebuilding a
// disjoint sibling preserves the original child's version.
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


pub const EX_NAME: u8 = 2;

pub const EX_FIELD: u8 = 7;

pub const EX_LITERAL: u8 = 1;

pub const LIT_INT: u8 = 1;

pub const EX_INDEX: u8 = 8;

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

pub copy struct Lit {
    kind: u8,
    neg: bool,
    bits: u64,
    hi: u64,
}

pub copy struct ArgNode {
    pass: u8,
    explicit: bool,
    expr: u32,
    // A flat list alternating passing modes and lists of field symbols.
    projections: u32,
}

struct Ast {
    exprs: ChunkSeq[ExprNode],
    lits: ChunkSeq[Lit],
    params: ChunkSeq[ParamNode],
    args: ChunkSeq[ArgNode],
    lists: ChunkSeq[ListRef],
    pool: ChunkSeq[u32],
    types: ChunkSeq[TypeFixture],
    evaluations: ChunkSeq[EvaluationFixture],
    followed: bool,
    invariant: bool,
    self_name: u32,
}

// Fixture row adapter: same complete finite zero-based AST row reads and missing defaults.
fn expr_at(in a: Ast, i: u32) -> ExprNode {
    a.exprs.try_get(widen_u64(i)).unwrap_or(ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 })
}

fn lit_at(in a: Ast, i: u32) -> Lit {
    a.lits.try_get(widen_u64(i)).unwrap_or(Lit { kind: 0, neg: false, bits: 0, hi: 0 })
}

copy struct ContractLoan {
    slot: u64,
    first: u64,
    count: u64,
    writes: bool,
}

fn place_root(in a: Ast, id: u32, inout steps: ChunkSeq[Step]) -> u32 {
    let e = expr_at(in a, id);
    if e.kind == EX_NAME {
        return e.a;
    }
    if let Option::Some(step) = place_step(in a, e) {
        let root = place_root(in a, e.a, inout steps);
        steps.push(step);
        return root;
    }
    none()
}

fn place_step(in a: Ast, e: ExprNode) -> Option[Step] {
    if e.kind == EX_FIELD {
        return Option::Some(Step { label: e.b, index: 0 });
    }
    if e.kind == EX_INDEX {
        let position = expr_at(in a, e.b);
        if position.kind == EX_LITERAL {
            let lit = lit_at(in a, position.a);
            if lit.kind == LIT_INT && !lit.neg && lit.hi == 0 && lit.bits < MAX_KIDS {
                return Option::Some(Step { label: none(), index: lit.bits });
            }
        }
    }
    Option::None
}

fn read_place(in a: Ast, in p: Prover, in fr: Frame, id: u32) -> Val {
    let mut steps = ChunkSeq::new[Step]();
    let root = place_root(in a, id, inout steps);
    if root == none() {
        return unknown();
    }
    match fr.locals.try_get(lookup(in fr.locals.as_slice(), root)) {
        Option::Some(l) => project(in p, l.val, in steps.as_slice()),
        Option::None => unknown(),
    }
}

fn separate_loans(in path: Slice[u64], prior: ContractLoan, next: ContractLoan) -> bool {
    let mut overlap = update_competes(prior.slot, next.slot, prior.writes, next.writes);
    for i in 0..prior.count {
        if !overlap || i == next.count {
            break;
        }
        let left = match path.try_get(prior.first +% i) {
            Option::Some(value) => value,
            Option::None => return false,
        };
        let right = match path.try_get(next.first +% i) {
            Option::Some(value) => value,
            Option::None => return false,
        };
        overlap = update_shared_prefix(overlap, left, right);
    }
    !overlap
}

fn call_places(
    in a: Ast,
    inout p: Prover,
    in fr: Frame,
    args: Slice[ArgNode],
    in old: Slice[Local],
    in moved: Slice[bool],
) -> bool {
    let mut loans = ChunkSeq::new[ContractLoan]();
    p.loan_path.clear();
    for i in 0..old.len() {
        let arg = match args.try_get(i) {
            Option::Some(v) => v,
            Option::None => return false,
        };
        let writes = moved.try_get(i).unwrap_or(true);
        let mut steps = ChunkSeq::new[Step]();
        let root = place_root(in a, arg.expr, inout steps);
        if root == none() && !writes {
            continue;
        }
        let slot = lookup(in fr.locals, root);
        let mut value = match fr.locals.try_get(slot) {
            Option::Some(l) => l.val,
            Option::None => return false,
        };
        let first = p.loan_path.len();
        for j in 0..steps.len() {
            let step = match steps.try_get(j) {
                Option::Some(v) => v,
                Option::None => return false,
            };
            let index = kid_index(in p, value, step);
            value = kid(in p, value, index);
            if value.kind == V_UNKNOWN {
                return false;
            }
            p.loan_path.push(index);
        }
        if writes {
            let saved = match old.try_get(i) {
                Option::Some(l) => l.val,
                Option::None => return false,
            };
            if !update_same_version(
                saved.kind,
                saved.width,
                saved.at,
                value.kind,
                value.width,
                value.at,
            ) {
                return false;
            }
        }
        let next = ContractLoan { slot: slot, first: first, count: steps.len(), writes: writes };
        for j in 0..loans.len() {
            let prior = match loans.try_get(j) {
                Option::Some(l) => l,
                Option::None => return false,
            };
            if !spend(inout p) || !separate_loans(in p.loan_path.as_slice(), prior, next) {
                return false;
            }
        }
        loans.push(next);
    }
    true
}


const KIND_BOOL: u64 = 0;
const KIND_UNSIGNED: u64 = 1;
const KIND_SIGNED: u64 = 2;
const V_UNIT: u64 = 4;
const V_OPAQUE: u64 = 8;
const PRED_NONE: u64 = 0;
const PRED_OK: u64 = 1;
const PRED_BAD: u64 = 2;
const PRODUCT_DEPTH: u64 = 6;
const CELL_ARGS: u64 = 1;
const CELL_LABEL: u32 = 4294967294;
const CONTENDED_LABEL: u32 = 4294967293;
enum TyPass: _ { In = 0, Inout = 1, Sink = 2, Out = 3, Escrow = 4 }
copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}
copy struct FnNode {
    name: u32,
    fip: bool,
    generics: u32,
    params: u32,
    result: u32,
    effects: u32,
    body: u32,
    start: u32,
    end: u32,
}
copy struct Shape {
    kind: u64,
    width: u64,
}
copy struct Pred {
    // 0 none, 1 well-formed, 2 malformed.
    state: u64,
    binder: u32,
    expr: u32,
    shape: Shape,
    ty: u32,
}
copy struct Post {
    name: u32,
    slot: u64,
    pred: Pred,
}
copy struct ListRef { first: u32, len: u32 }
copy struct TypeFixture {
    shape: Shape, pre: u64, post: u64, erased: bool, refined: bool,
    unit: bool, allow_fields: bool, allow_pre: bool, allow_post: bool,
    fresh: Val, fresh_valid: bool,
}
copy struct EvaluationFixture { expr: u32, value: Val, alter: u32, new: Val }
fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}
fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => a.pool.try_get(widen_u64(r.first) +% i).unwrap_or(none()),
        Option::None => none(),
    }
}
fn type_row(in a: Ast, ty: u32) -> TypeFixture {
    a.types.try_get(widen_u64(ty)).unwrap_or(TypeFixture {
        shape: Shape { kind: V_UNKNOWN, width: 0 }, pre: PRED_BAD, post: PRED_BAD,
        erased: false, refined: false, unit: false, allow_fields: false,
        allow_pre: false, allow_post: false, fresh: unknown(), fresh_valid: false,
    })
}
fn before(in a: Ast, ty: u32) -> u32 { ty }
fn after(in a: Ast, ty: u32) -> u32 { ty +% 2147483648 }
fn pred_of(in a: Ast, written: u32) -> Pred {
    let post = written >= 2147483648;
    let ty = if post { written -% 2147483648 } else { written };
    let r = type_row(in a, ty);
    Pred { state: if post {r.post} else {r.pre}, binder: none(), expr: none(), shape: r.shape, ty }
}
fn erased(in a: Ast, ty: u32) -> bool { type_row(in a, ty).erased }
fn refined_update(in a: Ast, ty: u32) -> bool { type_row(in a, ty).refined }
fn type_shape(in a: Ast, ty: u32) -> Shape { type_row(in a, ty).shape }
fn unit_type(in a: Ast, ty: u32) -> bool { type_row(in a, ty).unit }
fn followed_row(in a: Ast, f: FnNode, may_fail: bool) -> bool { let _ = f; let _ = may_fail; a.followed }
fn untyped_self(in a: Ast, pm: ParamNode) -> bool { pm.name == a.self_name && pm.ty == none() }
fn obligation_within(in a: Ast, start: u32, end: u32) -> bool { let _ = start; let _ = end; false }
fn settle(in a: Ast, inout p: Prover, v: Val, written: u32, depth: u64) -> Val {
    let _ = written; let _ = depth; v
}
fn evaluate(in a: Ast, inout p: Prover, inout fr: Frame, in entry: ChunkSeq[Local],
    id: u32, want: Shape, depth: u64) -> Val {
    let _ = want; let _ = depth;
    for i in 0..a.evaluations.len() {
        if let Option::Some(e) = a.evaluations.try_get(i) {
            if e.expr == id {
                if e.alter != none() {
                    let mut steps = ChunkSeq::new[Step]();
                    let root = place_root(in a, e.alter, inout steps);
                    let slot = lookup(in fr.locals.as_slice(), root);
                    if let Option::Some(holder) = fr.locals.try_get(slot) {
                        let whole = update(inout p, holder.val, in steps, 0, e.new);
                        if whole.kind == V_UNKNOWN || !fr.locals.try_set(slot, Local { name: holder.name, val: whole }) { return unknown(); }
                    } else { return unknown(); }
                }
                return e.value;
            }
        }
    }
    read_place(in a, in p, in fr, id)
}
fn fresh_typed(in a: Ast, inout p: Prover, written: u32, depth: u64) -> Val {
    let _ = depth;
    let row = type_row(in a, written);
    p.fresh = p.fresh +% 1;
    if row.fresh_valid {row.fresh} else {unknown()}
}
fn assume_fields(in a: Ast, inout p: Prover, reach: u64, v: Val, written: u32, depth: u64) -> bool {
    let _ = reach; let _ = v; let _ = depth;
    type_row(in a, written).allow_fields
}
fn check(in a: Ast, inout p: Prover, reach: u64, in pred: Pred, value: Val, in old: ChunkSeq[Local], start: u32, end: u32) -> bool {
    let _ = reach; let _ = value; let _ = start; let _ = end;
    p.seen_checks.push(1);
    p.seen_pre.extend(in old.as_slice());
    type_row(in a, pred.ty).allow_pre
}
fn check_option(in a: Ast, inout p: Prover, reach: u64, v: Val, written: u32, in old: ChunkSeq[Local], start: u32, end: u32) -> bool {
    let _ = reach; let _ = v; let _ = written; let _ = start; let _ = end;
    p.seen_checks.push(2); true
}
fn assume_pred(in a: Ast, inout p: Prover, reach: u64, in pred: Pred, value: Val, in old: ChunkSeq[Local]) -> bool {
    let _ = reach; let _ = value;
    p.seen_checks.push(3);
    p.seen_post.extend(in old.as_slice());
    type_row(in a, pred.ty).allow_post
}
fn keeps_field_invariant(in a: Ast, inout p: Prover, reach: u64, in steps: Slice[Step], value: Val, e: ExprNode) -> bool {
    let _ = reach; let _ = value; let _ = e; a.invariant
}
fn exclusive_cell(in p: Prover, v: Val) -> bool { is_cell(in p, v) && p.labels.try_get(v.at) == Option::Some(CELL_LABEL) }
fn fresh_val(inout p: Prover, s: Shape) -> Val {
    p.fresh = p.fresh +% 1; Val { kind: s.kind, width: s.width, at: 1000 +% p.fresh }
}
fn cell_of(inout p: Prover, content: Val, label: u32) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(content);
    p.pending_labels.push(label);
    make_product(inout p, mark)
}
fn scalar_body(in a: Ast, inout p: Prover, in args: ChunkSeq[Local], id: u32, depth: u64) -> bool {
    let _ = id; let _ = depth; false
}
fn constrain_call(inout p: Prover, name: u32, in args: Slice[Local], result: Val, reach: u64) -> Option[bool] {
    let _ = name; let _ = result; let _ = reach;
    Option::Some(true)
}
fn assume_option(in a: Ast, inout p: Prover, reach: u64, v: Val, written: u32, in old: ChunkSeq[Local]) -> bool {
    let _ = reach; let _ = v; let _ = written; true
}
fn unit() -> Val {
    Val { kind: V_UNIT, width: 0, at: 0 }
}

fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}

fn same_shape(a: Shape, b: Shape) -> bool {
    a.kind == b.kind && a.width == b.width
}

fn shape_of(v: Val) -> Shape {
    shape(v.kind, v.width)
}

fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
}

fn leaf(s: Shape) -> bool {
    typed(s) || s.kind == V_OPAQUE
}

fn supported(s: Shape) -> bool {
    leaf(s) || s.kind == V_PRODUCT
}

fn compatible(v: Val, s: Shape) -> bool {
    if s.kind == V_PRODUCT {
        return v.kind == V_PRODUCT;
    }
    same_shape(shape_of(v), s)
}

fn concrete(in p: Prover, v: Val) -> bool {
    let mut budget = MAX_STORE;
    concrete_at(in p, v, inout budget)
}

fn concrete_at(in p: Prover, v: Val, inout budget: u64) -> bool {
    if budget == 0 {
        return false;
    }
    budget = budget -% 1;
    if v.kind == V_PRODUCT {
        for i in 0..v.width {
            if !concrete_at(in p, kid(in p, v, i), inout budget) {
                return false;
            }
        }
        return true;
    }
    leaf(shape_of(v))
}

fn post_slot(in p: Prover, slot: u64) -> bool {
    for i in 0..p.posts.len() {
        if let Option::Some(post) = p.posts.try_get(i) {
            if post.slot == slot {
                return true;
            }
        }
    }
    false
}

fn is_unpacking(in p: Prover, root: u32) -> bool {
    for i in 0..p.unpacking.len() {
        if p.unpacking.try_get(i) == Option::Some(root) {
            return true;
        }
    }
    false
}

fn is_cell(in p: Prover, v: Val) -> bool {
    v.kind == V_PRODUCT
        && v.width == CELL_ARGS
        && (p.labels.try_get(v.at) == Option::Some(CELL_LABEL)
            || p.labels.try_get(v.at) == Option::Some(CONTENDED_LABEL))
}

fn has_cell(in p: Prover, v: Val, depth: u64) -> bool {
    if v.kind != V_PRODUCT {
        return false;
    }
    if depth >= PRODUCT_DEPTH {
        return true;
    }
    if is_cell(in p, v) {
        return true;
    }
    for i in 0..v.width {
        if has_cell(in p, kid(in p, v, i), depth +% 1) {
            return true;
        }
    }
    false
}

fn reaches_unpacking(in a: Ast, in p: Prover, id: u32) -> bool {
    let mut e = expr_at(in a, id);
    while e.kind != EX_NAME {
        if let Option::None = place_step(in a, e) {
            return false;
        }
        e = expr_at(in a, e.a);
    }
    e.a != none() && is_unpacking(in p, e.a)
}

fn contend(inout p: Prover, v: Val, depth: u64) -> Val {
    if !has_cell(in p, v, depth) {
        return v;
    }
    if depth >= PRODUCT_DEPTH {
        return unknown();
    }
    if is_cell(in p, v) {
        // Its content is already unknowable: no read ever uses the old term.
        if !exclusive_cell(in p, v) {
            return v;
        }
        let renewed = fresh_val(inout p, shape_of(kid(in p, v, 0)));
        if renewed.kind == V_UNKNOWN {
            return unknown();
        }
        return cell_of(inout p, renewed, CONTENDED_LABEL);
    }
    let mark = p.pending_kids.len();
    for i in 0..v.width {
        let item = contend(inout p, kid(in p, v, i), depth +% 1);
        if item.kind == V_UNKNOWN {
            return abandon_product(inout p, mark);
        }
        p.pending_kids.push(item);
        p.pending_labels.push(p.labels.try_get(v.at +% i).unwrap_or(none()));
    }
    make_product(inout p, mark)
}

fn apply_function(
    in a: Ast,
    inout p: Prover,
    inout fr: Frame,
    in entry: ChunkSeq[Local],
    e: ExprNode,
    f: FnNode,
    owner: u32,
    receiver: u32,
    depth: u64,
) -> Val {
    let mut params = ChunkSeq::new[ParamNode]();
    for i in 0..list_len(in a, f.params) {
        let mut pm = match a.params.try_get(widen_u64(list_at(in a, f.params, i))) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        if i == 0 && owner != none() && untyped_self(in a, pm) {
            pm.ty = owner;
        }
        params.push(pm);
    }
    let mut passed = ChunkSeq::new[ArgNode]();
    if receiver != none() {
        let pass = match params.try_get(0) {
            Option::Some(pm) => pm.pass,
            Option::None => return unknown(),
        };
        passed.push(ArgNode { pass, explicit: false, expr: receiver, projections: 0 });
    }
    for i in 0..list_len(in a, e.c) {
        match a.args.try_get(widen_u64(list_at(in a, e.c, i))) {
            Option::Some(v) => passed.push(v),
            Option::None => return unknown(),
        };
    }
    let count = passed.len();
    // A callee that can fail could leave with the caller's values half written.
    if list_len(in a, f.generics) != 0 || !followed_row(in a, f, false) || params.len() != count {
        return unknown();
    }
    let mut old = ChunkSeq::new[Local]();
    let mut moved = ChunkSeq::new[bool]();
    moved.resize(count, false);
    let mut writes = false;
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let arg = match passed.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        // The callee may write the box through this argument while its
        // payload is bound in the arm, and the write-back would then
        // overwrite that write with the arm's stale view.
        if reaches_unpacking(in a, in p, arg.expr) {
            return unknown();
        }
        // A ghost parameter has no runtime value to prove anything about.
        if erased(in a, pm.ty) {
            let site = expr_at(in a, arg.expr);
            if obligation_within(in a, site.start, site.end) {
                return unknown();
            }
            old.push(Local { name: pm.name, val: unit() });
            continue;
        }
        let s = type_shape(in a, before(in a, pm.ty));
        // A fresh or copy value supplies a `sink` parameter unmarked.
        if !supported(s)
            || (pm.pass != arg.pass && !(pm.pass == TyPass::Sink && arg.pass == TyPass::In))
            || (pm.pass != TyPass::In
                && pm.pass != TyPass::Inout
                && pm.pass != TyPass::Out
                && pm.pass != TyPass::Sink)
            || (pm.pass == TyPass::Inout && refined_update(in a, pm.ty))
        {
            return unknown();
        }
        if pm.pass == TyPass::Out {
            // A destination has no value before the call, and no condition.
            if pred_of(in a, before(in a, pm.ty)).state != PRED_NONE {
                return unknown();
            }
            old.push(Local { name: pm.name, val: unknown() });
            let _ = moved.try_set(i, true);
            continue;
        }
        let mut value = unknown();
        if pm.pass == TyPass::Inout {
            writes = true;
            value = read_place(in a, in p, in fr, arg.expr);
        } else {
            value = evaluate(in a, inout p, inout fr, in entry, arg.expr, s, depth);
            if p.declined {
                return unknown();
            }
            value = settle(in a, inout p, value, before(in a, pm.ty), 0);
        }
        if !compatible(value, s) || !concrete(in p, value) {
            return unknown();
        }
        old.push(Local { name: pm.name, val: value });
        let _ = moved.try_set(i, pm.pass == TyPass::Inout);
    }
    // A later argument may have written a cell that an earlier one lends, so
    // each lent place is read again once every argument has run.
    for i in 0..count {
        let arg = match passed.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let held = old.try_get(i).unwrap_or(Local { name: none(), val: unknown() });
        if arg.pass == TyPass::In && has_cell(in p, held.val, 0) {
            let current = read_place(in a, in p, in fr, arg.expr);
            if current.kind == V_UNKNOWN || current.kind != held.val.kind {
                return unknown();
            }
            let renewed = Local { name: held.name, val: current };
            if !old.try_set(i, renewed) {
                return unknown();
            }
        }
    }
    if writes
        && !call_places(
            in a,
            inout p,
            in fr,
            in passed.as_slice(),
            in old.as_slice(),
            in moved.as_slice(),
        )
    {
        return unknown();
    }
    // Every precondition sees the same snapshot of the arguments.
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let pre = pred_of(in a, before(in a, pm.ty));
        if pre.state == PRED_BAD {
            return unknown();
        }
        if pre.state == PRED_OK {
            let value = old.try_get(i).unwrap_or(Local { name: none(), val: unknown() }).val;
            if !check(in a, inout p, fr.reach, in pre, value, in old, e.start, e.end) {
                return unknown();
            }
        }
        let held = old.try_get(i).unwrap_or(Local { name: none(), val: unknown() }).val;
        if !check_option(
            in a,
            inout p,
            fr.reach,
            held,
            before(in a, pm.ty),
            in old,
            e.start,
            e.end,
        ) {
            return unknown();
        }
    }
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        if erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out) {
            continue;
        }
        let arg = match passed.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let mut steps = ChunkSeq::new[Step]();
        let root = place_root(in a, arg.expr, inout steps);
        let index = lookup(in fr.locals.as_slice(), root);
        let renewed = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
        if renewed.kind == V_UNKNOWN
            || !assume_fields(in a, inout p, fr.reach, renewed, before(in a, pm.ty), 0)
        {
            return unknown();
        }
        let post = pred_of(in a, after(in a, pm.ty));
        if post.state == PRED_BAD {
            return unknown();
        }
        if post.state == PRED_OK
            && !assume_pred(in a, inout p, fr.reach, in post, renewed, in old)
        {
            return unknown();
        }
        // A field handed out as `inout` or `out` must come back satisfying
        // its own predicate, whatever the callee's type promises.
        if !keeps_field_invariant(in a, inout p, fr.reach, in steps.as_slice(), renewed, e) {
            return unknown();
        }
        let holder = match fr.locals.try_get(index) {
            Option::Some(l) => l,
            Option::None => return unknown(),
        };
        let whole = update(inout p, holder.val, in steps, 0, renewed);
        let stored = Local { name: holder.name, val: whole };
        if whole.kind == V_UNKNOWN || !fr.locals.try_set(index, stored) {
            return unknown();
        }
        if post_slot(in p, index) {
            p.dirty = true;
        }
    }
    // A callee holding a shared view can change the cells behind it.
    for i in 0..count {
        let arg = match passed.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let mut steps = ChunkSeq::new[Step]();
        let root = place_root(in a, arg.expr, inout steps);
        if root == none() {
            continue;
        }
        let index = lookup(in fr.locals, root);
        if let Option::Some(holder) = fr.locals.try_get(index) {
            // Only the passed subplace is reachable from the callee.
            let reached = project(in p, holder.val, in steps);
            if reached.kind == V_UNKNOWN {
                return unknown();
            }
            if has_cell(in p, reached, 0) {
                let renewed = contend(inout p, reached, 0);
                let whole = update(inout p, holder.val, in steps, 0, renewed);
                let stored = Local { name: holder.name, val: whole };
                if renewed.kind == V_UNKNOWN
                    || whole.kind == V_UNKNOWN
                    || !fr.locals.try_set(index, stored)
                {
                    return unknown();
                }
                // The callee may have written through the view: a parameter
                // that owes a postcondition has been written.
                if post_slot(in p, index) {
                    p.dirty = true;
                }
            }
        }
    }
    if unit_type(in a, f.result) || erased(in a, f.result) {
        return unit();
    }
    let result = fresh_typed(in a, inout p, f.result, 0);
    if result.kind == V_UNKNOWN {
        return unknown();
    }
    let mut deterministic = typed(shape_of(result));
    for i in 0..count {
        let arg = old.try_get(i).unwrap_or(Local { name: none(), val: unknown() });
        if moved.try_get(i).unwrap_or(true) || !typed(shape_of(arg.val)) {
            deterministic = false;
        }
    }
    // Calls are matched by name, which two methods may share.
    if deterministic
        && owner == none()
        && scalar_body(in a, inout p, in old, f.body, 0)
        && !constrain_call(inout p, f.name, in old.as_slice(), result, fr.reach).unwrap_or(false)
    {
        p.declined = true;
        return unknown();
    }
    let result_pred = pred_of(in a, f.result);
    if result_pred.state == PRED_BAD {
        return unknown();
    }
    if result_pred.state == PRED_OK
        && !assume_pred(in a, inout p, fr.reach, in result_pred, result, in old)
    {
        return unknown();
    }
    if !assume_option(in a, inout p, fr.reach, result, f.result, in old) {
        return unknown();
    }
    result
}

fn summary_writeback(in a: Ast, inout p: Prover, inout fr: Frame, e: ExprNode,
    in params: ChunkSeq[ParamNode], in passed: ChunkSeq[ArgNode], in old: ChunkSeq[Local],
    count: u64) -> Val {
    for i in 0..count {
        let pm = match params.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        if erased(in a, pm.ty) || (pm.pass != TyPass::Inout && pm.pass != TyPass::Out) {
            continue;
        }
        let arg = match passed.try_get(i) {
            Option::Some(v) => v,
            Option::None => return unknown(),
        };
        let mut steps = ChunkSeq::new[Step]();
        let root = place_root(in a, arg.expr, inout steps);
        let index = lookup(in fr.locals.as_slice(), root);
        let renewed = fresh_typed(in a, inout p, before(in a, pm.ty), 0);
        if renewed.kind == V_UNKNOWN
            || !assume_fields(in a, inout p, fr.reach, renewed, before(in a, pm.ty), 0)
        {
            return unknown();
        }
        let post = pred_of(in a, after(in a, pm.ty));
        if post.state == PRED_BAD {
            return unknown();
        }
        if post.state == PRED_OK
            && !assume_pred(in a, inout p, fr.reach, in post, renewed, in old)
        {
            return unknown();
        }
        // A field handed out as `inout` or `out` must come back satisfying
        // its own predicate, whatever the callee's type promises.
        if !keeps_field_invariant(in a, inout p, fr.reach, in steps.as_slice(), renewed, e) {
            return unknown();
        }
        let holder = match fr.locals.try_get(index) {
            Option::Some(l) => l,
            Option::None => return unknown(),
        };
        let whole = update(inout p, holder.val, in steps, 0, renewed);
        let stored = Local { name: holder.name, val: whole };
        if whole.kind == V_UNKNOWN || !fr.locals.try_set(index, stored) {
            return unknown();
        }
        if post_slot(in p, index) {
            p.dirty = true;
        }
    }
    unit()
}

const ARG_ROW_WORDS: u64 = 8;
const FLAG_PRE: u64 = 1;
const FLAG_POST: u64 = 2;
const FLAG_PRE_REFUSE: u64 = 4;
const FLAG_POST_REFUSE: u64 = 8;
const FLAG_FIELDS_REFUSE: u64 = 16;
const FLAG_FRESH_REFUSE: u64 = 32;
const FLAG_ERASED: u64 = 64;
const FLAG_REFINED: u64 = 128;
const FLAG_BAD_POST: u64 = 256;
const FLAG_PRODUCT: u64 = 512;
const FLAG_UNSUPPORTED: u64 = 1024;
const FLAG_BAD_PRE: u64 = 2048;
const OPTION_SHADOW: u64 = 1;
const OPTION_POST_SLOT: u64 = 2;
const OPTION_BAD_EFFECT: u64 = 4;
const OPTION_BAD_INVARIANT: u64 = 8;
const OPTION_GENERIC: u64 = 16;
const OPTION_UNPACKING: u64 = 32;
fn fixture_has(v: u64, flag: u64) -> bool { (v & flag) != 0 }
fn fixture_val(at: u64) -> Val { Val {kind: KIND_UNSIGNED, width: 8, at} }
fn fixture_product(inout p: Prover, a: Val, b: Val, left: u32, right: u32) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(a); p.pending_kids.push(b);
    p.pending_labels.push(left); p.pending_labels.push(right);
    make_product(inout p, mark)
}
fn fixture_p() -> Prover {
    Prover {
        loan_path: ChunkSeq::new[u64](),
        kids: ChunkSeq::new[Val](), labels: ChunkSeq::new[u32](),
        pending_kids: ChunkSeq::new[Val](), pending_labels: ChunkSeq::new[u32](),
        fuel: 20, declined: false, dirty: false,
        posts: ChunkSeq::new[Post](), unpacking: ChunkSeq::new[u32](),
        fresh: 0, seen_pre: ChunkSeq::new[Local](), seen_post: ChunkSeq::new[Local](),
        seen_checks: ChunkSeq::new[u64](),
    }
}
fn fixture_ast(options: u64) -> Ast {
    Ast {
        exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit](),
        params: ChunkSeq::new[ParamNode](), args: ChunkSeq::new[ArgNode](),
        lists: ChunkSeq::new[ListRef](), pool: ChunkSeq::new[u32](),
        types: ChunkSeq::new[TypeFixture](), evaluations: ChunkSeq::new[EvaluationFixture](),
        followed: !fixture_has(options, OPTION_BAD_EFFECT),
        invariant: !fixture_has(options, OPTION_BAD_INVARIANT),
        self_name: none(),
    }
}
fn fixture_expr(inout a: Ast, root: u32, first: u32, second: u32) -> u32 {
    let mut id = wrapping_u32(a.exprs.len());
    a.exprs.push(ExprNode { kind: EX_NAME, start: 0, end: 1, a: root, b: 0, c: 0, d: 0, e: 0 });
    if first != 0 {
        let child = wrapping_u32(a.exprs.len());
        a.exprs.push(ExprNode { kind: EX_FIELD, start: 0, end: 1, a: id, b: first, c: 0, d: 0, e: 0 });
        id = child;
    }
    if second != 0 {
        let child = wrapping_u32(a.exprs.len());
        a.exprs.push(ExprNode { kind: EX_FIELD, start: 0, end: 1, a: id, b: second, c: 0, d: 0, e: 0 });
        id = child;
    }
    id
}
fn fixture_type(flags: u64, v: Val) -> TypeFixture {
    TypeFixture {
        shape: if fixture_has(flags, FLAG_UNSUPPORTED) { shape(V_UNKNOWN,0) }
               else if fixture_has(flags, FLAG_PRODUCT) { shape(V_PRODUCT, 0) }
               else { shape(KIND_UNSIGNED,8) },
        pre: if fixture_has(flags, FLAG_BAD_PRE) { PRED_BAD } else if fixture_has(flags, FLAG_PRE) {PRED_OK} else {PRED_NONE},
        post: if fixture_has(flags, FLAG_BAD_POST) { PRED_BAD } else if fixture_has(flags, FLAG_POST) {PRED_OK} else {PRED_NONE},
        erased: fixture_has(flags, FLAG_ERASED),
        refined: fixture_has(flags, FLAG_REFINED), unit: false,
        allow_fields: !fixture_has(flags,FLAG_FIELDS_REFUSE), allow_pre: !fixture_has(flags,FLAG_PRE_REFUSE),
        allow_post: !fixture_has(flags,FLAG_POST_REFUSE),
        fresh: v, fresh_valid: !fixture_has(flags,FLAG_FRESH_REFUSE),
    }
}
fn fixture_record_val(inout result: ChunkSeq[u64], v: Val) {
    result.push(v.kind); result.push(v.width); result.push(v.at);
}
fn fixture_record_locals(inout result: ChunkSeq[u64], in rows: Slice[Local]) {
    result.push(rows.len());
    for i in 0..rows.len() {
        let row = rows.try_get(i).unwrap_or(Local { name:none(),val:unknown() });
        result.push(widen_u64(row.name)); fixture_record_val(inout result,row.val);
    }
}
fn fixture_record_pool(inout result: ChunkSeq[u64], in kids: Slice[Val], in labels: Slice[u32]) {
    result.push(kids.len());
    for i in 0..kids.len() {
        fixture_record_val(inout result,kids.try_get(i).unwrap_or(unknown()));
        result.push(widen_u64(labels.try_get(i).unwrap_or(none())));
    }
}
fn observe_apply(in rows: Slice[u64], options: u64) -> ChunkSeq[u64] {
    let mut p = fixture_p();
    p.loan_path.push(999);
    p.pending_kids.push(fixture_val(90)); p.pending_labels.push(90);
    let left = fixture_product(inout p, fixture_val(3), fixture_val(4),31,32);
    let right = fixture_product(inout p, fixture_val(5), fixture_val(6),31,32);
    let root1 = fixture_product(inout p,left,right,21,22);
    let left2 = fixture_product(inout p, fixture_val(13), fixture_val(14),31,32);
    let right2 = fixture_product(inout p, fixture_val(15), fixture_val(16),31,32);
    let root2 = fixture_product(inout p,left2,right2,21,22);
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name:10, val:root1 });
    fr.locals.push(Local { name:20, val:root2 });
    if fixture_has(options,OPTION_SHADOW) { fr.locals.push(Local {name:10,val:root2}); }
    if fixture_has(options,OPTION_POST_SLOT) {
        let pred = Pred { state:PRED_OK,binder:none(),expr:none(),shape:shape(KIND_UNSIGNED,8),ty:0 };
        p.posts.push(Post { name:10,slot:0,pred });
    }
    if fixture_has(options,OPTION_UNPACKING) { p.unpacking.push(10); }
    let entry = copy_locals(in fr.locals.as_slice());
    let mut a = fixture_ast(options);
    let count = rows.len() / ARG_ROW_WORDS;
    for i in 0..count {
        let at = i *% ARG_ROW_WORDS;
        let root = wrapping_u32(rows.try_get(at).unwrap_or(0));
        let first = wrapping_u32(rows.try_get(at +% 1).unwrap_or(0));
        let second = wrapping_u32(rows.try_get(at +% 2).unwrap_or(0));
        let pass = wrapping_u8(rows.try_get(at +% 3).unwrap_or(0));
        let arg_pass = wrapping_u8(rows.try_get(at +% 4).unwrap_or(0));
        let flags = rows.try_get(at +% 5).unwrap_or(0);
        let new = rows.try_get(at +% 6).unwrap_or(0);
        let alter = rows.try_get(at +% 7).unwrap_or(0);
        let expr = fixture_expr(inout a,root,first,second);
        let ty = wrapping_u32(a.types.len());
        let fresh = if fixture_has(flags,FLAG_PRODUCT) {right} else {fixture_val(new)};
        a.types.push(fixture_type(flags,fresh));
        a.params.push(ParamNode { name:100 +% wrapping_u32(i), pass, projections:0, projection_passes:0, ty, start:0, end:1 });
        a.args.push(ArgNode { pass:arg_pass, explicit:true, expr, projections:0 });
        if alter != 0 {
            let target = fixture_expr(inout a,10,21,if alter==1 {31} else {32});
            let value = read_place(in a,in p,in fr,expr);
            a.evaluations.push(EvaluationFixture {expr,value,alter:target,new:fixture_val(99)});
        }
    }
    for i in 0..count { a.pool.push(wrapping_u32(i)); }
    a.lists.push(ListRef {first:0,len:wrapping_u32(count)});
    let generic_list = if fixture_has(options,OPTION_GENERIC) {0} else {none()};
    let result_ty = wrapping_u32(a.types.len());
    let mut result_row = fixture_type(0,unit());
    result_row.unit = true;
    a.types.push(result_row);
    let f = FnNode {name:1,fip:false,generics:generic_list,params:0,result:result_ty,effects:0,body:0,start:0,end:1};
    let e = ExprNode {kind:0,start:0,end:1,a:0,b:0,c:0,d:0,e:0};
    let result = apply_function(in a,inout p,inout fr,in entry,e,f,none(),none(),0);
    let mut result_words = ChunkSeq::new[u64]();
    fixture_record_val(inout result_words,result);
    result_words.push(p.fuel); result_words.push(if p.declined {1} else {0}); result_words.push(if p.dirty {1} else {0}); result_words.push(p.fresh);
    result_words.push(p.loan_path.len()); result_words.extend(in p.loan_path.as_slice());
    fixture_record_locals(inout result_words,in fr.locals.as_slice());
    fixture_record_locals(inout result_words,in p.seen_pre.as_slice());
    fixture_record_locals(inout result_words,in p.seen_post.as_slice());
    result_words.push(p.seen_checks.len()); result_words.extend(in p.seen_checks.as_slice());
    fixture_record_pool(inout result_words,in p.kids.as_slice(),in p.labels.as_slice());
    fixture_record_pool(inout result_words,in p.pending_kids.as_slice(),in p.pending_labels.as_slice());
    result_words
}
// disjoint sibling exclusive
fn summary_case_0() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 148] = [4u64, 0u64, 0u64, 19u64, 0u64, 1u64, 2u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 18u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 6u64, 1u64, 2u64, 1u64, 2u64, 3u64, 3u64, 20u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 101u64, 32u64, 7u64, 2u64, 16u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// distinct roots exclusive
fn summary_case_1() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(20u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 148] = [4u64, 0u64, 0u64, 19u64, 0u64, 0u64, 2u64, 4u64, 0u64, 0u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 18u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 6u64, 1u64, 2u64, 1u64, 2u64, 3u64, 3u64, 20u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 101u64, 31u64, 1u64, 8u64, 14u64, 32u64, 7u64, 2u64, 16u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// duplicate late same leaf
fn summary_case_2() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(102u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 80] = [5u64, 0u64, 0u64, 18u64, 0u64, 0u64, 0u64, 6u64, 0u64, 0u64, 0u64, 1u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// ancestor and descendant
fn summary_case_3() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(0u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(515u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 77] = [5u64, 0u64, 0u64, 19u64, 0u64, 0u64, 0u64, 3u64, 0u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// mutable shared disjoint
fn summary_case_4() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 123] = [4u64, 0u64, 0u64, 19u64, 0u64, 0u64, 1u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// mutable shared overlap
fn summary_case_5() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 78] = [5u64, 0u64, 0u64, 19u64, 0u64, 0u64, 0u64, 4u64, 0u64, 0u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// shared only twice
fn summary_case_6() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 95] = [4u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 3u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 3u64, 0u64, 4u64, 1u64, 2u64, 1u64, 2u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// later argument changes earlier exclusive
fn summary_case_7() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(20u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(1u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 92] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 2u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 99u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// later argument changes disjoint sibling
fn summary_case_8() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(20u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(2u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 139] = [4u64, 0u64, 0u64, 19u64, 0u64, 0u64, 1u64, 4u64, 0u64, 0u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 18u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 13u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 20u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 99u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 99u64, 32u64, 7u64, 2u64, 16u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// sink ordinary in marker
fn summary_case_9() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(2u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 81] = [4u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 1u64, 100u64, 1u64, 8u64, 3u64, 0u64, 2u64, 1u64, 2u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// result_words only
fn summary_case_10() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(3u64);
    rows.push(3u64);
    rows.push(2u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 97] = [4u64, 0u64, 0u64, 20u64, 0u64, 1u64, 1u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 0u64, 1u64, 100u64, 5u64, 0u64, 0u64, 2u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// result_words mixed exclusive
fn summary_case_11() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(3u64);
    rows.push(3u64);
    rows.push(2u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 78] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// pre refusal
fn summary_case_12() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(7u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 87] = [5u64, 0u64, 0u64, 19u64, 0u64, 0u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 0u64, 1u64, 1u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// later pre refusal
fn summary_case_13() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(7u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 97] = [5u64, 0u64, 0u64, 19u64, 0u64, 0u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 0u64, 3u64, 1u64, 2u64, 1u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// post first refusal
fn summary_case_14() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(11u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 107] = [5u64, 0u64, 0u64, 19u64, 0u64, 0u64, 1u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// post second partial publication
fn summary_case_15() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(11u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 132] = [5u64, 0u64, 0u64, 19u64, 0u64, 1u64, 2u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 6u64, 1u64, 2u64, 1u64, 2u64, 3u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// fresh second refusal
fn summary_case_16() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(35u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 123] = [5u64, 0u64, 0u64, 19u64, 0u64, 1u64, 2u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// fields second refusal
fn summary_case_17() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(19u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 123] = [5u64, 0u64, 0u64, 19u64, 0u64, 1u64, 2u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// malformed second post
fn summary_case_18() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(257u64);
    rows.push(101u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 123] = [5u64, 0u64, 0u64, 19u64, 0u64, 1u64, 2u64, 4u64, 0u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 14u64, 20u64, 7u64, 2u64, 10u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 2u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 4u64, 5u64, 1u64, 2u64, 1u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// field invariant refusal
fn summary_case_19() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 8u64);
    let expected: [u64; 87] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 1u64, 2u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 1u64, 100u64, 1u64, 8u64, 3u64, 1u64, 100u64, 1u64, 8u64, 3u64, 3u64, 1u64, 2u64, 3u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// ghost not written
fn summary_case_20() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(64u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 76] = [4u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 1u64, 2u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// shadow latest slot
fn summary_case_21() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 3u64);
    let expected: [u64; 107] = [4u64, 0u64, 0u64, 20u64, 0u64, 0u64, 1u64, 2u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 10u64, 7u64, 2u64, 14u64, 1u64, 100u64, 1u64, 8u64, 13u64, 1u64, 100u64, 1u64, 8u64, 13u64, 3u64, 1u64, 2u64, 3u64, 16u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 14u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// invalid root
fn summary_case_22() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(88u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// bad effect
fn summary_case_23() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 4u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// generic decline
fn summary_case_24() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 16u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// unpacking decline
fn summary_case_25() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 32u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// refined inout decline
fn summary_case_26() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(131u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// wrong pass decline
fn summary_case_27() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(0u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// unsupported pass decline
fn summary_case_28() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(4u64);
    rows.push(4u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// unsupported type decline
fn summary_case_29() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(1027u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// malformed pre decline
fn summary_case_30() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(2049u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 76] = [5u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 2u64, 0u64, 0u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// disjoint cross product paths
fn summary_case_31() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(21u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(100u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(22u64);
    rows.push(31u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(101u64);
    rows.push(0u64);
    rows.push(10u64);
    rows.push(21u64);
    rows.push(32u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(3u64);
    rows.push(102u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 209] = [4u64, 0u64, 0u64, 17u64, 0u64, 1u64, 3u64, 6u64, 0u64, 0u64, 1u64, 0u64, 0u64, 1u64, 2u64, 10u64, 7u64, 2u64, 22u64, 20u64, 7u64, 2u64, 10u64, 9u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 9u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 100u64, 1u64, 8u64, 3u64, 101u64, 1u64, 8u64, 5u64, 102u64, 1u64, 8u64, 4u64, 9u64, 1u64, 2u64, 1u64, 2u64, 1u64, 2u64, 3u64, 3u64, 3u64, 24u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 4u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 101u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 12u64, 21u64, 7u64, 2u64, 16u64, 22u64, 1u64, 8u64, 100u64, 31u64, 1u64, 8u64, 102u64, 32u64, 7u64, 2u64, 20u64, 21u64, 7u64, 2u64, 16u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// whole-root mutable
fn summary_case_32() -> bool {
    let mut rows = ChunkSeq::new[u64]();
    rows.push(10u64);
    rows.push(0u64);
    rows.push(0u64);
    rows.push(1u64);
    rows.push(1u64);
    rows.push(515u64);
    rows.push(100u64);
    rows.push(0u64);
    let got = observe_apply(in rows.as_slice(), 2u64);
    let expected: [u64; 85] = [4u64, 0u64, 0u64, 20u64, 0u64, 1u64, 1u64, 0u64, 2u64, 10u64, 7u64, 2u64, 2u64, 20u64, 7u64, 2u64, 10u64, 1u64, 100u64, 7u64, 2u64, 4u64, 1u64, 100u64, 7u64, 2u64, 4u64, 3u64, 1u64, 2u64, 3u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// zero arguments
fn summary_case_33() -> bool {
    let mut rows = ChunkSeq::new[u64]();

    let got = observe_apply(in rows.as_slice(), 0u64);
    let expected: [u64; 75] = [4u64, 0u64, 0u64, 20u64, 0u64, 0u64, 0u64, 1u64, 999u64, 2u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 10u64, 0u64, 0u64, 0u64, 12u64, 1u64, 8u64, 3u64, 31u64, 1u64, 8u64, 4u64, 32u64, 1u64, 8u64, 5u64, 31u64, 1u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 8u64, 13u64, 31u64, 1u64, 8u64, 14u64, 32u64, 1u64, 8u64, 15u64, 31u64, 1u64, 8u64, 16u64, 32u64, 7u64, 2u64, 6u64, 21u64, 7u64, 2u64, 8u64, 22u64, 1u64, 1u64, 8u64, 90u64, 90u64];
    if got.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if got.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}
fn main() -> i32 {
    if !summary_case_0() { return 100; }
    if !summary_case_1() { return 101; }
    if !summary_case_2() { return 102; }
    if !summary_case_3() { return 103; }
    if !summary_case_4() { return 104; }
    if !summary_case_5() { return 105; }
    if !summary_case_6() { return 106; }
    if !summary_case_7() { return 107; }
    if !summary_case_8() { return 108; }
    if !summary_case_9() { return 109; }
    if !summary_case_10() { return 110; }
    if !summary_case_11() { return 111; }
    if !summary_case_12() { return 112; }
    if !summary_case_13() { return 113; }
    if !summary_case_14() { return 114; }
    if !summary_case_15() { return 115; }
    if !summary_case_16() { return 116; }
    if !summary_case_17() { return 117; }
    if !summary_case_18() { return 118; }
    if !summary_case_19() { return 119; }
    if !summary_case_20() { return 120; }
    if !summary_case_21() { return 121; }
    if !summary_case_22() { return 122; }
    if !summary_case_23() { return 123; }
    if !summary_case_24() { return 124; }
    if !summary_case_25() { return 125; }
    if !summary_case_26() { return 126; }
    if !summary_case_27() { return 127; }
    if !summary_case_28() { return 128; }
    if !summary_case_29() { return 129; }
    if !summary_case_30() { return 130; }
    if !summary_case_31() { return 131; }
    if !summary_case_32() { return 132; }
    if !summary_case_33() { return 133; }
    42
}
```
