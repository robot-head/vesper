# Multi-argument source admission replay

This standalone Vesper source projection exercises the complete actual
`call_places` function with finite AST row adapters, explicit Prover fields,
and independent complete expected states. Copy the exact code block to
`Many.ves`; check, evaluate, JIT and build/execute the program (expected
result 42). See [CallAdmissionProof.md](CallAdmissionProof.md) for the exact
source locks, assumptions, normal emission input and kernel replay.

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

fn fresh_fixture() -> Prover {
    Prover {
        loan_path: ChunkSeq::new[u64](),
        kids: ChunkSeq::new[Val](),
        labels: ChunkSeq::new[u32](),
        pending_kids: ChunkSeq::new[Val](),
        pending_labels: ChunkSeq::new[u32](),
        fuel: 20,
        declined: false,
    }
}

fn leaf(at: u64) -> Val { Val { kind: V_LITERAL, width: 8, at } }

fn product(inout p: Prover, left: Val, right: Val, left_label: u32, right_label: u32) -> Val {
    let mark = p.pending_kids.len();
    p.pending_kids.push(left);
    p.pending_labels.push(left_label);
    p.pending_kids.push(right);
    p.pending_labels.push(right_label);
    make_product(inout p, mark)
}

fn initial(inout p: Prover) -> Val {
    // A caller-owned pending prefix must survive every nested construction.
    p.pending_kids.push(leaf(90));
    p.pending_labels.push(90);
    let left = product(inout p, leaf(3), leaf(4), 31, 32);
    product(inout p, left, leaf(5), 21, 22)
}

fn steps(in labels: Slice[u32]) -> ChunkSeq[Step] {
    let mut result = ChunkSeq::new[Step]();
    for i in 0..labels.len() {
        result.push(Step { label: labels.try_get(i).unwrap_or(none()), index: 0 });
    }
    result
}

fn record_val(inout result: ChunkSeq[u64], v: Val) {
    result.push(v.kind);
    result.push(v.width);
    result.push(v.at);
}

fn record_pool(inout result: ChunkSeq[u64], in p: Prover) {
    result.push(p.kids.len());
    for i in 0..p.kids.len() {
        record_val(inout result, p.kids.try_get(i).unwrap_or(unknown()));
        result.push(widen_u64(p.labels.try_get(i).unwrap_or(none())));
    }
    result.push(p.pending_kids.len());
    for i in 0..p.pending_kids.len() {
        record_val(inout result, p.pending_kids.try_get(i).unwrap_or(unknown()));
        result.push(widen_u64(p.pending_labels.try_get(i).unwrap_or(none())));
    }
}

fn observe_core(in hold: Slice[u32], in change: Slice[u32], mode: u64) -> ChunkSeq[u64] {
    let mut p = fresh_fixture();
    let root = initial(inout p);
    let hp = steps(in hold);
    let cp = steps(in change);
    let saved = project(in p, root, in hp.as_slice());
    let new = match mode {
        8 => saved,
        9 => Val { kind: 8, width: saved.width, at: saved.at },
        10 => Val { kind: saved.kind, width: saved.width +% 1, at: saved.at },
        11 => Val { kind: saved.kind, width: saved.width, at: saved.at +% 1 },
        _ => leaf(7),
    };
    let next = if mode == 1 || mode >= 4 && mode <= 7 {
        root
    } else {
        update(inout p, root, in cp, 0, new)
    };
    let current = if next.kind == V_UNKNOWN { root } else { next };
    let renewed = project(in p, current, in hp.as_slice());
    let prior = project(in p, root, in hp.as_slice());
    let mut result = ChunkSeq::new[u64]();
    record_val(inout result, root);
    record_val(inout result, saved);
    record_val(inout result, next);
    record_val(inout result, current);
    record_val(inout result, renewed);
    record_val(inout result, prior);
    result.push(if update_same_version(saved.kind, saved.width, saved.at, renewed.kind, renewed.width, renewed.at) { 1 } else { 0 });
    record_pool(inout result, in p);
    result
}

fn path_expr(inout a: Ast, root: u32, in labels: Slice[u32]) -> u32 {
    let mut id = wrapping_u32(a.exprs.len());
    a.exprs.push(ExprNode { kind: EX_NAME, start: 0, end: 0, a: root, b: 0, c: 0, d: 0, e: 0 });
    for i in 0..labels.len() {
        let child = wrapping_u32(a.exprs.len());
        a.exprs.push(ExprNode { kind: EX_FIELD, start: 0, end: 0, a: id, b: labels.try_get(i).unwrap_or(none()), c: 0, d: 0, e: 0 });
        id = child;
    }
    id
}

fn observe(in hold: Slice[u32], in change: Slice[u32], second: bool, mode: u64) -> ChunkSeq[u64] {
    let mut p = fresh_fixture();
    let root = initial(inout p);
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name: 10, val: root });
    if mode == 2 {
        // Most recent binding wins; older slot must remain untouched.
        fr.locals.push(Local { name: 10, val: root });
    }
    let mut a = Ast { exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit]() };
    let first_id = path_expr(inout a, if mode == 3 { 99 } else { 10 }, in hold);
    let second_id = if second {
        path_expr(inout a, 10, in change)
    } else {
        let id = wrapping_u32(a.exprs.len());
        a.exprs.push(ExprNode { kind: EX_LITERAL, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 });
        id
    };
    let mut args = ChunkSeq::new[ArgNode]();
    args.push(ArgNode { pass: 0, explicit: true, expr: first_id, projections: 0 });
    args.push(ArgNode { pass: 0, explicit: true, expr: second_id, projections: 0 });
    let saved = read_place(in a, in p, in fr, first_id);
    let mut old = ChunkSeq::new[Local]();
    old.push(Local { name: 1, val: saved });
    let cp = steps(in change);
    let new = match mode {
        8 => saved,
        9 => Val { kind: 8, width: saved.width, at: saved.at },
        10 => Val { kind: saved.kind, width: saved.width +% 1, at: saved.at },
        11 => Val { kind: saved.kind, width: saved.width, at: saved.at +% 1 },
        _ => leaf(7),
    };
    let next = if mode == 1 || mode >= 4 && mode <= 7 {
        root
    } else {
        update(inout p, root, in cp, 0, new)
    };
    let current = if next.kind == V_UNKNOWN { root } else { next };
    let slot = lookup(in fr.locals.as_slice(), 10);
    let _ = fr.locals.try_set(slot, Local { name: 10, val: current });
    let saved_second = if second { read_place(in a, in p, in fr, second_id) } else { leaf(1) };
    old.push(Local { name: 2, val: saved_second });
    let mut moved = ChunkSeq::new[bool]();
    moved.push(mode != 4 && mode != 5);
    if mode != 6 { moved.push(second && mode != 4); }
    if mode == 7 { p.fuel = 0; }
    let accepted = call_places(in a, inout p, in fr, in args.as_slice(), in old.as_slice(), in moved.as_slice());
    let hp = steps(in hold);
    let prior = project(in p, root, in hp.as_slice());
    let renewed = read_place(in a, in p, in fr, first_id);
    let mut result = ChunkSeq::new[u64]();
    record_val(inout result, root);
    record_val(inout result, saved);
    record_val(inout result, next);
    record_val(inout result, current);
    record_val(inout result, renewed);
    record_val(inout result, prior);
    result.push(if update_same_version(saved.kind, saved.width, saved.at, renewed.kind, renewed.width, renewed.at) { 1 } else { 0 });
    record_pool(inout result, in p);
    result.push(if accepted { 1 } else { 0 });
    result.push(p.fuel);
    result.push(if p.declined { 1 } else { 0 });
    result.push(p.loan_path.len());
    result.extend(in p.loan_path.as_slice());
    result.push(fr.locals.len());
    for i in 0..fr.locals.len() {
        let l = fr.locals.try_get(i).unwrap_or(Local { name: none(), val: unknown() });
        result.push(widen_u64(l.name));
        record_val(inout result, l.val);
    }
    result
}

fn exchange_initial(inout p: Prover, equal_values: bool) -> Val {
    p.pending_kids.push(leaf(90));
    p.pending_labels.push(90);
    let left = product(inout p, leaf(3), leaf(4), 31, 32);
    let right = if equal_values {
        product(inout p, leaf(3), leaf(4), 31, 32)
    } else {
        product(inout p, leaf(5), leaf(6), 31, 32)
    };
    product(inout p, left, right, 21, 22)
}

fn apply_at(inout p: Prover, inout fr: Frame, in labels: Slice[u32], new: Val) -> Val {
    let path = steps(in labels);
    let slot = lookup(in fr.locals.as_slice(), 10);
    let held = fr.locals.try_get(slot).unwrap_or(Local { name: none(), val: unknown() });
    let renewed = update(inout p, held.val, in path, 0, new);
    if renewed.kind != V_UNKNOWN {
        let _ = fr.locals.try_set(slot, Local { name: held.name, val: renewed });
    }
    renewed
}

fn observe_exchange(in first: Slice[u32], in second: Slice[u32], in side: Slice[u32], mode: u64) -> ChunkSeq[u64] {
    let mut p = fresh_fixture();
    let root = exchange_initial(inout p, mode == 1);
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name: 10, val: root });
    let mut a = Ast { exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit]() };
    let first_id = path_expr(inout a, 10, in first);
    let second_id = path_expr(inout a, 10, in second);
    let mut args = ChunkSeq::new[ArgNode]();
    args.push(ArgNode { pass: 0, explicit: true, expr: first_id, projections: 0 });
    args.push(ArgNode { pass: 0, explicit: true, expr: second_id, projections: 0 });
    let saved_first = read_place(in a, in p, in fr, first_id);
    let intervening = if mode == 2 { apply_at(inout p, inout fr, in side, leaf(9)) } else { root };
    let saved_second = read_place(in a, in p, in fr, second_id);
    let entry = fr.locals.try_get(0).unwrap_or(Local { name: none(), val: unknown() }).val;
    let mut old = ChunkSeq::new[Local]();
    old.push(Local { name: 1, val: saved_first });
    old.push(Local { name: 2, val: saved_second });
    let mut moved = ChunkSeq::new[bool]();
    moved.push(true);
    moved.push(true);
    let accepted = call_places(in a, inout p, in fr, in args.as_slice(), in old.as_slice(), in moved.as_slice());
    // Concrete instantiation of a swap contract's two post-values, not a solver model.
    let mut intermediate = entry;
    let mut final_root = entry;
    if accepted {
        intermediate = apply_at(inout p, inout fr, in first, saved_second);
        if intermediate.kind != V_UNKNOWN {
            final_root = apply_at(inout p, inout fr, in second, saved_first);
        }
    }
    let current = fr.locals.try_get(0).unwrap_or(Local { name: none(), val: unknown() }).val;
    let first_steps = steps(in first);
    let second_steps = steps(in second);
    let side_steps = steps(in side);
    let mut result = ChunkSeq::new[u64]();
    record_val(inout result, root);
    record_val(inout result, intervening);
    record_val(inout result, entry);
    record_val(inout result, saved_first);
    record_val(inout result, saved_second);
    record_val(inout result, intermediate);
    record_val(inout result, final_root);
    record_val(inout result, current);
    record_val(inout result, project(in p, root, in first_steps.as_slice()));
    record_val(inout result, project(in p, root, in second_steps.as_slice()));
    record_val(inout result, project(in p, root, in side_steps.as_slice()));
    record_val(inout result, project(in p, current, in first_steps.as_slice()));
    record_val(inout result, project(in p, current, in second_steps.as_slice()));
    record_val(inout result, project(in p, current, in side_steps.as_slice()));
    result.push(if accepted {1} else {0});
    result.push(p.fuel);
    result.push(if p.declined {1} else {0});
    result.push(p.loan_path.len());
    result.extend(in p.loan_path.as_slice());
    record_pool(inout result, in p);
    result
}
const INDEX_BASE: u32 = 1000000;

fn many_expr(inout a: Ast, root: u32, in labels: Slice[u32]) -> u32 {
    let mut id = wrapping_u32(a.exprs.len());
    if root == 0 {
        a.exprs.push(ExprNode { kind: EX_LITERAL, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 });
        return id;
    }
    a.exprs.push(ExprNode { kind: EX_NAME, start: 0, end: 0, a: root, b: 0, c: 0, d: 0, e: 0 });
    for i in 0..labels.len() {
        let key = labels.try_get(i).unwrap_or(none());
        if key >= INDEX_BASE {
            let lit = wrapping_u32(a.lits.len());
            a.lits.push(Lit { kind: LIT_INT, neg: false, bits: widen_u64(key -% INDEX_BASE), hi: 0 });
            let position = wrapping_u32(a.exprs.len());
            a.exprs.push(ExprNode { kind: EX_LITERAL, start: 0, end: 0, a: lit, b: 0, c: 0, d: 0, e: 0 });
            let child = wrapping_u32(a.exprs.len());
            a.exprs.push(ExprNode { kind: EX_INDEX, start: 0, end: 0, a: id, b: position, c: 0, d: 0, e: 0 });
            id = child;
        } else {
            let child = wrapping_u32(a.exprs.len());
            a.exprs.push(ExprNode { kind: EX_FIELD, start: 0, end: 0, a: id, b: key, c: 0, d: 0, e: 0 });
            id = child;
        }
    }
    id
}

fn observe_many(in rows: Slice[u32], in mode: Slice[bool], update_after: u64, in changed: Slice[u32], budget: u64) -> ChunkSeq[u64] {
    let mut p = fresh_fixture();
    let root1 = exchange_initial(inout p, false);
    let root2 = product(inout p, leaf(11), leaf(12), 21, 22);
    let root3 = product(inout p, leaf(13), leaf(14), none(), none());
    let mut fr = Frame { locals: ChunkSeq::new[Local](), reach: 0 };
    fr.locals.push(Local { name: 10, val: root1 });
    fr.locals.push(Local { name: 20, val: root2 });
    fr.locals.push(Local { name: 30, val: root3 });
    let mut a = Ast { exprs: ChunkSeq::new[ExprNode](), lits: ChunkSeq::new[Lit]() };
    let mut args = ChunkSeq::new[ArgNode]();
    let mut old = ChunkSeq::new[Local]();
    let mut cursor = 0u64;
    while cursor < rows.len() {
        let root = rows.try_get(cursor).unwrap_or(0);
        let count = widen_u64(rows.try_get(cursor +% 1).unwrap_or(0));
        cursor = cursor +% 2;
        let end = cursor +% count;
        let expr = many_expr(inout a, root, in rows[cursor..end]);
        args.push(ArgNode { pass: 0, explicit: true, expr, projections: 0 });
        let saved = if root == 0 { leaf(1) } else { read_place(in a, in p, in fr, expr) };
        old.push(Local { name: wrapping_u32(old.len()), val: saved });
        cursor = end;
        if old.len() == update_after {
            let _ = apply_at(inout p, inout fr, in changed, leaf(9));
        }
    }
    p.fuel = budget;
    p.loan_path.push(999);
    let accepted = call_places(in a, inout p, in fr, in args.as_slice(), in old.as_slice(), in mode);
    let mut result = ChunkSeq::new[u64]();
    result.push(if accepted {1} else {0});
    result.push(p.fuel);
    result.push(if p.declined {1} else {0});
    result.push(p.loan_path.len());
    result.extend(in p.loan_path.as_slice());
    result.push(old.len());
    for i in 0..old.len() {
        record_val(inout result, old.try_get(i).unwrap_or(Local { name: none(), val: unknown() }).val);
        let arg = args.try_get(i).unwrap_or(ArgNode { pass: 0, explicit: false, expr: none(), projections: 0 });
        record_val(inout result, read_place(in a, in p, in fr, arg.expr));
    }
    result.push(fr.locals.len());
    for i in 0..fr.locals.len() {
        let l = fr.locals.try_get(i).unwrap_or(Local { name: none(), val: unknown() });
        result.push(widen_u64(l.name));
        record_val(inout result, l.val);
    }
    record_pool(inout result, in p);
    result
}

// case 0: four distinct writes
fn many_case_0() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [1u64, 14u64, 0u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 1u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 6u64, 3u64, 8u64, 6u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 1: cross roots and tuple
fn many_case_1() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000000u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000001u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 100] = [1u64, 10u64, 0u64, 6u64, 0u64, 0u64, 0u64, 1u64, 0u64, 1u64, 5u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 3u64, 8u64, 13u64, 3u64, 8u64, 13u64, 3u64, 8u64, 14u64, 3u64, 8u64, 14u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 2: late duplicate first
fn many_case_2() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [0u64, 16u64, 0u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 0u64, 0u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 3: late duplicate middle
fn many_case_3() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [0u64, 15u64, 0u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 0u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 4: late ancestor
fn many_case_4() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(1u32);
    rows.push(21u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 95] = [0u64, 16u64, 0u64, 7u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 0u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 7u64, 2u64, 0u64, 7u64, 2u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 5: early ancestor late descendant
fn many_case_5() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 95] = [0u64, 16u64, 0u64, 7u64, 0u64, 1u64, 0u64, 1u64, 1u64, 0u64, 0u64, 4u64, 7u64, 2u64, 0u64, 7u64, 2u64, 0u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 6u64, 3u64, 8u64, 6u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 6: whole root competes late
fn many_case_6() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    rows.push(10u32);
    rows.push(0u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 92] = [0u64, 16u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 7u64, 2u64, 4u64, 7u64, 2u64, 4u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 7: two shared same place, unrelated write
fn many_case_7() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(false);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [1u64, 14u64, 0u64, 8u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 8: shared same then write conflicts
fn many_case_8() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(false);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [0u64, 16u64, 0u64, 8u64, 0u64, 0u64, 0u64, 0u64, 0u64, 1u64, 0u64, 0u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 9: write first then shared late same
fn many_case_9() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(false);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 96] = [0u64, 16u64, 0u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 0u64, 0u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 10: all shared same root
fn many_case_10() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(1u32);
    rows.push(21u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(false);
    modes.push(false);
    modes.push(false);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 93] = [1u64, 14u64, 0u64, 5u64, 0u64, 0u64, 0u64, 0u64, 0u64, 4u64, 7u64, 2u64, 4u64, 7u64, 2u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 7u64, 2u64, 0u64, 7u64, 2u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 11: computed shared skipped between rows
fn many_case_11() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(false);
    modes.push(true);
    modes.push(false);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 100] = [1u64, 17u64, 0u64, 6u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 5u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 12: computed exclusive rejected
fn many_case_12() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 92] = [0u64, 19u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 13: computed missing write defaults true
fn many_case_13() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(0u32);
    rows.push(0u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 78] = [0u64, 20u64, 0u64, 2u64, 0u64, 0u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 14: missing write defaults true duplicate
fn many_case_14() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(false);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 88] = [0u64, 18u64, 0u64, 6u64, 0u64, 0u64, 0u64, 1u64, 0u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 15: fuel zero
fn many_case_15() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 0u64);
    let expected: [u64; 86] = [0u64, 0u64, 1u64, 4u64, 0u64, 0u64, 0u64, 1u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 16: fuel one
fn many_case_16() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 1u64);
    let expected: [u64; 88] = [0u64, 0u64, 1u64, 6u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 17: fuel exactly three pairs
fn many_case_17() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 3u64);
    let expected: [u64; 88] = [1u64, 0u64, 0u64, 6u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 18: fuel five insufficient four
fn many_case_18() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 5u64);
    let expected: [u64; 96] = [0u64, 0u64, 1u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 1u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 6u64, 3u64, 8u64, 6u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 19: fuel six sufficient four
fn many_case_19() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 6u64);
    let expected: [u64; 96] = [1u64, 0u64, 0u64, 8u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 1u64, 1u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 3u64, 8u64, 6u64, 3u64, 8u64, 6u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 20: invalid late field
fn many_case_20() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(22u32);
    rows.push(99u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 87] = [0u64, 19u64, 0u64, 5u64, 0u64, 0u64, 0u64, 1u64, 1u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 21: invalid root
fn many_case_21() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(99u32);
    rows.push(1u32);
    rows.push(21u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 85] = [0u64, 19u64, 0u64, 3u64, 0u64, 0u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 22: tuple ordinal late duplicate
fn many_case_22() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000000u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000001u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000000u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 93] = [0u64, 16u64, 0u64, 5u64, 0u64, 0u64, 0u64, 1u64, 0u64, 4u64, 3u64, 8u64, 13u64, 3u64, 8u64, 13u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 14u64, 3u64, 8u64, 14u64, 3u64, 8u64, 13u64, 3u64, 8u64, 13u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 23: tuple ordinal out of range
fn many_case_23() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000000u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000002u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 85] = [0u64, 19u64, 0u64, 3u64, 0u64, 0u64, 0u64, 3u64, 3u64, 8u64, 13u64, 3u64, 8u64, 13u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 24: tuple position on named product
fn many_case_24() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(10u32);
    rows.push(1u32);
    rows.push(1000000u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 84] = [0u64, 20u64, 0u64, 2u64, 0u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 25: field on tuple
fn many_case_25() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(30u32);
    rows.push(1u32);
    rows.push(1000000u32);
    rows.push(30u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(32u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 83] = [0u64, 20u64, 0u64, 1u64, 0u64, 3u64, 3u64, 8u64, 13u64, 3u64, 8u64, 13u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 3u64, 8u64, 4u64, 3u64, 8u64, 4u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 26: later writes unrelated field
fn many_case_26() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    changed.push(21u32);
    changed.push(32u32);
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 1u64, in changed.as_slice(), 20u64);
    let expected: [u64; 102] = [1u64, 17u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 3u64, 10u64, 7u64, 2u64, 12u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 14u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 9u64, 32u64, 7u64, 2u64, 10u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 27: later stale first write
fn many_case_27() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    changed.push(21u32);
    changed.push(31u32);
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 1u64, in changed.as_slice(), 20u64);
    let expected: [u64; 100] = [0u64, 20u64, 0u64, 2u64, 0u64, 0u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 9u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 3u64, 10u64, 7u64, 2u64, 12u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 14u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 3u64, 8u64, 9u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 10u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 28: later changes shared first copy
fn many_case_28() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    changed.push(21u32);
    changed.push(31u32);
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 1u64, in changed.as_slice(), 20u64);
    let expected: [u64; 102] = [1u64, 17u64, 0u64, 4u64, 0u64, 0u64, 0u64, 1u64, 3u64, 3u64, 8u64, 3u64, 3u64, 8u64, 9u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 3u64, 10u64, 7u64, 2u64, 12u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 14u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 3u64, 8u64, 9u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 10u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 29: later updates third before its snapshot
fn many_case_29() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(20u32);
    rows.push(1u32);
    rows.push(21u32);
    rows.push(20u32);
    rows.push(1u32);
    rows.push(22u32);
    rows.push(10u32);
    rows.push(2u32);
    rows.push(21u32);
    rows.push(31u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(true);
    modes.push(true);
    modes.push(true);
    let mut changed = ChunkSeq::new[u32]();
    changed.push(21u32);
    changed.push(31u32);
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 2u64, in changed.as_slice(), 20u64);
    let expected: [u64; 102] = [1u64, 17u64, 0u64, 4u64, 0u64, 1u64, 0u64, 0u64, 3u64, 3u64, 8u64, 11u64, 3u64, 8u64, 11u64, 3u64, 8u64, 12u64, 3u64, 8u64, 12u64, 3u64, 8u64, 9u64, 3u64, 8u64, 9u64, 3u64, 10u64, 7u64, 2u64, 12u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 14u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 3u64, 8u64, 9u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 10u64, 21u64, 7u64, 2u64, 2u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 30: no arguments
fn many_case_30() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    let mut modes = ChunkSeq::new[bool]();
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 64] = [1u64, 20u64, 0u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 31: computed-only shared
fn many_case_31() -> bool {
    let mut rows = ChunkSeq::new[u32]();
    rows.push(0u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(0u32);
    rows.push(0u32);
    let mut modes = ChunkSeq::new[bool]();
    modes.push(false);
    modes.push(false);
    modes.push(false);
    let mut changed = ChunkSeq::new[u32]();
    let observed = observe_many(in rows.as_slice(), in modes.as_slice(), 0u64, in changed.as_slice(), 20u64);
    let expected: [u64; 82] = [1u64, 20u64, 0u64, 0u64, 3u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 8u64, 1u64, 5u64, 0u64, 0u64, 3u64, 10u64, 7u64, 2u64, 4u64, 20u64, 7u64, 2u64, 6u64, 30u64, 7u64, 2u64, 8u64, 10u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 3u64, 8u64, 5u64, 31u64, 3u64, 8u64, 6u64, 32u64, 7u64, 2u64, 0u64, 21u64, 7u64, 2u64, 2u64, 22u64, 3u64, 8u64, 11u64, 21u64, 3u64, 8u64, 12u64, 22u64, 3u64, 8u64, 13u64, 4294967295u64, 3u64, 8u64, 14u64, 4294967295u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

fn main() -> i32 {
    if !many_case_0() { return 100; }
    if !many_case_1() { return 101; }
    if !many_case_2() { return 102; }
    if !many_case_3() { return 103; }
    if !many_case_4() { return 104; }
    if !many_case_5() { return 105; }
    if !many_case_6() { return 106; }
    if !many_case_7() { return 107; }
    if !many_case_8() { return 108; }
    if !many_case_9() { return 109; }
    if !many_case_10() { return 110; }
    if !many_case_11() { return 111; }
    if !many_case_12() { return 112; }
    if !many_case_13() { return 113; }
    if !many_case_14() { return 114; }
    if !many_case_15() { return 115; }
    if !many_case_16() { return 116; }
    if !many_case_17() { return 117; }
    if !many_case_18() { return 118; }
    if !many_case_19() { return 119; }
    if !many_case_20() { return 120; }
    if !many_case_21() { return 121; }
    if !many_case_22() { return 122; }
    if !many_case_23() { return 123; }
    if !many_case_24() { return 124; }
    if !many_case_25() { return 125; }
    if !many_case_26() { return 126; }
    if !many_case_27() { return 127; }
    if !many_case_28() { return 128; }
    if !many_case_29() { return 129; }
    if !many_case_30() { return 130; }
    if !many_case_31() { return 131; }
    42
}
```
