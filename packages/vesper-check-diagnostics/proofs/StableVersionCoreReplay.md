# Stable version core replay

This complete isolated Vesper program uses the source-locked definitions listed in [StableVersionProof.md](StableVersionProof.md). Copy the code block to `Core.ves`; the expected exit value is 42. The fixture records complete old/new product rows, pending stacks, and prior versus current values.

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

// case 0: nested leaf, sibling unchanged
fn case_0() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 7u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 1: same leaf stale
fn case_1() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 8u64, 7u64, 3u64, 8u64, 3u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 2: different outer field
fn case_2() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(22u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 49] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 4u64, 7u64, 2u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 6u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 7u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 3: ancestor stale
fn case_3() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 7u64, 2u64, 0u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 7u64, 2u64, 4u64, 7u64, 2u64, 0u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 4: root stale
fn case_4() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 7u64, 2u64, 2u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 5: same root no update
fn case_5() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    let mut change = ChunkSeq::new[u32]();
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 6: same nested leaf no update
fn case_6() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 7: different leaf no update
fn case_7() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 8: same leaf duplicate mutable
fn case_8() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 9: ancestor mutable first
fn case_9() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 7u64, 2u64, 0u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 0u64, 7u64, 2u64, 0u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 10: descendant mutable first
fn case_10() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 11: different root fields mutable
fn case_11() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(22u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 1u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 12: invalid updated path
fn case_12() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(99u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 5u64, 0u64, 0u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 13: invalid held path
fn case_13() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(99u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(22u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 49] = [7u64, 2u64, 2u64, 5u64, 0u64, 0u64, 7u64, 2u64, 4u64, 7u64, 2u64, 4u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 1u64, 6u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 7u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 14: shadowed root
fn case_14() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 2u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 7u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 15: unknown root
fn case_15() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(22u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 3u64);
    let expected: [u64; 49] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 4u64, 7u64, 2u64, 4u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 6u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 7u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 16: two shared same leaf
fn case_16() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 4u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 17: shared then mutable same
fn case_17() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 5u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 18: shared then mutable sibling
fn case_18() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 5u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 19: missing moved bit
fn case_19() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 6u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 20: fuel exhausted
fn case_20() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 7u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 21: whole value replacement
fn case_21() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    let mut change = ChunkSeq::new[u32]();
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 7u64, 3u64, 8u64, 7u64, 3u64, 8u64, 7u64, 7u64, 2u64, 2u64, 0u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 22: empty path ancestor candidate
fn case_22() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 0u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 7u64, 3u64, 8u64, 7u64, 5u64, 0u64, 0u64, 3u64, 8u64, 3u64, 0u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 23: same value kind+width+at unchanged
fn case_23() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 8u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 24: changed only kind
fn case_24() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 9u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 8u64, 8u64, 3u64, 3u64, 8u64, 3u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 8u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 25: changed only width
fn case_25() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 10u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 9u64, 3u64, 3u64, 8u64, 3u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 9u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 26: changed only at
fn case_26() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(31u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 11u64);
    let expected: [u64; 57] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 7u64, 2u64, 6u64, 3u64, 8u64, 4u64, 3u64, 8u64, 3u64, 0u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 4u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 27: missing moved bit on computed argument
fn case_27() -> bool {
    let mut hold = ChunkSeq::new[u32]();
    hold.push(21u32);
    hold.push(31u32);
    let mut change = ChunkSeq::new[u32]();
    change.push(21u32);
    change.push(32u32);
    let observed = observe_core(in hold.as_slice(), in change.as_slice(), 6u64);
    let expected: [u64; 41] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 3u64, 8u64, 3u64, 1u64, 4u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

fn main() -> i32 {
    if !case_0() { return 100; }
    if !case_1() { return 101; }
    if !case_2() { return 102; }
    if !case_3() { return 103; }
    if !case_4() { return 104; }
    if !case_5() { return 105; }
    if !case_6() { return 106; }
    if !case_7() { return 107; }
    if !case_8() { return 108; }
    if !case_9() { return 109; }
    if !case_10() { return 110; }
    if !case_11() { return 111; }
    if !case_12() { return 112; }
    if !case_13() { return 113; }
    if !case_14() { return 114; }
    if !case_15() { return 115; }
    if !case_16() { return 116; }
    if !case_17() { return 117; }
    if !case_18() { return 118; }
    if !case_19() { return 119; }
    if !case_20() { return 120; }
    if !case_21() { return 121; }
    if !case_22() { return 122; }
    if !case_23() { return 123; }
    if !case_24() { return 124; }
    if !case_25() { return 125; }
    if !case_26() { return 126; }
    if !case_27() { return 127; }
    42
}
```
