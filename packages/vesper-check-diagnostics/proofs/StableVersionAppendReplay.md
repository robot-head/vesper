# Stable version append replay

This complete isolated Vesper program uses the source-locked definitions listed in [StableVersionProof.md](StableVersionProof.md). Copy the code block to `Append.ves`; the expected exit value is 42. The fixture records complete old/new product rows, pending stacks, and prior versus current values.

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

fn observe_append(in held: Slice[u32], in appended: Slice[u32]) -> ChunkSeq[u64] {
    let mut p = fresh_fixture();
    let root = initial(inout p);
    let hp = steps(in held);
    let ap = steps(in appended);
    let saved = project(in p, root, in hp.as_slice());
    let newer = product(inout p, leaf(7), leaf(8), 31, 32);
    let current = product(inout p, newer, leaf(5), 21, 22);
    let prior = project(in p, root, in hp.as_slice());
    let after = project(in p, current, in ap.as_slice());
    let mut result = ChunkSeq::new[u64]();
    record_val(inout result, root);
    record_val(inout result, saved);
    record_val(inout result, current);
    record_val(inout result, prior);
    record_val(inout result, after);
    result.push(if update_same_version(saved.kind, saved.width, saved.at, prior.kind, prior.width, prior.at) { 1 } else { 0 });
    record_pool(inout result, in p);
    result
}

// case 0
fn case_0() -> bool {
    let mut held = ChunkSeq::new[u32]();
    let mut appended = ChunkSeq::new[u32]();
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 7u64, 2u64, 2u64, 7u64, 2u64, 6u64, 7u64, 2u64, 2u64, 7u64, 2u64, 6u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 1
fn case_1() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(21u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(21u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 7u64, 2u64, 0u64, 7u64, 2u64, 6u64, 7u64, 2u64, 0u64, 7u64, 2u64, 4u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 2
fn case_2() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(22u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(22u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 3u64, 8u64, 5u64, 7u64, 2u64, 6u64, 3u64, 8u64, 5u64, 3u64, 8u64, 5u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 3
fn case_3() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(21u32);
    held.push(31u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(21u32);
    appended.push(31u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 3u64, 8u64, 3u64, 7u64, 2u64, 6u64, 3u64, 8u64, 3u64, 3u64, 8u64, 7u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 4
fn case_4() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(21u32);
    held.push(32u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(21u32);
    appended.push(32u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 3u64, 8u64, 4u64, 7u64, 2u64, 6u64, 3u64, 8u64, 4u64, 3u64, 8u64, 8u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 5
fn case_5() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(21u32);
    held.push(99u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(21u32);
    appended.push(99u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 5u64, 0u64, 0u64, 7u64, 2u64, 6u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 6
fn case_6() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(99u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(99u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 5u64, 0u64, 0u64, 7u64, 2u64, 6u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
    if observed.len() != expected.len() { return false; }
    for i in 0..expected.len() {
        if observed.try_get(i) != Option::Some(expected[i]) { return false; }
    }
    true
}

// case 7
fn case_7() -> bool {
    let mut held = ChunkSeq::new[u32]();
    held.push(22u32);
    held.push(31u32);
    let mut appended = ChunkSeq::new[u32]();
    appended.push(22u32);
    appended.push(31u32);
    let observed = observe_append(in held.as_slice(), in appended.as_slice());
    let expected: [u64; 54] = [7u64, 2u64, 2u64, 5u64, 0u64, 0u64, 7u64, 2u64, 6u64, 5u64, 0u64, 0u64, 5u64, 0u64, 0u64, 1u64, 8u64, 3u64, 8u64, 3u64, 31u64, 3u64, 8u64, 4u64, 32u64, 7u64, 2u64, 0u64, 21u64, 3u64, 8u64, 5u64, 22u64, 3u64, 8u64, 7u64, 31u64, 3u64, 8u64, 8u64, 32u64, 7u64, 2u64, 4u64, 21u64, 3u64, 8u64, 5u64, 22u64, 1u64, 3u64, 8u64, 90u64, 90u64];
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
    42
}
```
