# Nursery child-loan custody correspondence

This proof connects the emitted Stage 2 child-loan custody helpers in
[linear.ves](../src/linear.ves) to their exact finite array transitions.
The helpers maintain capture custody while a child handle is moved, stored,
or consumed; the proof does not change admission or the scheduler.

## Scope and premises

The input binding, loan, and part rows are supplied by the ownership walk.
Binding IDs refer to stable lexical slots; the state's cached split debt
agrees with the part rows. Part-chain traversals use finite witnessed tails.
Array sizes and loop indices fit in the word representation and the
completed trace has its stated extraction fuel. The result concerns the
actual finite trace, not existence of a terminating trace on arbitrary
malformed rows. No theorem of scheduler interleavings, arbitrary-source
capture discovery, lexical resolution, or the full child-loan checker
follows from this projection.

The field-state proof distinguishes the unsplit state, matching field,
missing split row, exhausted chain, and actual tail transition. The
child-liveness proof separates pending future bindings from ordinary
owners: the latter need an outstanding whole-owner obligation, and a
specific member also needs its own outstanding obligation. The live
snapshot iterates the actual active rows, skips pending entries, and
appends only a live entry under the supplied completed liveness query.

The removal loop examines the fixed original length, skips nonpending
owners in the half-open interval, and compacts the retained entries
in-place before truncation. Its finite trace identifies those exact
source steps and the resulting array; the independent global
filter/ownership correspondence is not asserted. Attachment compares
all eight identity fields before early return or append. The emitted
finite attachment trace preserves the original array or appends one
entry. Destination storage attaches the child row only for an owned
binding; absent and borrowed bindings report ChildEscape and preserve an
earlier fault. The destination transitions preserve all unobserved state.

## Source projection

Use the repository-pinned compiler and Lean. Copy these declarations in
the specified order from production sources, unchanged:

1. `NONE32`, `NONE64` from linear.ves and `FILL_UNKNOWN` from
   [drain.ves](../../vesper-check-data/src/drain.ves).
2. `Own` and `state_debt` from
   [linear_transfer.ves](../src/linear_transfer.ves) and `inc` from
   [util.ves](../../vesper-check-data/src/util.ves).
3. `ArgumentLoan` from [cut_transfer.ves](../src/cut_transfer.ves).
4. `BindingKind`, `Lb`, `Part`, `ChildLoan`, `LinearCode`, and
   `LinearFault` from linear.ves.
5. The state and source-location projection below. The production
   functions never observe the omitted fields of Ex, Lc or NurseryLoans.
   The retained arrays, fault fields, function identity and source spans
   keep their original representations.
6. `no_fault`, `binding`, `owed`, `field_state`, `child_live`,
   `live_children`, `release_children`, `attach_child`,
   `report_stream_control`, `store_child` from linear.ves.

Source identities for the projection:

| Production source | Blob SHA |
| --- | --- |
| linear.ves | dcf4a44ff3a11017c41a5269554b1f66cc59a763 |
| linear_transfer.ves | 99f33982c0af48986205563240ff1ef87d719618 |
| cut_transfer.ves | 2420d713e721b5c72972be30aab76200289b7f2a |
| drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |
| util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |

```vesper
copy struct Ex {
    s0: u64,
    s1: u64,
}

struct NurseryLoans {
    active: ChunkSeq[ChildLoan],
}

struct Lc {
    env: ChunkSeq[Lb],
    parts: ChunkSeq[Part],
    nursery: NurseryLoans,
    fault: LinearFault,
    func: u32,
}
```

Append the following standalone observations to these declarations. They
cover pending and moved owners, member-specific debt and absent members,
missing bindings, a discharged split, the snapshot selection order, the
inclusive lower/exclusive upper release boundaries, every attachment
identity field, duplicate destinations and first-fault preservation.

```vesper
const OBS_LIVE_CASES: u64 = 9;
const OBS_ATTACH_CASES: u64 = 9;
const OBS_STORE_CASES: u64 = 5;

fn make_binding(state: u64, kind: u8, name: u32) -> Lb {
    Lb { name, owner_type: 0, continuation: false, tracked: true, stream: false,
        strict_linear: false, required: true, region: false, ty: 1, kind, lent: false,
        state, fill: FILL_UNKNOWN, s0: 0, s1: 0 }
}

fn make_loan() -> ArgumentLoan {
    ArgumentLoan { binding: 4, start: 8, count: 2, exclusive: true, kind: 1 }
}

fn make_child(owner: u64, member: u32, pending: u64) -> ChildLoan {
    ChildLoan { owner, member, pending, loan: make_loan() }
}

fn context() -> Lc {
    let mut lc = Lc { env: ChunkSeq::new[Lb](), parts: ChunkSeq::new[Part](),
        nursery: NurseryLoans { active: ChunkSeq::new[ChildLoan]() }, fault: no_fault(), func: 42 };
    lc.env.push(make_binding(Own::Live, BindingKind::Owned, 20));
    lc.env.push(make_binding(Own::Moved, BindingKind::BorrowedParameter, 20));
    lc.env.push(make_binding(Own::FirstSplit +% 1, BindingKind::Owned, 21));
    lc.env.push(make_binding(Own::Unknown, BindingKind::Owned, 22));
    lc.env.push(make_binding(Own::FirstSplit +% 2, BindingKind::Owned, 23));
    lc.parts.push(Part { name: 11, child: Own::Live, tail: Own::Moved, owed: true });
    lc.parts.push(Part { name: 10, child: Own::Moved, tail: Own::FirstSplit, owed: true });
    lc.parts.push(Part { name: 10, child: Own::Moved, tail: Own::Moved, owed: false });
    lc
}

fn live_observe(c: u64) -> bool {
    let lc = context();
    let item = if c == 0 { make_child(0, NONE32, 0) }
        else if c == 1 { make_child(1, NONE32, 0) }
        else if c == 2 { make_child(2, 10, 0) }
        else if c == 3 { make_child(2, 11, 0) }
        else if c == 4 { make_child(2, 12, 0) }
        else if c == 5 { make_child(9, NONE32, 1) }
        else if c == 6 { make_child(9, NONE32, 0) }
        else if c == 7 { make_child(4, NONE32, 0) }
        else { make_child(3, NONE32, 0) };
    child_live(in lc, item) == (c == 0 || c == 3 || c == 4 || c == 5)
}

fn snapshot_observe() -> bool {
    let mut lc = context();
    lc.nursery.active.push(make_child(1, NONE32, 0));
    lc.nursery.active.push(make_child(0, NONE32, 0));
    lc.nursery.active.push(make_child(0, NONE32, 1));
    lc.nursery.active.push(make_child(2, 10, 0));
    lc.nursery.active.push(make_child(2, 11, 0));
    let live = live_children(in lc, true);
    let none = live_children(in lc, false);
    if live.len() != 2 || none.len() != 0 { return false; }
    let Some(a) = live.try_get(0) else { return false; };
    let Some(b) = live.try_get(1) else { return false; };
    a.owner == 0 && a.pending == 0 && b.owner == 2 && b.member == 11
}

fn release_observe(c: u64) -> bool {
    let mut rows = ChunkSeq::new[ChildLoan]();
    rows.push(make_child(0, 10, 0));
    rows.push(make_child(1, 11, 0));
    rows.push(make_child(2, 12, 1));
    rows.push(make_child(2, 13, 0));
    rows.push(make_child(3, 14, 0));
    if c == 0 {
        release_children(inout rows, 1, 3);
        if rows.len() != 3 { return false; }
        let Some(a) = rows.try_get(0) else { return false; };
        let Some(b) = rows.try_get(1) else { return false; };
        let Some(d) = rows.try_get(2) else { return false; };
        a.owner == 0 && a.member == 10 && b.owner == 2 && b.pending == 1 && b.member == 12 && d.owner == 3 && d.member == 14
    } else if c == 1 {
        release_children(inout rows, 3, 3);
        rows.len() == 5
    } else {
        release_children(inout rows, 0, 4);
        if rows.len() != 1 { return false; }
        let Some(a) = rows.try_get(0) else { return false; };
        a.owner == 2 && a.pending == 1 && a.member == 12
    }
}

fn attach_observe(c: u64) -> bool {
    let a = make_child(1, 10, 0);
    let mut b = a;
    if c == 1 { b.owner = 2; }
    if c == 2 { b.member = 11; }
    if c == 3 { b.pending = 1; }
    if c == 4 { b.loan.binding = 5; }
    if c == 5 { b.loan.start = 9; }
    if c == 6 { b.loan.count = 3; }
    if c == 7 { b.loan.exclusive = false; }
    if c == 8 { b.loan.kind = 2; }
    let mut rows = ChunkSeq::new[ChildLoan]();
    attach_child(inout rows, a);
    attach_child(inout rows, b);
    attach_child(inout rows, b);
    rows.len() == (if c == 0 { 1 } else { 2 })
}

fn store_observe(c: u64) -> bool {
    let mut lc = context();
    let mut dest = ChunkSeq::new[u64]();
    if c == 0 || c == 1 { dest.push(0); dest.push(2); dest.push(0); }
    if c == 1 || c == 2 { dest.push(1); }
    if c == 2 || c == 3 { dest.push(9); }
    if c == 3 {
        lc.fault = LinearFault { code: LinearCode::Leaked, name: 11, owner_type: 12, s0: 13, s1: 14, func: 15 };
    }
    store_child(inout lc, in dest.as_slice(), make_loan(), Ex { s0: 30, s1: 31 });
    let count: u64 = if c == 0 || c == 1 { 2 } else { 0 };
    if lc.nursery.active.len() != count { return false; }
    if count == 2 {
        let Some(a) = lc.nursery.active.try_get(0) else { return false; };
        let Some(b) = lc.nursery.active.try_get(1) else { return false; };
        if a.owner != 0 || b.owner != 2 || a.member != NONE32 || b.pending != 0 || a.loan.start != 8 { return false; }
    }
    let f = lc.fault;
    if c == 1 || c == 2 {
        f.code == LinearCode::ChildEscape && f.name == NONE32 && f.owner_type == 0 && f.s0 == 30 && f.s1 == 31 && f.func == 42
    } else if c == 3 {
        f.code == LinearCode::Leaked && f.name == 11 && f.owner_type == 12 && f.s0 == 13 && f.s1 == 14 && f.func == 15
    } else {
        f.code == LinearCode::None
    }
}

fn main() -> i32 {
    for c in 0..OBS_LIVE_CASES { if !live_observe(c) { return wrapping_i32(c +% 1); } }
    if !snapshot_observe() { return 10; }
    for c in 0..3 { if !release_observe(c) { return wrapping_i32(c +% 11); } }
    for c in 0..OBS_ATTACH_CASES { if !attach_observe(c) { return wrapping_i32(c +% 14); } }
    for c in 0..OBS_STORE_CASES { if !store_observe(c) { return wrapping_i32(c +% 23); } }
    42
}
```

The standalone projection must pass the compiler check and return 42 in
the evaluator, JIT and native executable. Emit the source as
`ChildCustodyExtract.lean` using `vesper emit --emit lean`, compile the
emitted module to `ChildCustodyExtract.olean`, and check
[ChildCustodyProof.lean](ChildCustodyProof.lean) with the emitted module on
Lean's module search path. The named `replayFuel` bounds only the concrete
observations; the finite source traces use their actual cost indices. The
module includes the axiom inspections.

## Mutation controls

Apply a single change to the indicated actual production function in the
source projection, leaving the observation oracle and the remaining
production source intact. Re-extract and check that the named observation
is false (rather than true). The field-debt mutation removes the recursive
call, so its emitted observation has the direct pure signature instead of
the fuelled signature.

| Mutation | Affected observation and case | Native exit |
| --- | --- | --- |
| Pending owner returns false | live_observe 5 | 6 |
| Ignore member-specific debt | live_observe 2 | 3 |
| Remove the pending guard on release | release_observe 0 | 11 |
| Make the release upper bound inclusive | release_observe 0 | 11 |
| Ignore member equality at attachment | attach_observe 2 | 16 |
| Ignore pending equality at attachment | attach_observe 3 | 17 |
| Ignore loan kind equality at attachment | attach_observe 8 | 22 |
| Include a pending entry in the live snapshot | snapshot_observe | 10 |
| Unconditionally overwrite a fault | store_observe 3 | 26 |
| Refuse only untracked destinations | store_observe 1 | 24 |

## Public caller boundary

The public Pulse package's
[queued, nested and record child examples](../../../tests/executable/pulse-structured/src/children.ves)
track handle ownership while a child retains its capture; the
[reuse example](../../../tests/cli/sim-fibers-live/data/reuse_join.ves.in)
joins before replacing a handle. They are integration controls separate
from this extracted helper proof. The pinned bootstrap frontend refuses
the unchanged Pulse dependency with E0302 for all the positive and
negative callers, before reaching the caller's loan behavior. No public
caller execution or end-to-end consumer correspondence is established by
these fixtures.
