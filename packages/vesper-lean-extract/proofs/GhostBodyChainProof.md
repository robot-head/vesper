# Ghost proof reach and body screening (Chapter 1, gap 8)

This replay covers the checker between recorded lexical calls and the ghost-body refusal. It complements the scalar target/header/argument decisions and modeled walk in `packages/vesper-check-diagnostics/GhostCorrespondence.lean`, and the emitted DFS `total` evidence in #12110. It does not claim the arbitrary-source/backend bridge in `lean/OperationalGhostBridge.lean`.

## Source and scope

Base `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`:
- `packages/vesper-check-diagnostics/src/ghost_purity.ves` blob `4bf17134d2c99297cddfd4af7ce41890b63aa877`: unchanged bodies of `check_proof_calls`, `body_local_write`, `proof_reach`, `reach_one`, `proof_bodies`, `total`; `pure_signature` body changes only the arena access `a.effects.at` to equivalent projected `try_get`.
- `packages/vesper-check-diagnostics/src/ghost_transfer.ves` blob `350a166176579230b1d7478c362f6710982749d4`: exact ProofTarget, proof_header, proof_step.
- `packages/vesper-check-diagnostics/src/modal_flow.ves` blob `9e6c96cbd0c66ac1a7a86089b329e54d92f414ed`: exact expression tags and bounded_for.
- `packages/vesper-check-diagnostics/src/modal_state.ves` blob `f58daea7b9e690ab33c31d9db43affed77bc4fca`: exact ProofCall.
- `packages/vesper-ast/src/lib.ves` blob `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a`: exact tags and row fields; list/expr readers use the projected arrays and original default values.
- `packages/vesper-check-diagnostics/src/unknown_types.ves` blob `ed0991efab4c7c6882a6a13cf83b4b42c80f074a`: function/parameter rows, projected reads retain absent defaults.
- `packages/vesper-check-data/src/util.ves` blob `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`: exact n32.
- `packages/vesper-check-diagnostics/src/gate_diagnostic.ves` blob `591f4fae77baae5bc546803588ac471b9b2ab16c`: exact GateReason, GateDiagnostic, reject_gate.

The extraction unit represents existing arena tables with ChunkSeq, preserving lengths, order, present rows and the documented absent-row defaults. Interpreting this as a checker statement requires that the projected arrays agree with those actual arena reads, that list offsets and lengths resolve to the intended parameter rows, that expression and function IDs/diagnostic spans agree with the lexical traversal, and that size/index conversions do not wrap. The input call records are supplied, not derived from parsing. The actual bounded-for test reads an EX_RANGE expression, not an invented oracle. Its theorem is about that syntactic decision, not independently about execution of every bound. For arbitrary graph closure/body-screen equivalence when roots exist, a further fuel/termination and graph completeness argument is required. The actual full checker, reach and body operations are tested below at finite concrete fuel, not asserted to terminate for all inputs.

The proof uses ordinary kernel reduction (`decide +kernel`), not native proof axioms. Six symbolic theorems:
- `reach_one_exact`: exact append and seen-cell update only for an existing false cell, else unchanged, using the emitted widened index.
- `bounded_exact`: precisely a for with non-absent range operand.
- `parameter_scan` and `local_write_exact`: finite no-wrap parameter scan agrees with a recursive name comparison; the actual entry requires an EX_NAME target. Fuel `extra+7+5*n` at entry covers that scan.
- `no_root_scan` and `no_root_gate`: for any finite call table whose present records are all non-erased, the whole emitted gate returns false (no rejection) with the input error and operator array unchanged, at the stated finite fuel. No claim that such a program passes other gates.

Seventeen concrete kernel controls cover actual transitive reach (and exclusion of unrelated owner), exact body flags and ordered operator collection, successful complete gate, unrecorded reachable call, loop, try, handle, index, unbounded for, parameter write, allowed local write, bounded range, unreachable loop, duplicate reach, cycle, no erased roots, and multiple operator order. The observation includes reject flag and diagnostic start/end; it does not separately assert diagnostic reason in the extracted observation, although the source sets GhostEffect. Concrete controls use the generated fuel functions in Option; no termination claim for arbitrary nonempty reachable graph. All 23 statements' axiom reports contain only propext, Classical.choice, Quot.sound (or a subset).

## Replay

Official pinned Vesper bootstrap-4 (source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`), Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Save the exact following unit as `chain.ves` (final newline included), then run:
```sh
vesper check chain.ves --json
vesper emit chain.ves --emit lean -o ChainExtract.lean
lean -o ChainExtract.olean ChainExtract.lean
LEAN_PATH=. lean GhostBodyChainProof.lean
```

Observed check `[]`, exit 0; emitted SHA-256 `b258f11af36cef379b1b3d0cbc2e1736444c91d9f28c3012dd5680ff9712ebe0`; source SHA-256 `f8609f86fbe7767bae7e1f86a03602f5075c4ecf4a77dc3432ca2afbbcc13f44`. Normal emission only. The audit passes, not the full compiler or manuscript CI.

```vesper
pub const ABSENT_CHILD: u32 = 4294967295;

pub const EX_NAME: u8 = 2;

pub const EX_CALL: u8 = 6;

pub const EX_UNARY: u8 = 10;

pub const EX_BINARY: u8 = 11;

pub const EX_INDEX: u8 = 8;

pub const EX_TRY: u8 = 9;

pub const EX_ASSIGN: u8 = 12;

pub const EX_HANDLE: u8 = 16;

pub const EX_LOOP: u8 = 17;

pub const EX_FOR: u8 = 18;

pub const EX_RANGE: u8 = 19;

pub fn none() -> u32 { ABSENT_CHILD }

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

pub copy struct FnNode {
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

pub copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}

pub copy struct ListRef {
    first: u32,
    len: u32,
}

pub copy struct EffectsNode {
    instances: u32,
    tail: u32,
}

pub copy struct ProofCall {
    owner: u32,
    site: u32,
    target: u32,
    kind: ProofTarget,
    erased: bool,
}

pub copy enum ProofTarget {
    CheckedIntrinsic,
    CheckedCallee,
    UnprovedCall,
}

pub fn proof_header(body: u32, absent: u32, tail: u32, effects: u64) -> bool {
    body != absent && tail == absent && effects == 0
}

pub fn proof_step(active: bool, pure: bool) -> bool {
    !active && pure
}

pub fn n32(value: u64) -> u32 {
    wrapping_u32(value)
}

pub copy enum GateReason {
    InvalidEscrowMem,
    InvalidReapGrade,
    EscrowCustody,
    FrozenEscrow(u32, u32),
    EscrowShadow,
    EscrowEscape,
    ReapOverlap,
    NoReaper(u32, u32, u32),
    UnboundLoan,
    TicketConsumed,
    EscrowMarker,
    DroppedChoice(u32, u32),
    ShadowChoice(u32, u32),
    UnknownProjection(u32, u32),
    NotCallable,
    ReapDiscard,
    MovedChoice(u32, u32, u32),
    PartialChoice(u32, u32, u32, u32),
    QuarantinePeak(u32, u64, u64),
    InvalidClaim,
    FrozenParameter,
    InvalidReap,
    AbortableReap,
    MissingReapGrade,
    PoolExceeded(u64, u64, u64),
    PoolUnknown,
    FissionChoice,
    GradeExceeded,
    OutDestUnavailable,
    BoxedCaptureEscape,
    ModeMismatch,
    FieldMode,
    Lifo,
    Unconsumed,
    Reused,
    Capsule,
    GhostLeak,
    GhostEffect,
    GhostIndex,
    WherePredicateUnavailable,
    EnsuresUnavailable,
    StrongUpdateUnavailable,
    RefinementUnavailable,
}

pub copy struct GateDiagnostic {
    reason: GateReason,
    start: u64,
    end: u64,
}

pub fn reject_gate(inout result: Option[GateDiagnostic], reason: GateReason, start: u64, end: u64) {
    result = Option::Some(GateDiagnostic { reason, start, end });
}

pub struct Ast {
    exprs: ChunkSeq[ExprNode],
    fns: ChunkSeq[FnNode],
    params: ChunkSeq[ParamNode],
    effects: ChunkSeq[EffectsNode],
    lists: ChunkSeq[ListRef],
    pool: ChunkSeq[u32],
}

pub fn list_len(in a: Ast, list: u32) -> u64 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => widen_u64(r.len),
        Option::None => 0,
    }
}

pub fn list_at(in a: Ast, list: u32, i: u64) -> u32 {
    match a.lists.try_get(widen_u64(list)) {
        Option::Some(r) => match a.pool.try_get(widen_u64(r.first) +% i) {
            Option::Some(v) => v,
            Option::None => none(),
        },
        Option::None => none(),
    }
}

pub fn expr_at(in a: Ast, i: u32) -> ExprNode {
    match a.exprs.try_get(widen_u64(i)) {
        Option::Some(node) => node,
        Option::None => ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 },
    }
}

pub fn fn_node(in a: Ast, i: u32) -> FnNode {
    a.fns.try_get(widen_u64(i)).unwrap_or(FnNode {
        name: none(), fip: false, generics: none(), params: none(),
        result: none(), effects: none(), body: none(), start: 0, end: 0,
    })
}

pub fn param_node(in a: Ast, i: u32) -> ParamNode {
    a.params.try_get(widen_u64(i)).unwrap_or(ParamNode {
        name: none(), pass: 0, projections: 0, projection_passes: 0,
        ty: none(), start: 0, end: 0,
    })
}

pub fn bounded_for(in a: Ast, e: ExprNode) -> bool {
    e.kind == EX_FOR && e.b != none() && expr_at(in a, e.b).kind == EX_RANGE
}

pub fn pure_signature(in a: Ast, id: u32) -> bool {
    let f = fn_node(in a, id);
    if let Option::Some(row) = a.effects.try_get(widen_u64(f.effects)) {
        return proof_header(f.body, none(), row.tail, list_len(in a, row.instances));
    }
    proof_header(f.body, none(), none(), 0)
}

copy struct Visit {
    active: bool,
    checked: bool,
}

pub fn check_proof_calls(
    in a: Ast,
    in calls: ChunkSeq[ProofCall],
    inout error: Option[GateDiagnostic],
    inout ops: ChunkSeq[ExprNode],
) -> bool {
    let mut roots = false;
    for i in 0..calls.len() {
        if let Option::Some(c) = calls.try_get(i) {
            roots = roots || c.erased;
        }
    }
    if !roots {
        return false;
    }
    let mut sites = ChunkSeq::new[bool]();
    sites.resize(a.exprs.len(), false);
    let mut state = ChunkSeq::new[Visit]();
    for _ in 0..a.fns.len() {
        state.push(Visit { active: false, checked: false });
    }
    for i in 0..calls.len() {
        if let Option::Some(c) = calls.try_get(i) {
            let _ = sites.try_set(widen_u64(c.site), true);
        }
    }
    let unproved = proof_bodies(in a, in calls, in sites.as_slice(), inout ops);
    for i in 0..calls.len() {
        if let Option::Some(c) = calls.try_get(i) {
            if c.erased && !total(in a, c, in calls, in unproved, inout state) {
                let e = expr_at(in a, c.site);
                reject_gate(
                    inout error,
                    GateReason::GhostEffect,
                    widen_u64(e.start),
                    widen_u64(e.end),
                );
                return true;
            }
        }
    }
    false
}

fn body_local_write(in a: Ast, f: FnNode, x: ExprNode) -> bool {
    let target = expr_at(in a, x.b);
    if target.kind != EX_NAME {
        return false;
    }
    for j in 0..list_len(in a, f.params) {
        if param_node(in a, list_at(in a, f.params, j)).name == target.a {
            return false;
        }
    }
    true
}

fn proof_reach(in a: Ast, in calls: Slice[ProofCall]) -> ChunkSeq[u32] {
    let mut seen = ChunkSeq::new[bool]();
    seen.resize(a.fns.len(), false);
    let mut reached = ChunkSeq::new[u32]();
    for i in 0..calls.len() {
        if let Option::Some(c) = calls.try_get(i) {
            if c.erased && c.kind == ProofTarget::CheckedCallee {
                reach_one(inout seen, inout reached, c.target);
            }
        }
    }
    let mut next: u64 = 0;
    while next < reached.len() {
        let owner = reached.try_get(next).unwrap_or(none());
        next = next +% 1;
        for i in 0..calls.len() {
            if let Option::Some(c) = calls.try_get(i) {
                if c.owner == owner && c.kind == ProofTarget::CheckedCallee {
                    reach_one(inout seen, inout reached, c.target);
                }
            }
        }
    }
    reached
}

fn reach_one(inout seen: ChunkSeq[bool], inout reached: ChunkSeq[u32], id: u32) {
    if seen.try_get(widen_u64(id)) == Option::Some(false) {
        let _ = seen.try_set(widen_u64(id), true);
        reached.push(id);
    }
}

fn proof_bodies(
    in a: Ast,
    in calls: ChunkSeq[ProofCall],
    in sites: Slice[bool],
    inout ops: ChunkSeq[ExprNode],
) -> ChunkSeq[bool] {
    let reached = proof_reach(in a, in calls.as_slice());
    let mut unproved = ChunkSeq::new[bool]();
    for _ in 0..a.fns.len() {
        unproved.push(false);
    }
    let mut bodies = ChunkSeq::new[FnNode]();
    for k in 0..reached.len() {
        bodies.push(fn_node(in a, reached.try_get(k).unwrap_or(none())));
    }
    for i in 0..a.exprs.len() {
        let x = expr_at(in a, n32(i));
        let operator = x.kind == EX_BINARY || x.kind == EX_UNARY;
        let relevant = operator
            || x.kind == EX_CALL
            || x.kind == EX_LOOP
            || x.kind == EX_FOR
            || x.kind == EX_TRY
            || x.kind == EX_HANDLE
            || x.kind == EX_ASSIGN
            || x.kind == EX_INDEX;
        if !relevant {
            continue;
        }
        let mut inside = false;
        for k in 0..bodies.len() {
            if let Option::Some(f) = bodies.try_get(k) {
                if x.start < f.start || x.end > f.end {
                    continue;
                }
                inside = true;
                // A call skipped by lexical resolution supplies no evidence.
                let unrecorded = x.kind == EX_CALL && sites.try_get(i) != Option::Some(true);
                let refused = x.kind == EX_LOOP
                    || (x.kind == EX_FOR && !bounded_for(in a, x))
                    || x.kind == EX_TRY
                    || x.kind == EX_HANDLE
                    || (x.kind == EX_ASSIGN && !body_local_write(in a, f, x))
                    || x.kind == EX_INDEX
                    || unrecorded;
                if refused {
                    let id = reached.try_get(k).unwrap_or(none());
                    let _ = unproved.try_set(widen_u64(id), true);
                }
            }
        }
        if inside && operator {
            ops.push(x);
        }
    }
    unproved
}

fn total(
    in a: Ast,
    call: ProofCall,
    in calls: ChunkSeq[ProofCall],
    in unproved: ChunkSeq[bool],
    inout state: ChunkSeq[Visit],
) -> bool {
    match call.kind {
        ProofTarget::CheckedIntrinsic => return true,
        ProofTarget::UnprovedCall => return false,
        ProofTarget::CheckedCallee => {},
    }
    let id = call.target;
    let index = widen_u64(id);
    let Option::Some(visit) = state.try_get(index) else {
        return false;
    };
    if visit.checked {
        return true;
    }
    if !proof_step(visit.active, pure_signature(in a, id)) {
        return false;
    }
    let entered = state.try_set(index, Visit { active: true, checked: false });
    if !entered {
        return false;
    }
    // Follow every lexical edge, including calls with generated spans.
    for i in 0..calls.len() {
        if let Option::Some(child) = calls.try_get(i) {
            if child.owner == id && !total(in a, child, in calls, in unproved, inout state) {
                return false;
            }
        }
    }
    if unproved.try_get(index) == Option::Some(true) {
        return false;
    }
    state.try_set(index, Visit { active: false, checked: true })
}
```

## Actual source mutations

For each row change the single original snippet to the replacement, repeat check and emit using ChainExtract as module name, compile fresh, use the proof file's definitions `ex` through `result` and `paramWorld` (omit other theorems to isolate the control). Verify the original observation inequality and changed observation equality via `by decide +kernel`; print axioms of both. Each of these five exact mutants passed Vesper check, Lean emit, Lean generated module compile, and both witness theorems with standard axioms only. Full symbolic suite replay against each mutation is not claimed.

### Owner

Original:
```vesper
c.owner == owner && c.kind == ProofTarget::CheckedCallee
```
Replacement:
```vesper
c.kind == ProofTarget::CheckedCallee
```
```lean
theorem original_rejects : reach base graph ≠ some #[0,1] := by decide +kernel
theorem changed_witness : reach base graph = some #[0,1,2] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Unrecorded

Original:
```vesper
let unrecorded = x.kind == EX_CALL && sites.try_get(i) != Option::Some(true);
```
Replacement:
```vesper
let unrecorded = false;
```
```lean
theorem original_rejects : result (world (base.exprs.push (ex 6 44 45))) graph ≠ some (true,some (1,2),#[42]) := by decide +kernel
theorem changed_witness : result (world (base.exprs.push (ex 6 44 45))) graph = some (false,Option.none,#[42]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Containment

Original:
```vesper
if x.start < f.start || x.end > f.end {
```
Replacement:
```vesper
if false {
```
```lean
theorem original_rejects : result (world (base.exprs.push (ex 17 74 75))) graph ≠ some (false,Option.none,#[42]) := by decide +kernel
theorem changed_witness : result (world (base.exprs.push (ex 17 74 75))) graph = some (true,some (1,2),#[42]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Parameter

Original:
```vesper
if param_node(in a, list_at(in a, f.params, j)).name == target.a {
```
Replacement:
```vesper
if false {
```
```lean
theorem original_rejects : result paramWorld graph ≠ some (true,some (1,2),#[42]) := by decide +kernel
theorem changed_witness : result paramWorld graph = some (false,Option.none,#[42]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Root

Original:
```vesper
if c.erased && !total(in a, c, in calls, in unproved, inout state) {
```
Replacement:
```vesper
if !total(in a, c, in calls, in unproved, inout state) {
```
```lean
theorem original_rejects : result base graph ≠ some (false,Option.none,#[42]) := by decide +kernel
theorem changed_witness : result base graph = some (true,some (72,73),#[42]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

## Actual source-level controls

The pinned CLI ran `check --json` for each independent source below and `run` on accepted cases. All five accepted cases gave check `[]` and evaluator output 42; all three refused cases reported E1597, "ghost code must terminate and cannot change runtime state." These are actual lexical source controls drawn from the production ghost-purity test patterns, separate from the extracted row fixtures and not a source-to-row theorem.

### direct: accept; run 42
```vesper
fn helper() -> u64 { 7 } pub fn main() -> u64 { let @0 x = helper(); 42 }
```

### nested: accept; run 42
```vesper
fn helper() -> u64 { 7 } fn invoke() -> u64 { helper() } pub fn main() -> u64 { let @0 x = invoke(); 42 }
```

### cycle: refuse E1597
```vesper
fn a() -> u64 { b() } fn b() -> u64 { a() } pub fn main() -> u64 { let @0 x = a(); 42 }
```

### shadow: refuse E1597
```vesper
fn rec() -> u64 { rec() } fn helper() -> u64 { 7 } fn invoke() -> u64 { let helper = rec; helper() } pub fn main() -> u64 { let @0 x = invoke(); 42 }
```

### unreachable: accept; run 42
```vesper
fn rec() -> u64 { rec() } fn helper() -> u64 { 7 } pub fn main() -> u64 { let @0 x = helper(); 42 }
```

### repeated: accept; run 42
```vesper
pub fn main() -> u64 { let @0 x = invoke(); 42 } fn invoke() -> u64 { wrapping_add(ok(),ok()) } fn ok() -> u64 { 7 }
```

### immutable_alias: accept; run 42
```vesper
fn helper() -> u64 { 7 } pub fn main() -> u64 { let f = helper; let g = f; let @0 x = g(); 42 }
```

### mutable_alias: refuse E1597
```vesper
fn helper() -> u64 { 7 } fn invoke() -> u64 { let mut f = helper; f() } pub fn main() -> u64 { let @0 x = invoke(); 42 }
```
