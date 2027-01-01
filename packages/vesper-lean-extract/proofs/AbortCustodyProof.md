# Abort custody: selected frame, kept owners and revival (Chapter 1 gaps 13 and 18)

This standalone replay studies the actual checker decisions between a resolved abort and the linear owner custody outcome. It connects the packed catch records, frame selection and counts, abort report, kept record updates, revival, reporting and removal. It adds evidence alongside `LinearCorrespondence` and `LinearExhaustionBridge`, without claiming the arbitrary source or machine simulation those results still require.

## Source projection and assumptions

Base `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`. The production source is `packages/vesper-check-diagnostics/src/linear.ves`, blob `c5663929bfb308689cab6e8123d54ca633a7acd5`. The extraction preserves Bound, Kept, StateGuard and FailUnwind, all relevant constants, `ex_type`, `bound_at`, `find`, `frame_of`, `innermost_floor`, `count_frame_abort`, `count_unresolved_abort`, `record_handler`, `catching_frame`, `count_abort`, `kept_at`, `keep`, `revive_kept`, `forget_kept`, `kept_report`, and `abort_report`. For standalone extraction, private functions are public. The one struct update `Kept { hits: kept.hits +% 1, ..kept }` is expanded into the same five explicit fields because the pinned Lean emitter refuses the spread syntax. The full initial unit checked but did not emit; the exact explicit-field unit below checked and emitted. No other mutation is part of the baseline.

`Proof` contains only the fields read/written by this subchain. `Ck` projects the packed catches, lexical order, Fail spelling, initializer spans and types, rather than copying the unrelated checker context. `name_before` compares supplied ranks whose ordering must equal the production lexicographic byte order, with equal ranks only for equal spellings. The only `name_is` use here is comparison with the constant "Fail"; the projection `name_is_fail` reads an agreeing boolean table. `ck.ex` is replaced by `ex_at` on supplied span rows; for each guard initializer the actual span and type must agree with that projected row. `u64_at`, `u32_at` are unchanged from `packages/vesper-check-data/src/util.ves` blob `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`. `FILL_UNKNOWN=0` is from `packages/vesper-check-data/src/drain.ves` blob `e074062fb49fe9a4553cd19806911335c0297614`.

For interpreting the checks as checker behavior: catches are complete four-word records, spans and effects are resolved by core typing, handler starts and frame IDs are stable and distinct, floor/abort tables align with the finite stack, owner/kept/guard indices are valid, selected bindings and shadowed names agree with the lexical environment, spans and type facts represent resolved source, and counts/indices do not wrap or collide with sentinels. The proof does not establish those premises from execution or arbitrary syntax. The observed `count_abort` distinction is important: it counts an open frame once when any matching record names it, and all open frames if no non-sentinel matching handler was recorded. `catching_frame` instead returns outermost matching open frame, NO_FRAME for an explicit unavailable frame or absent open stack, UNSURE_FRAME when resolution is absent while handlers are open. This does not assert that every catch row is generated correctly or that every runtime abort follows these rows.

## Checked statements

Seven symbolic/model theorems and nineteen concrete finite controls replay successfully. The symbolic results use the actual generated fuel functions:
- `count_one_exact` proves the exact bounded slot update, with modular arithmetic; arithmetic count interpretation requires no wrap.
- `frame_scan` / `frame_entry` prove agreement with the first-match finite scan over current frame starts, with NO_FRAME fallback, under a nonwrapping length/index premise.
- `revival_scan` / `revival_entry` connect the full emitted revival loop to a recursive row scan at explicit sufficient fuel.
- `revival_model` / `revival_exact` establish the stronger full entry observation: if every row of the selected frame whose binding was consumed satisfies all-abort hit equality and linear mode, success preserves the input state except for the ordered filtered list of revived indices; otherwise refusal returns the input state unchanged (no partial publication). Rows from other frames and still-live bindings make no demand. This is not a proof that the binding consumption facts or abort counts are correct for arbitrary source.

The concrete controls cover both matches with inner then outer catch row, inner-only, explicit unavailable, absent resolution with and without open frames, Fail spelling, two distinct count targets, duplicate dedup, unmatched count, complete outer and inner abortion diagnostics/retentions, UNSURE refusal, repeated first-checkpoint retention, all-abort revival, partial-hit and non-linear refusal, still-live exclusion, forget only one frame, and reporting the first checkpoint. Diagnostic observations cover kind/name/start/end, not all nine fields; kept observations include all five fields. The complete `abort_report` and `kept_report` loops execute at finite fuel in each appropriate control; there is no arbitrary report/selection theorem for all graph shapes. The ordinary kernel axiom audits of all 26 declarations report only propext, Classical.choice, Quot.sound (or a subset); concrete reduction uses `decide +kernel`, not native-decision axioms.

## Reproduce

Official pinned bootstrap-4 Vesper source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`; Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Save the exact following source as `custody.ves` (with the final newline).

```sh
vesper check custody.ves --json
vesper emit custody.ves --emit lean -o CustodyExtract.lean
lean -o CustodyExtract.olean CustodyExtract.lean
LEAN_PATH=. lean AbortCustodyProof.lean
```

Observed check `[]`, normal emit, generated module kernel compile and proof pass. Source SHA-256 `078b9e964d61217ac6fa4e8bc150b931bb752cc85ad5c2db9f59469bf1793517`; generated Lean SHA-256 `a9600a3f71f8336c18bc44c39428980aa6ba63d4e5da9174b54193781a473c89`. No no-opt equivalence or full compiler/hosted CI claim.

```vesper
const NONE32: u32 = 4294967295;

const NONE64: u64 = 18446744073709551615;

const LIN_NO: u8 = 0;

const LIN_YES: u8 = 1;

const LIN_UNKNOWN: u8 = 2;

const DROP_NO: u8 = 0;

const DROP_YES: u8 = 1;

const DROP_UNKNOWN: u8 = 2;

pub const FINDING_ABORT: u8 = 0;

pub const FINDING_ABORT_HANDLE: u8 = 22;

pub const FINDING_STATE_ABORT: u8 = 20;

pub const FINDING_KEPT_HANDLE: u8 = 23;

pub const FINDING_KEPT: u8 = 12;

const NO_FRAME: u64 = 18446744073709551615;

const UNSURE_FRAME: u64 = 18446744073709551614;

const CATCH_WIDTH: u64 = 4;

const CATCH_NAME_OFFSET: u64 = 2;

const CATCH_HANDLER_OFFSET: u64 = 3;

const FILL_UNKNOWN: u64 = 0;

copy struct Bound {
    name: u32,
    ty: u32,
    lin: u8,
    drop: u8,
    // A local copy value, or a parameter of one passed by value or shared borrow.
    capture_copy: bool,
    owned: bool,
    consumed: bool,
    start: u64,
    end: u64,
    // The use that moved the binding (valid once `consumed`).
    moved_start: u64,
    moved_end: u64,
    // The bound on a sequence binding's elements (`@vesper/check-data::drain`).
    fill: u64,
}

copy struct Kept {
    frame: u64,
    index: u64,
    start: u64,
    end: u64,
    // How many of the body's aborts found it unconsumed.
    hits: u64,
}

copy struct StateGuard {
    depth: u64,
    initializer: u32,
}

pub copy struct FailUnwind {
    kind: u8,
    // The abortable effect's name (E0402), or NONE32 for `Fail`.
    effect: u32,
    start: u64,
    end: u64,
    name: u32,
    binding_start: u64,
    binding_end: u64,
    use_start: u64,
    use_end: u64,
}

pub copy struct Ex {
    start: u64,
    end: u64,
}
pub struct Ck {
    catches: ChunkSeq[u64],
    ranks: ChunkSeq[u64],
    fail_symbols: ChunkSeq[bool],
    exs: ChunkSeq[Ex],
    ex_types: ChunkSeq[u32],
}
pub struct Proof {
    binds: ChunkSeq[Bound],
    unwinds: ChunkSeq[FailUnwind],
    frame_start: ChunkSeq[u64],
    frame_floor: ChunkSeq[u64],
    frame_id: ChunkSeq[u64],
    frame_aborts: ChunkSeq[u64],
    kept: ChunkSeq[Kept],
    revived: ChunkSeq[u64],
    guards: ChunkSeq[StateGuard],
    ok: bool,
}

pub fn u64_at(in seq: ChunkSeq[u64], i: u64) -> u64 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub fn u32_at(in seq: ChunkSeq[u32], i: u64) -> u32 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

fn name_before(in ck: Ck, a: u32, b: u32) -> bool {
    u64_at(in ck.ranks, widen_u64(a)) < u64_at(in ck.ranks, widen_u64(b))
}
fn name_is_fail(in ck: Ck, name: u32) -> bool {
    ck.fail_symbols.try_get(widen_u64(name)) == Option::Some(true)
}
fn ex_at(in ck: Ck, id: u32) -> Ex {
    ck.exs.try_get(widen_u64(id)).unwrap_or(Ex { start: 0, end: 0 })
}

pub fn ex_type(in ck: Ck, e: u32) -> u32 {
    if widen_u64(e) >= ck.ex_types.len() {
        return NONE32;
    }
    u32_at(in ck.ex_types, widen_u64(e))
}

pub fn bound_at(in st: Proof, i: u64) -> Bound {
    match st.binds.try_get(i) {
        Option::Some(b) => b,
        Option::None => Bound {
            name: NONE32,
            ty: NONE32,
            lin: LIN_UNKNOWN,
            drop: DROP_UNKNOWN,
            capture_copy: false,
            owned: true,
            consumed: false,
            start: 0,
            end: 0,
            moved_start: 0,
            moved_end: 0,
            fill: FILL_UNKNOWN,
        },
    }
}

pub fn find(in st: Proof, name: u32) -> u64 {
    let len = st.binds.len();
    for k in 0..len {
        let i = (len -% 1) -% k;
        if bound_at(in st, i).name == name {
            return i;
        }
    }
    NONE64
}

pub fn frame_of(in st: Proof, handler: u64) -> u64 {
    for i in 0..st.frame_start.len() {
        if u64_at(in st.frame_start, i) == handler {
            return i;
        }
    }
    NO_FRAME
}

pub fn innermost_floor(in st: Proof) -> u64 {
    if st.frame_floor.is_empty() {
        return 0;
    }
    u64_at(in st.frame_floor, st.frame_floor.len() -% 1)
}

pub fn count_frame_abort(inout aborts: ChunkSeq[u64], frame: u64) {
    let _counted = aborts.try_set(frame, u64_at(in aborts, frame) +% 1);
}

pub fn count_unresolved_abort(inout aborts: ChunkSeq[u64]) {
    for i in 0..aborts.len() {
        count_frame_abort(inout aborts, i);
    }
}

pub fn record_handler(in ck: Ck, record: u64, start: u64, end: u64, effect: u32) -> u64 {
    let this = record *% CATCH_WIDTH;
    if u64_at(in ck.catches, this) != start || u64_at(in ck.catches, this +% 1) != end {
        return NONE64;
    }
    let name = wrapping_u32(u64_at(in ck.catches, this +% CATCH_NAME_OFFSET));
    let same = if effect == NONE32 {
        name_is_fail(in ck, name)
    } else {
        name == effect
    };
    if same {
        u64_at(in ck.catches, this +% CATCH_HANDLER_OFFSET)
    } else {
        NONE64
    }
}

pub fn catching_frame(in ck: Ck, in st: Proof, start: u64, end: u64, effect: u32) -> u64 {
    let mut outermost = NO_FRAME;
    let mut seen = false;
    let mut at: u64 = 0;
    for guard in 0..ck.catches.len() {
        if at >= ck.catches.len() {
            break;
        }
        let this = at;
        at = at +% CATCH_WIDTH;
        if u64_at(in ck.catches, this) != start || u64_at(in ck.catches, this +% 1) != end {
            continue;
        }
        let name = wrapping_u32(u64_at(in ck.catches, this +% CATCH_NAME_OFFSET));
        let same = if effect == NONE32 {
            name_is_fail(in ck, name)
        } else {
            name == effect
        };
        if !same {
            continue;
        }
        let frame = frame_of(in st, u64_at(in ck.catches, this +% CATCH_HANDLER_OFFSET));
        outermost = if !seen {
            frame
        } else if frame == NO_FRAME || outermost == NO_FRAME {
            NO_FRAME
        } else if frame < outermost {
            frame
        } else {
            outermost
        };
        seen = true;
    }
    if !seen {
        // A checkpoint outside every handled body has nothing to resolve.
        return if st.frame_start.is_empty() {
            NO_FRAME
        } else {
            UNSURE_FRAME
        };
    }
    outermost
}

pub fn count_abort(
    in ck: Ck,
    in frame_start: Slice[u64],
    inout aborts: ChunkSeq[u64],
    start: u64,
    end: u64,
    effect: u32,
) {
    let records = ck.catches.len() / CATCH_WIDTH;
    let mut seen = false;
    for frame in 0..frame_start.len() {
        let handler = frame_start.try_get(frame).unwrap_or(NONE64);
        let mut reached = false;
        for record in 0..records {
            let named = record_handler(in ck, record, start, end, effect);
            seen = seen || named != NONE64;
            reached = reached || named == handler;
        }
        if reached || !seen {
            count_frame_abort(inout aborts, frame);
        }
    }
}

pub fn kept_at(in st: Proof, k: u64) -> Kept {
    match st.kept.try_get(k) {
        Option::Some(x) => x,
        Option::None => Kept { frame: NONE64, index: NONE64, start: 0, end: 0, hits: 0 },
    }
}

pub fn keep(inout st: Proof, frame: u64, index: u64, start: u64, end: u64) {
    let id = u64_at(in st.frame_id, frame);
    for k in 0..st.kept.len() {
        let kept = kept_at(in st, k);
        if kept.frame == id && kept.index == index {
            let _counted = st.kept.try_set(k, Kept { frame: kept.frame, index: kept.index, start: kept.start, end: kept.end, hits: kept.hits +% 1 });
            return;
        }
    }
    st.kept.push(Kept { frame: id, index, start, end, hits: 1 });
}

pub fn revive_kept(inout st: Proof, id: u64, aborts: u64) -> bool {
    let mut revived = ChunkSeq::new[u64]();
    for k in 0..st.kept.len() {
        let kept = kept_at(in st, k);
        if kept.frame != id {
            continue;
        }
        let b = bound_at(in st, kept.index);
        if !b.consumed {
            continue;
        }
        if kept.hits != aborts || b.lin != LIN_YES {
            return false;
        }
        revived.push(kept.index);
    }
    st.revived = revived;
    true
}

pub fn forget_kept(inout st: Proof, id: u64) {
    let mut rest = ChunkSeq::new[Kept]();
    for k in 0..st.kept.len() {
        let kept = kept_at(in st, k);
        if kept.frame != id {
            rest.push(kept);
        }
    }
    st.kept = rest;
}

pub fn kept_report(in ck: Ck, inout st: Proof, id: u64) {
    let mut previous = NONE32;
    loop {
        let mut found = NONE64;
        for k in 0..st.kept.len() {
            let kept = kept_at(in st, k);
            if kept.frame != id {
                continue;
            }
            let b = bound_at(in st, kept.index);
            if !b.consumed {
                continue;
            }
            if previous != NONE32 && !name_before(in ck, previous, b.name) {
                continue;
            }
            if found == NONE64
                || name_before(in ck, b.name, bound_at(in st, kept_at(in st, found).index).name)
            {
                found = k;
            }
        }
        if found == NONE64 {
            break;
        }
        let kept = kept_at(in st, found);
        let b = bound_at(in st, kept.index);
        st.unwinds.push(FailUnwind {
            kind: if b.lin == LIN_NO {
                FINDING_KEPT_HANDLE
            } else {
                FINDING_KEPT
            },
            effect: NONE32,
            use_start: 0,
            use_end: 0,
            start: kept.start,
            end: kept.end,
            name: b.name,
            binding_start: b.start,
            binding_end: b.end,
        });
        previous = b.name;
    }
    forget_kept(inout st, id);
}

pub fn abort_report(in ck: Ck, inout st: Proof, start: u64, end: u64, effect: u32) {
    count_abort(in ck, in st.frame_start.as_slice(), inout st.frame_aborts, start, end, effect);
    let frame = catching_frame(in ck, in st, start, end, effect);
    // State guards precede live bindings, outermost first. A handler keeps
    // its own state and that of the handlers enclosing it when it catches.
    for i in 0..st.guards.len() {
        let guard = match st.guards.try_get(i) {
            Option::Some(g) => g,
            Option::None => {
                st.ok = false;
                return;
            },
        };
        if frame == UNSURE_FRAME {
            st.ok = false;
            return;
        }
        if frame != NO_FRAME && guard.depth <= frame {
            continue;
        }
        let origin = ex_at(in ck, guard.initializer);
        st.unwinds.push(FailUnwind {
            kind: FINDING_STATE_ABORT,
            effect,
            use_start: 0,
            use_end: 0,
            start,
            end,
            name: ex_type(in ck, guard.initializer),
            binding_start: origin.start,
            binding_end: origin.end,
        });
    }
    let mut previous = NONE32;
    loop {
        let mut found = NONE64;
        for i in 0..st.binds.len() {
            let b = bound_at(in st, i);
            if !b.owned || b.consumed || (b.lin == LIN_NO && b.drop == DROP_NO) {
                continue;
            }
            // A binding a later one of the same name shadows is out of
            // Rust's environment.
            if find(in st, b.name) != i {
                continue;
            }
            if b.lin == LIN_UNKNOWN || (b.lin == LIN_NO && b.drop == DROP_UNKNOWN) {
                st.ok = false;
                return;
            }
            if frame == UNSURE_FRAME && i < innermost_floor(in st) {
                st.ok = false;
                return;
            }
            if previous != NONE32 && !name_before(in ck, previous, b.name) {
                continue;
            }
            if found == NONE64 || name_before(in ck, b.name, bound_at(in st, found).name) {
                found = i;
            }
        }
        if found == NONE64 {
            break;
        }
        let b = bound_at(in st, found);
        previous = b.name;
        if frame != NO_FRAME && frame != UNSURE_FRAME && found < u64_at(in st.frame_floor, frame) {
            keep(inout st, frame, found, start, end);
            continue;
        }
        st.unwinds.push(FailUnwind {
            kind: if b.lin == LIN_NO {
                FINDING_ABORT_HANDLE
            } else {
                FINDING_ABORT
            },
            effect,
            use_start: 0,
            use_end: 0,
            start,
            end,
            name: b.name,
            binding_start: b.start,
            binding_end: b.end,
        });
    }
}
```

## Six real source mutations

Each change below replaces a single snippet in the exact source, then passed `check --json`, normal Lean emit, emitted module compile, and both listed witness theorems under standard axioms. To replay a mutation, use the source of the modified module and the proof's definitions from `def b` through `def report`, omitting the unrelated theorems. These are concrete controls, not a full symbolic-suite rerun against each mutant.

### Outer

Original:
```vesper
else if frame < outermost {
```
Replacement:
```vesper
else if frame > outermost {
```
```lean
theorem original_rejects : selected both ≠ some 0 := by decide +kernel
theorem changed_witness : selected both = some 1 := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Counts

Original:
```vesper
if reached || !seen {
```
Replacement:
```vesper
if !reached || !seen {
```
```lean
theorem original_rejects : count both ≠ some #[1,1] := by decide +kernel
theorem changed_witness : count both = some #[0,0] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Floor

Original:
```vesper
found < u64_at(in st.frame_floor, frame)
```
Replacement:
```vesper
found <= u64_at(in st.frame_floor, frame)
```
```lean
theorem original_rejects : observed both ≠ some (true,#[1,1],#[#[11,0,30,31,1]],#[#[20,81,30,31],#[20,82,30,31],#[0,1,30,31],#[0,2,30,31],#[22,3,30,31]]) := by decide +kernel
theorem changed_witness : observed both = some (true,#[1,1],#[#[11,0,30,31,1],#[11,1,30,31,1]],#[#[20,81,30,31],#[20,82,30,31],#[0,2,30,31],#[22,3,30,31]]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### First

Original:
```vesper
start: kept.start, end: kept.end, hits: kept.hits +% 1
```
Replacement:
```vesper
start: start, end: end, hits: kept.hits +% 1
```
```lean
theorem original_rejects : keptView second ≠ #[#[11,0,30,31,2]] := by decide +kernel
theorem changed_witness : keptView second = #[#[11,0,32,33,2]] := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Hits

Original:
```vesper
kept.hits != aborts || b.lin != LIN_YES
```
Replacement:
```vesper
kept.hits == aborts || b.lin != LIN_YES
```
```lean
theorem original_rejects : revive afterConsume 11 2 ≠ some (true,#[0]) := by decide +kernel
theorem changed_witness : revive afterConsume 11 2 = some (false,#[99]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

### Linear

Original:
```vesper
kept.hits != aborts || b.lin != LIN_YES
```
Replacement:
```vesper
kept.hits != aborts
```
```lean
theorem original_rejects : revive {afterConsume with binds := afterConsume.binds.setIfInBounds 0 (b 0 0 1 true)} 11 2 ≠ some (false,#[99]) := by decide +kernel
theorem changed_witness : revive {afterConsume with binds := afterConsume.binds.setIfInBounds 0 (b 0 0 1 true)} 11 2 = some (true,#[0]) := by decide +kernel
#print axioms original_rejects
#print axioms changed_witness
```

## Actual independent source/backend probes

The pinned CLI ran the existing six probes directly as independent .ves source files (including their comments); the original paths identify the exact fixture. The accepted control `caught-owner` passed `check --json` with `[]`, evaluator `run` and `jit` both printed 42, native `build` succeeded, the Linux x86-64 native executable exited 42. Each other source refused check with exit 1. E0402 was reported at each of the five invalid source cases; explicit raise also E0302. They are actual CLI/backend tests, not a proof tying the emitted row arrays to those syntax trees. The Stage2 comments on skipped moves expect E0309; the command-line checker reports E0402 as documented in the existing manuscript.

- `tests/wasm-probes/package-io/result_propagation_stops_at_the_matching_handler/caught-owner.probe`
- `tests/wasm-probes/package-io/result_propagation_stops_at_the_matching_handler/caught-local.probe`
- `tests/wasm-probes/package-io/result_propagation_stops_at_the_matching_handler/caught-skipped-move.probe`
- `tests/wasm-probes/package-io/fail_effect_calls_preserve_the_enclosing_obligations/fail-skips-move.probe`
- `tests/wasm-probes/package-io/fail_effect_calls_preserve_the_enclosing_obligations/raise-orphan.probe`
- `examples/rejected/error_unwind.ves`
