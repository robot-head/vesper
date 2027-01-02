# Complete projections_sound control-flow replay (Chapter 1 item 7)

This extension replaces the earlier declaration-prefix success premise by
the **actual complete function's returned true** in the canonical
argument-permutation proof. It is a source-table replay, not a new checker
implementation or proof of the entire source compiler.

Exact main: `3992a8b5a015c95759ac22b2f95da9dfec8a0957`.
The full production `projections_sound` body is copied from
`packages/vesper-check-diagnostics/src/projections.ves` lines 720–883,
blob `adc73ca1bf06af512080977864bcf2743769aa68`, with explicit
adapter type/name/field-navigation substitutions only. The actual seven
false returns and the final true return are all retained. The exact
`covers_use`, `forwarded_within`, `receiver_projection`,
`receiver_selector`, `shared_use`, `copied_use`, `method_column`,
`writes_shared_column`, and `column_use_within` helper bodies are
included; the exact scratch-pool take/return bodies are copied from the
previously locked `util.ves`. The actual canonical direct_argument
producer, declared_path and overlaps are reused from the preceding modules.
The full adapter contains the earlier SoundCk declaration records and the
canonical Ck typed expression/function/name records. Type/path result,
checked mode, tiled type, expression type, method lookup, and column lookup
facts are explicitly supplied; they must correspond to the actual
upstream queries. The canonical NameUses, parent IDs and selectors are
supplied rows and require separate real-source production correspondence.
The field/column/name resolver and physical identity are **not** established.

The actual normal emitted full function carries a boolean, updated checker
and four diagnostic vectors. We prove:

- `full_outer_enter`: an actual successful outer loop step must enter
  its inner comparison block, carrying the actual mixed flag and full
  diagnostic state with no assumptions on the later tail result beyond
  the given returned true;
- `full_inner_advance` and `full_inner_done` prove the exact nested CFG
  advances (or finishes) using the previous actual arbitrary-fuel
  declared-path reconstruction and false-overlap proofs;
- `full_all_loops` by strong induction over emitted fuel establishes
  every earlier/later pair. The actual outer tail branch is reached only
  after the remaining declaration-index interval is exhausted; its
  post-declaration diagnostics can be arbitrary. No success premise for
  the truncated earlier declaration replay is needed;
- `projections_sound_pairwise` connects actual full normal emission
  returning true, with finite span lookup bound
  `9 * params.size + 6 ≤ fuel`, to canonical Pairwise;
- `validation_step_sound_argument` composes the above with the prior
  actual producer/validation argument permutation, requiring only the
  explicit same-selected-formal identity, caller's canonical row
  premises and finite existing count bounds. No assumed nonoverlap or
  prefix-success premise.
  
Full function true is **not** compiler acceptance or a proof of absent
diagnostics. Actual caller
`packages/vesper-check-diagnostics/src/ownership.ves` blob
`28ac851a42fe8aaa74228f41234d38bfecfc859a`
checks marked user projected parameters, and returns OWNERSHIP_PARAMETER
on false. On true it can produce projection-outside/mismatch and
shared-write findings, or decline later when a required binder span
cannot be obtained. The full replay retains these result vectors,
including true + nonempty outside/shared-assignment/tiled shared-write.
This proof does not establish caller-wide diagnostic acceptance, all
real-source typed binding/field identity, cross-formal alias separation,
physical owner occurrence, version/reborrow correspondence or the
complete source-to-PCG theorem.

## Evidence

Pinned CLI SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`;
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`, trust=0.
Expanded exact Vesper source SHA256
`2f2f5f554b5c1d8da5a3632035bc44edf27432da2fff1709c065907e2e46eb39`,
normal emitted Lean SHA256
`f2269c668b061f1421f693d35d5ed127637bdfba57b3af72e99a16cd98a2b6e0`
(2,792,915 bytes). Twelve actual current-main blob locks verified,
including the actual ownership caller.

All prior 198 distinct kernel statements rechecked against this larger
emission. Six new arbitrary full-result symbolic statements plus one
actual concrete emitted case 7 at fuel256 (true, outside count1) yield
**205 distinct** clean statements, standard axioms propext,
Classical.choice, Quot.sound as applicable. The earlier main overlap
replay and duplicate namespace-copy statements remain excluded from this
count. The attempted all-18 concrete kernel observation reductions exited
137 at fuel2000 and at fuel256; only the isolated bounded case 7 was
kernel-proved. The remaining 17 concrete observations are runtime-only.
No proof claim for the resource-exhausted attempts.

The 18 full-result source controls, previous 28 and previous 21 each
checked with [] and evaluator value42 and Linux-native exit42. The full
runtime oracle includes clean/no-uses, duplicate overlap, mixed copy vs
linear/infer/tiled, valid covered use, valid outside recorded, unknown
field refusal, shared noncopy refusal, shared copy via binary use,
shared-assignment diagnostic, unresolved mixed site, other binder skip,
homogeneous forwarding vs mixed refusal, tiled shared write and tiled
uncovered column. Input query facts are synthetic canonical rows;
the actual control flow and actual return/diagnostic counts are exercised.

Six genuine source mutations of the complete body, all separately check[]
and build, with changed evaluator/native outputs against the unchanged
oracle (runtime evidence, not mutant kernel proof):

| Mutation in full_projections_sound only | Value / exit |
| --- | --- |
| E0301 `if overlaps(in path, in earlier) {` → `if false {` | 101 |
| mixed type guard `if mixed\n        && (param.ty` → `if false && mixed\n        && (param.ty` | 103 |
| final `outside.push(at);` → `() ;` | 107 |
| shared-use guard `if mixed\n                    && path_pass` → `if false && mixed\n                    && path_pass` | 109 |
| remove `&& !mixed` from homogeneous forwarded-selector guard | 115 |
| tiled-write `shared_writes.push(id);` → `() ;` | 116 |

No JIT, hosted CI, production source, Rust, gates, merge or item 7
closure claim.

## Reproduction

Keep the previous exact 47,892-byte `replay_final.ves` and
`sound_fragment.ves` from the previous replay. The complete full fragment
below is appended without replacing prior source. Final blank line is
intentional. The actual current run used the full main; run the previous
28 or 21 runtime oracles separately by choosing the original_main or
sound_main entry point respectively.

```sh
awk '/^```vesper$/{p=1;next}/^```$/{p=0}p' \
  "$proofs/CanonicalProjectionFullSoundReplay.md" >full_fragment.ves
cat replay_final.ves sound_fragment.ves full_fragment.ves |
  sed -e 's/^fn main() -> u64 {/fn original_main() -> u64 {/' \
      -e 's/^fn full_main() -> u64 {/fn main() -> u64 {/' >replay.ves
sha256sum replay.ves
"$VESPER" check --json replay.ves
"$VESPER" run replay.ves --fuel 100000000
"$VESPER" build replay.ves -o replay
./replay # expected exit42
"$VESPER" emit replay.ves --emit lean >Extract.lean
sha256sum Extract.lean
"$LEAN" --trust=0 -o Extract.olean Extract.lean
# Recompile all prior modules against this Extract.olean in their exact
# earlier documented import order, including ProjectionCorrespondenceLinked.
for name in FullOuter FullInner FullAdmission FullObservationsBounded; do
  cp "$proofs/CanonicalProjection${name}Proof.lean" "$name.lean"
  LEAN_PATH="$work" "$LEAN" --trust=0 -o "$name.olean" "$name.lean"
done
```

## Exact full source fragment

```vesper

// Full control-flow replay adapter. All type/column/method facts are supplied
// results of the named production query, not a proof of that query. The original
// Ck is the canonical resolved source-table adapter already used in the replay.
const METHOD_SELECTOR: u64 = 9223372036854775808;
const E_BLOCK: u8 = 8;
const E_UNARY: u8 = 11;
const E_BINARY: u8 = 12;
const E_IF: u8 = 13;
const E_RETURN: u8 = 15;
const E_ASSIGN: u8 = 16;
pub enum TyMode: _ { Copy = 0, Affine = 1, Linear = 2 }

pub copy struct SoundTailMode {
    ty: u32,
    start: u64,
    mode: u8,
}
pub copy struct SoundTailMethod {
    ty: u32,
    method: u32,
    f: u32,
}
pub copy struct SoundTailColumn {
    call_start: u64,
    call_end: u64,
    method: u32,
    column: u32,
}
pub struct SoundTailTypes { infer: u32 }
pub struct SoundTailContext { types: SoundTailTypes }
pub struct SoundTailWork { ids: ChunkSeq[ChunkSeq[u32]] }
pub struct FullSoundCk {
    base: SoundCk,
    core: Ck,
    ctx: SoundTailContext,
    work: SoundTailWork,
    // Result type associated with each base field-path fact; aligned rows.
    types: ChunkSeq[u32],
    checked_modes: ChunkSeq[SoundTailMode],
    tiled_types: ChunkSeq[u32],
    expression_types: ChunkSeq[u32],
    methods: ChunkSeq[SoundTailMethod],
    columns: ChunkSeq[SoundTailColumn],
    tiled_writes: ChunkSeq[u32],
    tiled_metadata: ChunkSeq[u32],
}
impl FullSoundCk {
    pub fn param(in self, i: u64) -> ParamSig { self.base.param(i) }
    pub fn ex(in self, i: u32) -> Ex { self.core.ex(i) }
    pub fn ex_start(in self, i: u32) -> u64 { self.core.ex(i).start }
    pub fn ex_kind(in self, i: u32) -> u8 { self.core.ex(i).kind }
    pub fn fsig(in self, i: u32) -> FnSig { self.core.fsig(i) }
}
pub struct SoundTailIds { values: ChunkSeq[u32] }
fn full_id_at(in parents: SoundTailIds, i: u64) -> Option[u32] {
    let n = parents.values.try_get(i).unwrap_or(NONE32);
    if n == NONE32 { Option::None } else { Option::Some(n) }
}
fn has_u32(in a: ChunkSeq[u32], v: u32) -> bool {
    for i in 0..a.len() {
        if a.try_get(i) == Option::Some(v) { return true; }
    }
    false
}
fn full_field_path(inout ck: FullSoundCk, ty: u32, in path: ChunkSeq[u32]) -> Option[u32] {
    for i in 0..ck.base.facts.len() {
        let f = ck.base.facts.try_get(i).unwrap_or(PathFact { ty: NONE32, at: 0, len: 0, column: false });
        if f.ty != ty || f.column || f.len != path.len() { continue; }
        let mut match_path = true;
        for j in 0..f.len {
            if ck.base.symbols.try_get(f.at +% j) != path.try_get(j) { match_path = false; break; }
        }
        if match_path { return ck.types.try_get(i); }
    }
    Option::None
}
fn full_column_path(in ck: FullSoundCk, ty: u32, in path: ChunkSeq[u32]) -> bool {
    has_fact(in ck.base, ty, in path, true)
}
fn full_checked_mode_at(in ck: FullSoundCk, ty: u32, start: u64) -> u8 {
    for i in 0..ck.checked_modes.len() {
        if let Option::Some(f) = ck.checked_modes.try_get(i) {
            if f.ty == ty && f.start == start { return f.mode; }
        }
    }
    // Missing facts fail closed for shared-copy and mixed-linear gates.
    TyMode::Linear
}
fn full_is_tiled_seq(in ck: FullSoundCk, ty: u32) -> bool {
    has_u32(in ck.tiled_types, ty)
}
fn full_ex_type(in ck: FullSoundCk, id: u32) -> u32 {
    ck.expression_types.try_get(widen_u64(id)).unwrap_or(NONE32)
}
fn full_ex_site(in ck: FullSoundCk, id: u32) -> u64 {
    ex_site(in ck.core, id)
}
fn full_method_fn(in ck: FullSoundCk, ty: u32, method: u32) -> u32 {
    for i in 0..ck.methods.len() {
        if let Option::Some(f) = ck.methods.try_get(i) {
            if f.ty == ty && f.method == method { return f.f; }
        }
    }
    NONE32
}
fn full_call_column(in ck: FullSoundCk, call: Ex, method: u32) -> Option[u32] {
    for i in 0..ck.columns.len() {
        if let Option::Some(f) = ck.columns.try_get(i) {
            if f.call_start == call.start && f.call_end == call.end && f.method == method {
                if f.column != NONE32 { return Option::Some(f.column); }
                return Option::None;
            }
        }
    }
    Option::None
}
fn full_tiled_writes(in ck: FullSoundCk, method: u32) -> bool {
    has_u32(in ck.tiled_writes, method)
}
fn full_tiled_metadata(in ck: FullSoundCk, method: u32) -> bool {
    has_u32(in ck.tiled_metadata, method)
}
fn full_direct_argument(in ck: FullSoundCk, start: u64, end: u64, pass: u8) -> (u32,u32,u64) {
    direct_argument(in ck.core, start, end, pass)
}
pub fn full_take_vector[T](inout pool: ChunkSeq[ChunkSeq[T]]) -> ChunkSeq[T] {
    match pool.pop() {
        Option::Some(values) => values,
        Option::None => ChunkSeq::new[T](),
    }
}
pub fn full_return_vector[T: mod affine](inout pool: ChunkSeq[ChunkSeq[T]], sink values: ChunkSeq[T]) {
    let mut buf = values;
    buf.clear();
    pool.push(sink buf);
}

pub struct NameUses {
    pub heads: ChunkSeq[u32],
    pub next: ChunkSeq[u32],
}
fn full_covers_use(in proj: Projections, pi: u64, in chain: ChunkSeq[u32]) -> bool {
    for k in 0..path_count(in proj, pi) {
        let path = declared_path(in proj, pi, k);
        if path.len() <= chain.len() && overlaps(in path, in chain) {
            return true;
        }
    }
    false
}

fn full_forwarded_within(in proj: Projections, pi: u64, in base: ChunkSeq[u32], selected: u64) -> bool {
    if selected == NONE64 || path_count(in proj, selected) == 0 {
        return false;
    }
    let mut chain: ChunkSeq[u32] = ChunkSeq::new[u32]();
    for k in 0..path_count(in proj, selected) {
        chain.clear();
        chain.extend(in base.as_slice());
        let suffix = declared_path(in proj, selected, k);
        chain.extend(in suffix.as_slice());
        if !full_covers_use(in proj, pi, in chain) {
            return false;
        }
    }
    true
}

pub fn full_receiver_projection(in ck: FullSoundCk, in proj: Projections, ty: u32, method: u32) -> u64 {
    let f = full_method_fn(in ck, ty, method);
    if f == NONE32 {
        return NONE64;
    }
    let sig = ck.fsig(f);
    if sig.effect != NONE32 || sig.param_count == 0 {
        return NONE64;
    }
    let p = ck.param(widen_u64(sig.param_start));
    if p.projections == 0 {
        return NONE64;
    }
    let pi = projected_at(in proj, p.start, p.end);
    if pi == NONE64 || path_count(in proj, pi) != widen_u64(p.projections) {
        return NONE64;
    }
    pi
}

fn full_receiver_selector(in ck: FullSoundCk, in proj: Projections, ty: u32, selector: u64) -> u64 {
    if selector < METHOD_SELECTOR || selector == NONE64 {
        return selector;
    }
    full_receiver_projection(in ck, in proj, ty, wrapping_u32(selector -% METHOD_SELECTOR))
}

fn full_shared_use(
    in ck: FullSoundCk,
    tip: u32,
    inout shared_assignments: ChunkSeq[u32],
    inout reborrows: ChunkSeq[u32],
) -> bool {
    for i in (widen_u64(tip) +% 1)..ck.core.exs.len() {
        let ex = ck.ex(wrapping_u32(i));
        if ex.kind == E_ASSIGN && ex.x == tip {
            shared_assignments.push(wrapping_u32(i));
            return true;
        }
        if (ex.kind == E_BINARY && (ex.x == tip || ex.z == tip))
            || (ex.kind == E_ASSIGN && ex.z == tip)
            || ((ex.kind == E_UNARY || ex.kind == E_BLOCK || ex.kind == E_IF || ex.kind == E_RETURN)
                && ex.x == tip)
        {
            return true;
        }
    }
    let place = ck.ex(tip);
    let (argument, _, _) = full_direct_argument(in ck, place.start, place.end, TyPass::Inout);
    if argument == tip {
        reborrows.push(tip);
        return true;
    }
    false
}

fn full_copied_use(in ck: FullSoundCk, tip: u32) -> bool {
    let ty = full_ex_type(in ck, tip);
    ty != NONE32 && full_checked_mode_at(in ck, ty, ck.ex(tip).start) == TyMode::Copy
}

fn full_method_column(in ck: FullSoundCk, id: u32, method: u32) -> Option[u32] {
    for i in 0..ck.core.exs.len() {
        if ck.ex_kind(wrapping_u32(i)) != E_CALL {
            continue;
        }
        let call = ck.ex(wrapping_u32(i));
        let callee = ck.ex(call.x);
        if callee.kind == E_FIELD && callee.x == id {
            return full_call_column(in ck, call, method);
        }
    }
    Option::None
}

fn full_writes_shared_column(in ck: FullSoundCk, in proj: Projections, pi: u64, id: u32, selector: u64) -> bool {
    let method = wrapping_u32(selector -% METHOD_SELECTOR);
    if !full_tiled_writes(in ck, method) {
        return false;
    }
    let Option::Some(column) = full_method_column(in ck, id, method) else {
        return false;
    };
    for k in 0..path_count(in proj, pi) {
        let path = declared_path(in proj, pi, k);
        if path_pass(in proj, pi, k) == TyPass::In
            && path.len() == 1
            && u32_at(in path, 0) == column
        {
            return true;
        }
    }
    false
}

fn full_column_use_within(inout ck: FullSoundCk, in proj: Projections, pi: u64, id: u32, selector: u64) -> bool {
    let method = wrapping_u32(selector -% METHOD_SELECTOR);
    if full_tiled_metadata(in ck, method) {
        return true;
    }
    let Option::Some(column) = full_method_column(in ck, id, method) else {
        return false;
    };
    let mut chain: ChunkSeq[u32] = full_take_vector[u32](inout ck.work.ids);
    chain.push(column);
    let covered = full_covers_use(in proj, pi, in chain);
    full_return_vector[u32](inout ck.work.ids, sink chain);
    covered
}

pub fn full_projections_sound(
    inout ck: FullSoundCk,
    in proj: Projections,
    p: u32,
    inout shared_assignments: ChunkSeq[u32],
    inout reborrows: ChunkSeq[u32],
    inout outside: ChunkSeq[u32],
    inout shared_writes: ChunkSeq[u32],
    in parents: SoundTailIds,
    in uses: NameUses,
    in selectors: ChunkSeq[u64],
    lo: u64,
    hi: u64,
) -> bool {
    let param = ck.param(widen_u64(p));
    let pi = projected_at(in proj, param.start, param.end);
    if pi == NONE64 {
        return false;
    }
    let count = path_count(in proj, pi);
    let mut mixed = false;
    for k in 0..count {
        let pass = path_pass(in proj, pi, k);
        if pass != param.pass {
            // The ordinary ownership walk already checks all mutable paths
            // of the parameter. Do not generalize this to moves or out loans.
            if param.pass != TyPass::Inout || pass != TyPass::In {
                return false;
            }
            mixed = true;
        }
        let path = declared_path(in proj, pi, k);
        // E0300: the projection is a field path of the parameter's type, or a
        // column of the tiled sequence it is.
        if path.is_empty()
            || (full_field_path(inout ck, param.ty, in path).is_none()
                && !full_column_path(in ck, param.ty, in path))
        {
            return false;
        }
        // E0301: no two projections overlap.
        for j in 0..k {
            let earlier = declared_path(in proj, pi, j);
            if overlaps(in path, in earlier) {
                return false;
            }
        }
    }
    // A tiled sequence's columns are distinct places whatever it holds; a write
    // of an `in` column is E0307 at the method that names it.
    if mixed
        && (param.ty == NONE32
            || param.ty == ck.ctx.types.infer
            || (!full_is_tiled_seq(in ck, param.ty)
                && full_checked_mode_at(in ck, param.ty, param.start) == TyMode::Linear))
    {
        return false;
    }
    // E0304: each use of the parameter reaches into a declared path.
    // Only the name's own uses are walked: every expression of the module for
    // every projected parameter is quadratic.
    let mut next = uses.heads.try_get(widen_u64(param.name)).unwrap_or(NONE32);
    while next != NONE32 {
        let id = next;
        next = u32_at(in uses.next, widen_u64(id));
        // A same-named parameter of another function is not a use of this one.
        // Most uses are another function's, so the row is not copied to see it.
        let start = ck.ex_start(id);
        if start < lo || start >= hi {
            continue;
        }
        let ex = ck.ex(id);
        if ex.y != 0 {
            continue;
        }
        let site = full_ex_site(in ck, id);
        if site != NONE64 && site != param.start {
            continue;
        }
        // A tiled sequence's methods reach its columns, which no field path
        // names.
        let selector = selectors.try_get(widen_u64(id)).unwrap_or(NONE64);
        if selector != NONE64
            && selector >= METHOD_SELECTOR
            && param.ty != NONE32
            && full_is_tiled_seq(in ck, param.ty)
        {
            if mixed && full_writes_shared_column(in ck, in proj, pi, id, selector) {
                shared_writes.push(id);
            } else if !full_column_use_within(inout ck, in proj, pi, id, selector) {
                outside.push(id);
            }
            continue;
        }
        let mut chain: ChunkSeq[u32] = full_take_vector[u32](inout ck.work.ids);
        let mut at = id;
        for guard in 0..ck.core.exs.len() {
            let parent = match full_id_at(in parents, widen_u64(at)) {
                Option::Some(found) => found,
                Option::None => {
                    break;
                },
            };
            chain.push(ck.ex(parent).y);
            at = parent;
        }
        let mut within = false;
        for k in 0..count {
            let path = declared_path(in proj, pi, k);
            if path.len() <= chain.len() && overlaps(in path, in chain) {
                // What is read through an `in` path is copied: a value that
                // is not `Copy` would move out of the shared path. A tiled
                // method copies the column's element, not its receiver.
                if mixed
                    && path_pass(in proj, pi, k) == TyPass::In
                    && (site == NONE64
                        || (!full_is_tiled_seq(in ck, param.ty) && !full_copied_use(in ck, at))
                        || !full_shared_use(in ck, at, inout shared_assignments, inout reborrows))
                {
                    return false;
                }
                within = true;
            }
        }
        // Mixed-mode parameters keep the whole-place rule: a forwarded
        // selector could otherwise mutate a shared branch.
        // The receiver of a method call on the parameter or on one of its
        // fields, whose own projection decides what the call lends.
        let receiver_ty = if chain.is_empty() {
            param.ty
        } else {
            full_field_path(inout ck, param.ty, in chain).unwrap_or(NONE32)
        };
        if !within
            && !mixed
            && full_forwarded_within(
                in proj,
                pi,
                in chain,
                full_receiver_selector(
                    in ck,
                    in proj,
                    receiver_ty,
                    selectors.try_get(widen_u64(at)).unwrap_or(NONE64),
                ),
            )
        {
            continue;
        }
        if !within {
            // Only a resolved, valid field path has exactly the E0304
            // finding here. Unknown fields can add a separate type error.
            if site != param.start
                || chain.is_empty()
                || full_field_path(inout ck, param.ty, in chain).is_none()
            {
                return false;
            }
            outside.push(at);
        }
        full_return_vector[u32](inout ck.work.ids, sink chain);
    }
    true
}

fn full_new_ck() -> FullSoundCk {
    FullSoundCk {
        base: SoundCk { params: ChunkSeq::new[ParamSig](), facts: ChunkSeq::new[PathFact](), symbols: ChunkSeq::new[u32]() },
        core: new_ck(),
        ctx: SoundTailContext { types: SoundTailTypes { infer: 99 } },
        work: SoundTailWork { ids: ChunkSeq::new[ChunkSeq[u32]]() },
        types: ChunkSeq::new[u32](), checked_modes: ChunkSeq::new[SoundTailMode](),
        tiled_types: ChunkSeq::new[u32](), expression_types: ChunkSeq::new[u32](),
        methods: ChunkSeq::new[SoundTailMethod](), columns: ChunkSeq::new[SoundTailColumn](),
        tiled_writes: ChunkSeq::new[u32](), tiled_metadata: ChunkSeq::new[u32](),
    }
}
pub fn full_admission_observe(i: u64) -> (bool, u64, u64, u64, u64) {
    let mut p = Projections { params: ChunkSeq::new[ProjParam](), paths: ChunkSeq::new[ProjPath](), syms: ChunkSeq::new[u32](), valid: true, mismatches: ChunkSeq::new[u32]() };
    let mut ck = full_new_ck();
    let param = ParamSig { pass: TyPass::Inout, name: 1, ty: 10, projections: 0, start: 1, end: 2 };
    ck.base.params.push(param);
    ck.core.params.push(param);
    p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
    let mixed = i == 2 || i == 3 || i == 4 || i == 5 || (i >= 9 && i <= 12) || i == 15 || i == 16 || i == 17;
    let first_pass = if mixed { TyPass::In } else { TyPass::Inout };
    add_row(inout p, inout ck.base, first_pass, 1, 1, 0, true, false);
    add_row(inout p, inout ck.base, TyPass::Inout, 1, if i == 1 { 1 } else { 2 }, 0, true, false);
    ck.types.push(20); ck.types.push(20);
    if i == 4 { ck.ctx.types.infer = 10; }
    ck.checked_modes.push(SoundTailMode { ty: 10, start: 1, mode: if i == 3 || i == 5 { TyMode::Linear } else { TyMode::Copy } });
    if i == 5 || i == 16 || i == 17 { ck.tiled_types.push(10); }
    let mut parents = SoundTailIds { values: ChunkSeq::new[u32]() };
    let mut uses = NameUses { heads: ChunkSeq::new[u32](), next: ChunkSeq::new[u32]() };
    let mut selectors = ChunkSeq::new[u64]();
    if i >= 6 {
        uses.heads.push(NONE32); uses.heads.push(0); uses.next.push(NONE32);
        let root = ex_row(E_NAME, 5, 6, 1, 0, 0);
        ck.core.exs.push(root);
        ck.core.ex_sites.push(if i == 12 { NONE64 } else if i == 13 { 88 } else { 1 });
        ck.expression_types.push(10);
        if i == 14 || i == 15 {
            // Homogeneous forwarding can select a second formal's subset.
            parents.values.push(NONE32);
            selectors.push(1);
            p.params.push(ProjParam { start: 3, end: 4, first: 2, count: 1 });
            add_row(inout p, inout ck.base, TyPass::Inout, 1, 1, 0, true, false);
            ck.types.push(20);
        } else {
            parents.values.push(1); parents.values.push(NONE32);
            let mut field = ex_row(E_FIELD, 5, 8, 0, 0, 0);
            field.y = if i == 7 || i == 8 { 3 } else { 1 };
            ck.core.exs.push(field);
            ck.core.ex_sites.push(NONE64);
            ck.expression_types.push(if i == 9 { NONE32 } else { 20 });
            if i == 7 {
                // A type-valid but uncovered field, tracked as E0304.
                let at = ck.base.symbols.len();
                ck.base.symbols.push(3);
                ck.base.facts.push(PathFact { ty: 10, at, len: 1, column: false });
                ck.types.push(20);
            }
            if i == 10 || i == 11 || i == 12 {
                ck.checked_modes.push(SoundTailMode { ty: 20, start: 5, mode: TyMode::Copy });
                ck.core.exs.push(ex_row(if i == 11 { E_ASSIGN } else { E_BINARY }, 9, 10, 1, 0, 0));
                ck.core.ex_sites.push(NONE64);
            }
            if i == 16 || i == 17 {
                // Actual method-column lookup scans for a call wrapping root.
                selectors.push(METHOD_SELECTOR +% 7);
                ck.core.exs.push(ex_row(E_CALL, 9, 10, 1, 0, 0));
                ck.core.ex_sites.push(NONE64);
                ck.columns.push(SoundTailColumn { call_start: 9, call_end: 10, method: 7, column: if i == 16 { 1 } else { 3 } });
                ck.tiled_writes.push(7);
            }
        }
    }
    let mut shared = ChunkSeq::new[u32]();
    let mut reborrows = ChunkSeq::new[u32]();
    let mut outside = ChunkSeq::new[u32]();
    let mut writes = ChunkSeq::new[u32]();
    let ok = full_projections_sound(inout ck, in p, 0, inout shared, inout reborrows, inout outside, inout writes,
        in parents, in uses, in selectors, 0, 20);
    // Counts reflect actual recorded diagnostic rows, not merely the boolean.
    (ok, shared.len(), reborrows.len(), outside.len(), writes.len())
}
fn full_main() -> u64 {
    if full_admission_observe(0) != (true, 0, 0, 0, 0) { return 100; }
    if full_admission_observe(1) != (false, 0, 0, 0, 0) { return 101; }
    if full_admission_observe(2) != (true, 0, 0, 0, 0) { return 102; }
    if full_admission_observe(3) != (false, 0, 0, 0, 0) { return 103; }
    if full_admission_observe(4) != (false, 0, 0, 0, 0) { return 104; }
    if full_admission_observe(5) != (true, 0, 0, 0, 0) { return 105; }
    if full_admission_observe(6) != (true, 0, 0, 0, 0) { return 106; }
    if full_admission_observe(7) != (true, 0, 0, 1, 0) { return 107; }
    if full_admission_observe(8) != (false, 0, 0, 0, 0) { return 108; }
    if full_admission_observe(9) != (false, 0, 0, 0, 0) { return 109; }
    if full_admission_observe(10) != (true, 0, 0, 0, 0) { return 110; }
    if full_admission_observe(11) != (true, 1, 0, 0, 0) { return 111; }
    if full_admission_observe(12) != (false, 0, 0, 0, 0) { return 112; }
    if full_admission_observe(13) != (true, 0, 0, 0, 0) { return 113; }
    if full_admission_observe(14) != (true, 0, 0, 0, 0) { return 114; }
    if full_admission_observe(15) != (false, 0, 0, 0, 0) { return 115; }
    if full_admission_observe(16) != (true, 0, 0, 0, 1) { return 116; }
    if full_admission_observe(17) != (true, 0, 0, 1, 0) { return 117; }
    42
}

```
