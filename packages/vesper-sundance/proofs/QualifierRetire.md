# Extracted qualifier retirement sweep

The bounded-qualifier inference implementation in
`packages/vesper-sundance/src/refine.ves` (production blob
`de92306f314063fea8d3fd0ddb50a49c459ea939`) invokes
`retire_unproved_under` to visit each candidate and retire
every alive candidate whose guarded query is not proved.
Existing `InferenceCorrespondence.lean` connects the extracted
storage, retirement and round operations to an abstract scan
with supplied solver answers. The artifact here checks the
actual emitted full retirement loop and returned count.

## Source correspondence and scope

The standalone projection copies the actual `Inference`,
`Candidates`, `Limits`, `Outcome`, `UnknownReason`,
`Functions`, and `TermList` records, and the complete
`is_alive`, `retire`, `admits`, `outcome`, and
`retire_unproved_under` definitions. The only replaced
operation boundary is the solver interaction:
`Context` and `Term` are projected to a finite answer table
and verdict, respectively; `instantiate` and `check_under`
return those projected answers without changing the table.

To apply the theorem to production, the input inference and
candidate records must equal the real records, and for every
alive row visited by the actual sequential sweep, the provided
row answer must agree with the actual instantiation or actual
guarded query at that row, with `None` when instantiation fails
(or the table has no row), and `Some verdict` when the
guarded query yields that verdict. The table is not assumed
to be a solver, and does not purport to reproduce the mutable
production solver context. In particular, correctness of
the actual solver verdict and generation of the table are
outside this proof.

- `live_exact`, `retire_exact`, `instantiate_exact`,
  `check_exact`, and `admits_exact` connect the emitted
  primitive operations to the row-bit, single clear,
  projected query and admission models.
- `sweep_exact` relates the actual emitted loop over a
  finite suffix to the recursive `sweep` model, given
  `i.toNat + n = bound.toNat`, at fuel
  `extra + 3 + 12*n`. `entry_exact` instantiates that
  theorem to the complete emitted entry, with
  `c.shape.size < 2^64`, fuel
  `extra + 5 + 12*c.shape.size`, initially zero
  retirement count, and every candidate row in the sequence.
- `cleared_others` and `cleared_here` give precise array
  lookup effects of a single clear. `sweep_row` proves the
  resulting row is set to zero if the index is inside the
  visited range and the original row is live and not proved;
  otherwise it retains its original option lookup value.
  The live guard is the exact production test for stored word
  1, not any nonzero value. `sweep_fields` establishes
  unchanged alive-array length, round count, status and
  reason.
- `count_congr` and `count_cleared_suffix` show that the
  count over the as-yet-unvisited suffix is independent of
  the clear at the current index. `sweep_count` identifies
  the mathematical returned retirement count (under exact
  loop and count nonwrapping bounds) with the count over
  the original row decisions. `sweep_changed` identifies
  the changed flag as its initial value or any actual
  retirement.
- `entry_observation` combines full extracted entry, exact
  count, per-row preservation/clearing, unchanged metadata,
  unchanged projected table, and exact changed flag
  under the finite candidate-size bound.

Only verdict zero (VALID) preserves an originally live row.
INVALID, UNKNOWN, missing instantiation, and other verdicts
cause retirement. A row already dead is not retired or counted
again. This is not a proof of solver soundness, general
qualifier inference, convergence over arbitrary accepted
programs, source entailment, or full native/wasm execution.

## Reproduction

Use official bootstrap-vesper-4 Linux x86-64 built from source
`8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`:
[release archive](https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-4/vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz).
Archive SHA-256:
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`;
executable SHA-256:
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Save this exact standalone projection as `qualifier_retire.ves`
in an isolated replay directory and copy `QualifierRetire.lean`
alongside it. Set absolute pinned executable paths `VESPER`
and `LEAN`.

```vesper
pub const VALID: u64 = 0;

pub copy enum UnknownReason {
    // A term the logic does not cover: a wrong sort, width, arity or function.
    UnsupportedTerm,
    // The query grew past `Limits::max_gates` or the builder refused a gate.
    QueryTooLarge,
    // The search spent `Limits::proof_budget` without a verdict.
    ProofBudgetSpent,
    // More applications of uninterpreted functions than `Limits::max_applications`.
    ApplicationLimit,
    // More candidate invariants than `Limits::max_qualifiers`.
    QualifierLimit,
    // Inference still changed after `Limits::max_rounds` rounds.
    RoundLimit,
}

pub struct Limits {
    pub max_gates: u64,
    pub proof_budget: u64,
    pub max_applications: u64,
    pub max_qualifiers: u64,
    pub max_rounds: u64,
}

pub struct Outcome {
    pub verdict: u64,
    // Set when the verdict is `UNKNOWN`.
    pub why: Option[UnknownReason],
}

fn outcome(verdict: u64, why: Option[UnknownReason]) -> Outcome {
    Outcome { verdict, why }
}

pub fn admits(in o: Outcome) -> bool {
    o.verdict == VALID
}

pub struct Candidates {
    shape: ChunkSeq[u64],
    left: ChunkSeq[u64],
    right: ChunkSeq[u64],
    // Set when a candidate was refused for `max_qualifiers`.
    truncated: bool,
}

pub struct Inference {
    alive: ChunkSeq[u64],
    rounds: u64,
    changed: bool,
    status: u64,
    why: Option[UnknownReason],
}

pub fn is_alive(in inf: Inference, index: u64) -> bool {
    inf.alive.try_get(index).unwrap_or(0) == 1
}

pub fn retire(inout inf.{alive, changed}: Inference, index: u64) {
    if inf.alive.try_get(index).unwrap_or(0) == 1 {
        let cleared = inf.alive.try_set(index, 0);
        inf.changed = true;
    }
}

// Project only the finite answers to queries visited by the original
// retirement sweep. None means instantiation refused. Some carries the
// exact verdict of the real guarded solver query at that row.
pub struct Context {
    answers: ChunkSeq[Option[u64]],
}

pub copy struct Term {
    verdict: u64,
}

// Keep the actual read-only input record types, even though the finite query
// boundary does not inspect their contents.
pub struct Functions {
    arity: ChunkSeq[u64],
    first_arg: ChunkSeq[u64],
    arg_kind: ChunkSeq[u64],
    arg_width: ChunkSeq[u64],
    result_kind: ChunkSeq[u64],
    result_width: ChunkSeq[u64],
    app_func: ChunkSeq[u64],
    app_arg_start: ChunkSeq[u64],
    app_arg_len: ChunkSeq[u64],
    app_result_start: ChunkSeq[u64],
    arg_wires: ChunkSeq[u64],
    result_wires: ChunkSeq[u64],
    // Set when an application was refused for `max_applications`, so that a
    // later query rejects instead of reasoning about a dropped application.
    overflowed: bool,
}
pub struct TermList {
    kinds: ChunkSeq[u64],
    widths: ChunkSeq[u64],
    defined: ChunkSeq[u64],
    starts: ChunkSeq[u64],
    wires: ChunkSeq[u64],
}

pub fn instantiate(
    inout ctx: Context,
    in c: Candidates,
    index: u64,
    in vars: TermList,
) -> Option[Term] {
    match ctx.answers.try_get(index) {
        Option::Some(Option::Some(verdict)) => Option::Some(Term { verdict }),
        Option::Some(Option::None) => Option::None,
        Option::None => Option::None,
    }
}

pub fn check_under(
    inout ctx: Context,
    in fs: Functions,
    reach: u64,
    in goal: Term,
    in limits: Limits,
) -> Outcome {
    outcome(goal.verdict, Option::None)
}

pub fn retire_unproved_under(
    inout inf: Inference,
    inout ctx: Context,
    reach: u64,
    in fs: Functions,
    in c: Candidates,
    in vars: TermList,
    in limits: Limits,
) -> u64 {
    let mut retired: u64 = 0;
    for i in 0..c.shape.len() {
        if !is_alive(in inf, i) {
            continue;
        }
        let proved = match instantiate(inout ctx, in c, i, in vars) {
            Option::Some(q) => admits(check_under(inout ctx, in fs, reach, in q, in limits)),
            Option::None => false,
        };
        if !proved {
            retire(inout inf, i);
            retired = retired +% 1;
        }
    }
    retired
}

```

```sh
"$VESPER" check qualifier_retire.ves
"$VESPER" emit qualifier_retire.ves --emit lean -o QualifierRetireExtract.lean
"$VESPER" emit qualifier_retire.ves --emit lean --no-opt -o QualifierRetireNoOpt.lean
cmp QualifierRetireExtract.lean QualifierRetireNoOpt.lean
"$LEAN" -o QualifierRetireExtract.olean QualifierRetireExtract.lean
LEAN_PATH=. "$LEAN" QualifierRetire.lean
```

Observed: exact source check passed; optimized/no-opt emitted
Lean matched byte-for-byte; the generated module compiled; the
combined proof kernel-checked all 16 source/model theorems and
seven concrete controls. One theorem (`check_exact`) uses no
axioms; the others report only `propext`, `Classical.choice`,
and `Quot.sound`, or a subset of those standard axioms.
Source SHA-256:
`2a9b7bf034c507a040fd030ae481d011c62aa90c07b36f1976143ff227eb4ef6`;
both emitted inputs:
`acc35a1a736bcf92919200276472325f815ced014d80ff0dfb723faaa8a7bf5e`;
combined proof:
`41bc9808b03d307dc7c519cc7a73367025958d6d1bd32fb68214adcb6901601b`.

Concrete controls cover mixed valid/unknown/dead/refused/invalid
rows, all-valid and all-dead sweeps, a prior changed flag,
missing answers, a short candidate scan, and an empty scan.
Their observation records the returned count, five row values,
the changed flag, round count, status and reason marker.

## Mutation sensitivity

Independently apply each substitution to the Vesper projection.
Run Vesper check, emit Lean and compile the resulting unit.
Retain the `QualifierRetireControls` definitions and just the
named original theorem `mixed_sweep`. Replay it against
the mutated emitted unit. It must be rejected as false; replacing
its expected observation with the changed value shown proves
the mutant witness.

| Single source change | Changed observation |
|---|---|
| `if !proved {` → `if proved {` | `some (1,#[0,1,0,1,1],true,3,2,true)` |
| `o.verdict == VALID` → `o.verdict == VALID || o.verdict == 2` | `some (2,#[1,1,0,0,0],true,3,2,true)` |
| `retired = retired +% 1;` → `retired = retired +% 2;` | `some (6,#[1,0,0,0,0],true,3,2,true)` |
| `if !is_alive(in inf, i) {` → `if is_alive(in inf, i) {` | `some (1,#[1,1,0,1,1],false,3,2,true)` |

Observed for all four real mutations: source checked, Lean
extraction and generated module compilation passed, the unchanged
concrete theorem was rejected as false by `decide`, and the
changed witness passed with only the standard three axioms.
This is concrete source mutation sensitivity, not full symbolic
mutation replay.
