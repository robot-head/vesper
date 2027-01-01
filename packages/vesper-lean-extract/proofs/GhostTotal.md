# Ghost totality traversal: terminal lexical edges

The checker in `packages/vesper-check-diagnostics/src/ghost_purity.ves`
(source blob `4bf17134d2c99297cddfd4af7ce41890b63aa877`) checks erased
calls using a depth-first traversal of the recorded lexical call array.
It marks a callee active before traversing its children, rejects
unchecked active callees, and only marks a new callee checked after all
its children pass and the body is not flagged unproved.

The scalar decisions and abstract expansion model in
`GhostCorrespondence.lean` are complementary. This artifact concerns
the actual compiler-emitted recursive traversal and its mutable memo
state, for the explicit finite terminal-child boundary below.

## Correspondence and premises

The replay projection copies the production `total` and `Visit`
definitions verbatim, `ProofTarget` and `proof_step` from
`ghost_transfer.ves` (blob `350a166176579230b1d7478c362f6710982749d4`),
and `ProofCall` from `modal_state.ves`
(blob `cf502df6b8d5f10dfe7acf25565c2493e8177a57`).
The only replacement is the signature lookup: `Ast` contains a
read-only Boolean table, and its lookup must equal the production
`pure_signature(a, id)` for every queried ID. Input lexical call,
unproved-body and visit arrays must equal the corresponding production
arrays. Neither lexical resolution nor the construction of body
flags or the signature table is proved here.

- `proof_step_exact` relates the actual extracted guard to
  `!active && pure`, and `index_exact` relates the emitted widening
  to the natural target index.
- `immediate` proves that the actual fuelled entry leaves the
  entire memo array unchanged when the terminal decision exists.
  This covers checked intrinsics, unproved calls, absent memo rows,
  already-checked callees, and active or impure unchecked callees.
  Fuel: `extra + 10`. It does not establish that an arbitrary preexisting
  checked row is truthful; that is the caller's invariant.
- `scan_exact` proves the actual call-array loop returns the exact
  modeled Boolean and array at fuel `extra + 15 + 12*n` given
  `i.toNat + n = bound.toNat` and the terminal-child premise.
  A row owned by a different function is skipped. For matching rows
  only, the actual child call is executed and must have a terminal
  decision in the current memo state. Any rejected child returns
  false and leaves the input-to-the-loop array unchanged, because
  every such terminal child preserves it. Only after all rows
  succeed does the final unproved-body check and checked-bit update run.
- `fresh_entry` relates the complete emitted entry for a fresh
  unchecked inactive callee with a passing signature, present memo row,
  and call-array size below 2^64. It first writes the active row,
  then scans all lexical edges at fuel
  `extra + 30 + 12*calls.size`. The terminal-child premise is
  imposed on the state *after* entering this active row:
  `rowDecision` must return `some r` for every index, where
  `none` denotes a matching child requiring fresh recursive traversal.
  Nonmatching and missing rows automatically have a terminal decision.
- `rows_iff` characterizes the finite conjunction by all row indices.
  `fresh_checked_iff` combines the full extraction and conjunction:
  the returned result is true with exactly the original memo array
  updated at the target to `{active=false, checked=true}` iff
  every row passes and the target is not flagged unproved.
- `direct_cycle_row` and `direct_cycle_rejected` prove the actual
  fresh entry refuses a direct lexical self-edge and leaves the target
  active/uncommitted, under the same terminal-child hypothesis.

The finite theorem accounts for recursive calls to any immediate
terminal child but not fresh recursive grandchildren; arbitrary-depth
graph correctness or termination is not established. Concrete controls
add coverage of a two-level fresh traversal and a two-node mutual
cycle, without promoting those examples to a universal theorem.
As in production, failure can leave active bits set; callers abandon
the failed traversal rather than interpreting them as checked.

No theorem about source-program termination, ghost erasure, full
operational semantics, or machine code is claimed.

## Reproduction

Use the official bootstrap-vesper-4 Linux x86-64 executable built from
source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`:
[release archive](https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-4/vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz).
Archive SHA-256:
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`;
executable SHA-256:
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Save this exact standalone projection as `ghost_total.ves`, copy
`GhostTotal.lean` alongside it, and set the executable paths
`VESPER` and `LEAN`.

```vesper
pub copy enum ProofTarget {
    CheckedIntrinsic,
    CheckedCallee,
    UnprovedCall,
}

pub copy struct ProofCall {
    owner: u32,
    site: u32,
    target: u32,
    kind: ProofTarget,
    erased: bool,
}

copy struct Visit {
    active: bool,
    checked: bool,
}

pub fn proof_step(active: bool, pure: bool) -> bool {
    !active && pure
}

pub struct Ast {
    signatures: ChunkSeq[bool],
}

fn pure_signature(in a: Ast, id: u32) -> bool {
    a.signatures.try_get(widen_u64(id)) == Option::Some(true)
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

```sh
"$VESPER" check ghost_total.ves
"$VESPER" emit ghost_total.ves --emit lean -o GhostTotalExtract.lean
"$VESPER" emit ghost_total.ves --emit lean --no-opt -o GhostTotalNoOpt.lean
cmp GhostTotalExtract.lean GhostTotalNoOpt.lean
"$LEAN" -o GhostTotalExtract.olean GhostTotalExtract.lean
LEAN_PATH=. "$LEAN" GhostTotal.lean
```

Observed: check passed; optimized/no-opt generated Lean was
byte-identical; generation compiled; nine source/model theorems
and twelve concrete controls kernel-checked. `proof_step_exact`
has no axioms; all others report only the three standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
The concrete controls examine the result Boolean, memo array size,
and both possible rows through actual option reads. Cases include
leaf, active recursion, terminal body flag, unknown child, unrelated
owner, intrinsic child, impure signature, cached entry, cached child,
nested fresh child, mutual cycle, and absent target.

SHA-256 of projection:
`914235b2ada41183f679cedd15518420e3048257e9747a8db91785e7b9a59518`;
both emitted inputs:
`f66b23db6d76f39e530695ea86a5003d33597667bef61ab6fdd441e00055ba6a`;
combined proof:
`75ab7c3f1dab3976d4505976c89cd5cee202b9284b5c7db066ab41d53dca1998`.

## Mutation sensitivity

Make each of the following substitutions independently in the
Vesper projection, then check, emit and compile it. Keep the
`GhostTotalControls` observation definitions and only the named
original concrete theorem. Replaying that single theorem disproves it;
changing its expected result to the value shown proves the changed
witness against the mutated emitted unit.

| Single substitution | Original concrete theorem | Changed observation |
|---|---|---|
| `if visit.checked {` → `if visit.checked || visit.active {` | `active_cycle` | true, target checked rather than active |
| `if unproved.try_get(index) == Option::Some(true) {` → `if false {` | `unproved_body` | true, target checked rather than active |
| `child.owner == id &&` → `child.owner != id &&` | `unknown_child` | true, target checked rather than active |
| `Visit { active: false, checked: true }` → `Visit { active: false, checked: false }` | `leaf` | true, target neither active nor checked |

Observed for all four independent mutations: Vesper check passed,
compiler Lean emission and generated module compilation passed,
the original proposition was rejected as false by `decide`, and
the changed concrete witness passed with the three standard axioms.
This is concrete mutation sensitivity, not a claim that the full
symbolic proof was replayed on mutants.
