# Extracted escrow completion transition

The split-frame escrow pool in
`packages/vesper-pulse-native/src/escrow.ves` (source blob
`ba786a848f22914b8f2e824d17e5c2fa76db2950`) accepts a terminal
operation completion only when it refers to the right pool, cell
generation and ticket, the ticket has not already been set, and
at least one operation remains outstanding. This proof concerns
the actual emitted full state transition, complementing the
scalar completion-decision evidence in #12057/#12059 and the
model in `FiberLease.lean`.

## Source correspondence and bounds

The standalone extraction below copies the entire production
`EscrowPool`, `Terminal`, `CellState`, `ReapToken` declarations
and the actual bodies of `remaining_after`, `cell_state`,
`set_cell_state`, `terminal_at`, `escrow_complete_at`, and
`escrow_complete`. None of these functions is replaced or
projected.

- `cell_read` and `terminal_read` give the exact emitted
  optional lookup with production fallback values.
  `remaining_exact` characterizes the emitted decision as
  generation match, in-range ticket index, unset terminal word,
  and nonzero outstanding count.
- `completion_exact` gives the **entire** emitted transition,
  either `(false,pool)` or `(true,commit pool token index result)`.
  `accepted_iff`, `refusal_unchanged`, and `success_exact`
  express the exact guards and both outcomes. The commit changes
  only the terminal array entry and corresponding cell state,
  using the original generation and compensation step and a
  decrement of one; the rest of the pool fields are preserved.
  This first equality is over the actual total array operations,
  including their default values and ignored out-of-bounds
  `try_set` behavior, not an assumption that every write succeeds.
- `slab_slot` proves the computed terminal position equals
  the natural `cell * max_tickets + index`, without wrap,
  and is a valid array position, given the valid slab shape
  `terminal.size = cells.size * max_tickets.toNat`,
  `terminal.size < 2^64`, a valid cell index and an index less
  than `max_tickets`.
- `committed_terminal` and `committed_cell` characterize
  the actual reads following the two exact writes, under
  their respective bounds. `remaining_decreases` shows the
  positive remaining count decreases by one as a natural
  number, not just by a modular word.
- `repeated_refusal` establishes that after the actual
  accepted transition, presenting the same token and ticket
  again with any other result is rejected and leaves the
  first updated pool entirely unchanged, under the slab
  and cell premises. `other_terminal_preserved` and
  `other_cell_preserved` characterize all other array indices.
  `different_ticket_slot` and `delivered_preserved` connect
  non-aliasing of distinct ticket indices within the cell
  to preservation of the other ticket read after an actual
  accepted transition.
- `wrapper_exact` gives the exact emitted one-operation
  wrapper: it delegates at index zero if and only if the
  token names exactly one operation; otherwise it returns
  false and the original pool.

The slab-shape and valid cell premises are intentionally explicit
because the production transition ignores the result of each
`try_set`. The functions do not alone establish that arbitrary
fabricated pools or tokens satisfy the invariant. No proof of
slab creation, token authenticity, all-task scheduling,
concurrency, reclamation, or whole-pool ownership is claimed.

## Reproduction

Use the official bootstrap-vesper-4 Linux x86-64 compiler built
from source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`:
[release archive](https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-4/vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz).
Archive SHA-256:
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`.
Executable SHA-256:
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Save the exact standalone source as `escrow_transition.ves`
in a replay directory. Copy `EscrowTransition.lean` alongside
it and set the pinned absolute executable paths `VESPER`
and `LEAN`.

```vesper
copy struct Terminal {
    set: bool,
    value: u64,
}

copy struct CellState {
    generation: u64,
    remaining: u64,
    step: u64,
}

pub struct EscrowPool {
    id: u64,
    bytes: u64,
    stride: u64,
    max_tickets: u64,
    slab: ChunkSeq[u8],
    cells: ChunkSeq[CellState],
    terminal: ChunkSeq[Terminal],
    free: ChunkSeq[u64],
    ring: ChunkSeq[u64],
    ring_head: u64,
    ring_len: u64,
}

pub copy struct ReapToken {
    pub pool: u64,
    pub cell: u64,
    pub generation: u64,
    /// The number of operations the submission waits for.
    pub operations: u64,
}

pub fn remaining_after(
    current: u64,
    issued: u64,
    index: u64,
    count: u64,
    occupied: bool,
    remaining: u64,
) -> Option[u64] {
    if current == issued && index < count && !occupied {
        if remaining == 0 {
            Option::None
        } else {
            Option::Some(remaining -% 1)
        }
    } else {
        Option::None
    }
}

fn cell_state(in pool: EscrowPool, cell: u64) -> CellState {
    match pool.cells.try_get(cell) {
        Option::Some(state) => state,
        Option::None => CellState { generation: 0, remaining: 0, step: 0 },
    }
}

fn set_cell_state(inout pool.{cells}: EscrowPool, cell: u64, state: CellState) {
    let _ = pool.cells.try_set(cell, state);
}

fn terminal_at(in pool: EscrowPool, cell: u64, index: u64) -> Terminal {
    match pool.terminal.try_get(cell *% pool.max_tickets +% index) {
        Option::Some(word) => word,
        Option::None => Terminal { set: false, value: 0 },
    }
}

pub fn escrow_complete_at(
    inout pool: EscrowPool,
    token: ReapToken,
    index: u64,
    result: u64,
) -> bool {
    if token.pool != pool.id || index >= pool.max_tickets {
        return false;
    }
    let state = cell_state(in pool, token.cell);
    let word = terminal_at(in pool, token.cell, index);
    match remaining_after(
        state.generation,
        token.generation,
        index,
        token.operations,
        word.set,
        state.remaining,
    ) {
        Option::Some(remaining) => {
            let _ = pool.terminal.try_set(
                token.cell *% pool.max_tickets +% index,
                Terminal { set: true, value: result },
            );
            set_cell_state(
                inout pool,
                token.cell,
                CellState { generation: state.generation, remaining, step: state.step },
            );
            true
        }
        Option::None => false,
    }
}

pub fn escrow_complete(inout pool: EscrowPool, token: ReapToken, result: u64) -> bool {
    token.operations == 1 && escrow_complete_at(inout pool, token, 0, result)
}

```

```sh
"$VESPER" check escrow_transition.ves
"$VESPER" emit escrow_transition.ves --emit lean -o EscrowTransitionExtract.lean
"$VESPER" emit escrow_transition.ves --emit lean --no-opt -o EscrowTransitionNoOpt.lean
cmp EscrowTransitionExtract.lean EscrowTransitionNoOpt.lean
"$LEAN" -o EscrowTransitionExtract.olean EscrowTransitionExtract.lean
LEAN_PATH=. "$LEAN" EscrowTransition.lean
```

Observed: source check passed, both generated inputs were
byte-identical, the generated unit compiled, and the combined
file kernel-checked all 17 source/model theorems and 12
concrete controls. Two read theorems use no axioms; the other
reports use only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`, or a subset thereof.
Projection SHA-256:
`0864ac0bdc3b12c8e855aadc50e776c6aa18edf7ab136235f0862d87f79c1855`.
Both emitted Lean inputs:
`0d6c7db299d3e14b59221acc62d573ed2438884ad6da0528fc32ebb7b5762d5a`.
Combined proof:
`de867ef18b819679ef7715ccc160a20f694c5a2aa695a1fd48e6a7e523080fa8`.

The concrete controls include acceptance, duplicate refusal,
stale generation, wrong pool, out-of-range index, unsupported
operation index, exhausted remaining count, untouched different
slot and cell, acceptance of the second ticket, one/multiple
operation wrapper behavior, and preservation of generation,
compensation step and ring length.

## Mutation sensitivity

Independently modify the Vesper source using the substitutions
below. Check, emit and compile each mutated generated Lean unit.
Retain the definitions in `EscrowTransitionControls` and only
the named original concrete theorem. Replaying that unchanged
theorem rejects it; replaying with the changed expected value
establishes the concrete counterexample. The observations are
`(accepted, remaining, terminal_set, terminal_value)` for
the selected cell/ticket.

| Single source change | Original concrete theorem disproved | Changed observation |
|---|---|---|
| `&& !occupied` → `&& true` | `repeated` | `(true,0,true,99)` |
| `current == issued` → `current != issued` | `stale_rejected` | `(true,1,true,42)` |
| `token.pool != pool.id` → `false` | `pool_rejected` | `(true,1,true,42)` |
| `remaining -% 1` → `remaining` | `accepted` | `(true,2,true,42)` |
| `Terminal { set: true, value: result }` → `Terminal { set: true, value: 0 }` | `accepted` | `(true,1,true,0)` |

Observed for all five independent modifications: source checking,
Lean emission and generated unit compilation passed, the original
concrete proposition was rejected as false by `decide`, and
the changed witness kernel-checked with the three standard axioms.
This is concrete mutation sensitivity, not full symbolic mutation
replay.
