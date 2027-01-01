# Terminal queue correspondence

This proof covers the completion and failure channels of the one-shot Pulse
scheduler, complementing the ready-entry proofs in
[QueueCorrespondence](QueueCorrespondence.lean). The executable source is
`src/scheduler.ves` and the platform-specific copies in `src-linux/lib.ves`,
`src-macos/lib.ves` and `src-windows/lib.ves`.

## Scope and premises

Each channel has a backing array and a word-sized consumed-prefix cursor.
`Live` relates its unconsumed suffix to an abstract FIFO list. The cursor
is at the prefix length, and array length fits in a 64-bit word. Each
terminal append must leave room in that word; `FitsHistory` states this
at the actual source states in the history. The Lean extraction represents
the sequence contents as arrays; allocator success and the association of
a terminal slot with its actual host payload/continuation are not proved.
The ready queue's own invariant is separately assumed in `idle`; the
word increment for issuing I/O is modulo 2^64 and a nonwrapping physical
number of pending requests requires an external bound and event association.

`completed_next` and `failure_next` characterize the actual return and
entire updated state for a nonempty channel. Taking the final element
clears the backing array and resets its cursor. Taking from an empty
channel leaves the entire state unchanged. The other channel, ready
entries and in-flight word are preserved by terminal takes and appends.
The counts are the logical suffix lengths. Zero is an ordinary payload,
not an empty result. Idle requires no ready entry and zero in-flight
requests but does not require that terminal results have been collected.

`step_refines` relates actual emitted append, take, yield, issue and
arrival steps to the two FIFO lists. `source_history` extends this to every
finite admitted interleaving from an empty scheduler, with exact answer
sequence and final suffix invariants. `enqueue` states the guarded
in-flight decrement and event tag and payload, not the correctness of
the OS request that supplies them. Duplicate or unmatched arrivals are
not refused by this queue layer. Host routing, ready queue compaction,
scheduler fairness, actual task custody and cross-target machine
correspondence remain outside the proof.

## Replay

Run the native Aspect task `aspect manuscript terminal-queue-replay` with
the pinned Lean and Vesper executables as its two trailing arguments. The
task extracts the actual terminal functions from all four source forms,
omitting only unrelated ready traversal and Windows dispatcher wrappers.
It checks the emitted Lean module and the same theorem file on each form,
requiring only the standard kernel axioms. The Linux x86-64 executable
fixture covers the complete common source and the platform projections
with evaluator, JIT and native execution; expected return is 42. It does
not execute the platform FFI or Windows/macOS binaries.

The fixture observes interleaved terminal appends and takes (including
zero, empty and after reset), both I/O status tags, issue and guarded
arrival count, idle and preserved independent queues. The six exact source
substitutions must change the kernel observation, reject its baseline
value and give the named native case's non-42 exit:

| Substitution | Affected observation | Native exit |
|---|---|---:|
| Complete payload incremented | returned zero becomes one | 4 |
| Failure code incremented | returned zero becomes one | 5 |
| Completion cursor not advanced | cursor stays zero | 4 |
| Failure backing array retained | drained array retains two rows | 8 |
| Idle requires completed queue empty | terminal-only state no longer idle | 3 |
| Unguarded arrival decrement | in-flight wraps from zero to maximum | 12 |
