# IOCP route and scheduler correspondence

The proof covers one-shot completion routes in
`src-windows/lib.ves`: registration, lookup, swap removal, cancellation
forget, targeted poll, next-ready poll, and transfer of a completed
packet into the scheduler's ready queue.

## Scope and premises

The extraction uses the actual source bodies and types. The only host
projection adds a supplied `IocpPollResult` observation to the port and
replaces the external poll with a read of that value; the affected
effect rows are removed. This is a statement about the deterministic
source transfer for a supplied observation, not actual IOCP, timing,
event watches, cancellation races, error propagation from Windows,
or kernel delivery. The caller supplies the mapping of a registered
key/token pair to the fiber to resume, the number of live operations,
and the validity and uniqueness of live route registrations.
The proof assumes array lengths and relevant indices fit in a word.
Coherent buffered packets carry their route's key and token. No token
nonreuse policy after removal, OS-handle lifetime, memory allocation
success or whole scheduler fairness is proved.

`lookup_first` and `lookup_missing` relate the actual emitted linear
scan to a supplied first exact key/token match or the absence of any
such row, for arbitrary finite route tables. Duplicate registration
takes precedence over capacity refusal; an accepted registration appends
one empty packet slot. `remove_exact`, `removed_size`,
`removed_other` and `removed_replaced` describe actual swap-removal
of a valid route: decrement length, preserve every other remaining
position except the replacement position, and move the last row there.
`forget_exact` reports whether the removed route already held a
buffered packet, returning false without a change for an absent route.

`poll_exact` characterizes the actual targeted poll's complete result
and route-table change: unknown route refuses; an already buffered
wanted packet is returned without using the supplied host packet;
timeout and port failure are distinct; a fired wanted packet consumes
the route; a fired foreign packet fills its registered empty slot
without waking the caller; a missing or already filled foreign slot
is rejected. `emitted_return_matches` derives that any returned packet
carries the requested key and token under the resolved lookup and
coherent-buffer premises.

`next_buffered` verifies the actual finite scan's first-buffered
priority, and `next_unbuffered` covers the host observation when every
route is unbuffered. The proofs use the emitter's Option fuel semantics
with named block costs, not execution-time estimates.

`scheduler_poll_exact` connects the actual targeted dispatch result
to the scheduler's returned Boolean and entire updated state. A delivered
packet appends exactly its I/O success or error to the supplied fiber,
decrementing the in-flight word only when positive. Pending/error results
do not wake a fiber. `cancel_exact` describes the guarded decrement
and Cancelled event. These observations do not establish that the host
really issued, cancelled or completed the request.

## Replay

Use native Aspect's `manuscript iocp-route-replay` task with pinned
Lean and Vesper executables as trailing arguments. It extracts the
source projection, checks and emits Lean, audits the kernel proofs,
and exercises the unchanged route and scheduler bodies on the evaluator,
JIT and Linux x86-64 native executable. The fixture returns 42.
It covers same-key different-token and different-key same-token routes,
duplicate and full registration, unknown/stale completion, timeout,
port failure, buffered foreign/duplicate packet, actual swap removal,
success and error wake, buffered-zero precedence, and cancellation.
It does not run a Windows host or IOCP FFI.

Each exact source substitution must change the kernel observation,
reject its baseline value and fail the first affected native case:

| Substitution | Native exit |
|---|---:|
| Route lookup ignores token | 2 |
| Capacity allows an extra route | 4 |
| Foreign packet treated as wanted | 10 |
| Duplicate foreign buffer allowed | 11 |
| Swap replacement omitted | 17 |
| Wake increments instead of decrements in-flight | 13 |
| Wake uses packet key as fiber | 14 |
| Forget loses buffered status | 30 |
| Buffered next packet alters byte count | 25 |
