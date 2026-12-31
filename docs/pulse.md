# Run, simulate and inspect Pulse fibers

[Chapter 15](manuscript/README.md) specifies the concurrency model.
The [structured concurrency program](../tests/executable/pulse-structured/src/main.ves)
shows the public API. The [broker](../tests/executable/pulse-reactor/client/src/lib.ves)
runs the same commit and replication functions with host and simulated I/O.

## Choose a handler

| Package | What the application uses |
| --- | --- |
| [`@vesper-std/pulse`](../packages/vesper-std/pulse) | `Async`, `Cancel`, `Clock`, `Net`, `Storage`, `Scope[T]`, nurseries, channels and protocol values |
| [`@vesper/pulse-reactor`](../packages/vesper-pulse/reactor) | `Reactor::open`, `with_storage`, `with_net` and `with_clock` over host I/O |
| [`@vesper/simpulse-reactor`](../packages/vesper-simpulse/reactor) | The same handler names over a `Disk`, `Network` and `Timeline` |
| [`@vesper/pulse-pool`](../packages/vesper-pulse/pool) | Worker queues, portable work stealing, local tasks, reactor wakeups and timers |
| [`@vesper/pulse-scope`](../packages/vesper-pulse/scope) | Native nursery workers, guarded stacks and joins |
| [`@vesper/pulse-native`](../packages/vesper-pulse-native) | A worker that owns guarded stacks, completion generations and cancellation cleanup |

From the repository root, build the [host](../tests/executable/pulse-reactor/src-linux/main.ves)
and [simulation](../tests/executable/simpulse-reactor/src/main.ves) examples on Linux.

```text
vesper build tests/executable/pulse-reactor -o target/host-broker
target/host-broker
vesper build tests/executable/simpulse-reactor -o target/sim-broker
target/sim-broker
```

The handler owns the reactor state. Keep the returned reactor for the
next operation and close it after all requests finish. Linux selects
`io_uring` or `epoll`, macOS uses `kqueue` and Windows uses IOCP.
The host example uses a local socket pair and a kernel-assigned Linux
abstract listener. It needs permission to bind and connect local sockets.
A peer close during a frame write returns an I/O error. The Unix drivers
suppress `SIGPIPE` for the send without changing process signal handlers.
A session executable accepts `VESPER_PULSE_DRIVER` to select a driver.
A forced driver reports its startup error when the OS blocks it.

## Run a native nursery

The native compiler looks for `libvesper_pulse_rt.a` beside the compiler
on Unix and `vesper_pulse_rt.lib` on Windows. `VESPER_PULSE_RT` selects an
object or archive explicitly. To build the Vesper runtime and capture a
Linux run from the repository root, use these commands.

```text
vesper build --lib --lib-name pulse packages/vesper-pulse-rt -o target/pulse.o
VESPER_PULSE_RT=target/pulse.o vesper build tests/executable/pulse-structured -o target/structured
VESPER_PULSE_TRACE=1 VESPER_PULSE_TRACE_PATH=target/scopes.ring target/structured
vesper top --trace target/scopes.ring --json --fail-on-cycle
```

The first eligible fork starts four workers. An idle group sends its
first child to the home worker's LIFO slot. Further children go into
the stealable queue, so a sibling can run them while the parent waits.
Each worker runs its child on a guarded stack and keeps up to
four idle stacks for reuse. Leaf arms use 64 KiB. Arms that call other
functions reserve 8 MiB for their callees. The parent retains the capture
record through the join. Workers serve subsequent nurseries until the
process exits.

When all four workers have outstanding children, a nested fork can use a
separate thread. This lets a child start even when its parent blocks.
Native nurseries also use threads when the runtime is absent or lacks the
worker entry points. A session executable requires the runtime.

For a staged native build, set `VESPER_PULSE_RT` on the host running
`vesper-stage2-driver --stage2-exe` to the path of a worker runtime
object or archive. The driver requests a worker hint in the program's
link plan. It enables worker calls during code generation if the plan
contains the hint and the runtime file exists. The runtime path stays
on the host. Without the setting, the staged build uses the platform
thread library. Standalone cross-builds omit the optional hint so their
linkers can read the usual library and object lines.

## Run a scoped loop

`parallel_for(in data, count, body)` joins every iteration before the
borrow ends. Pass a named function that takes `in data` and the index.
Its effects must run without a caller's handler (E0823). It can share
integer and Boolean `Atomic` cells in the input. For example,
the [sum of squares](../tests/vesper/scoped_workers/scalar_data.ves)
updates a sum and a call count.

```text
vesper jit tests/vesper/scoped_workers/scalar_data.ves
vesper run tests/vesper/scoped_workers/scalar_data.ves
```

Both print `101328350`. On a native compiler the JIT splits eligible loops
into at most four chunks per participant. Up to four participants share
the work, including the caller, which runs the last chunk. The JIT uses
the compiler's scoped workers. The Bazel target `//:vesper_shipped_stage2`
links the Vesper Pulse runtime to reuse the process pool. Each participant
runs the checked body with private stacks. Operations on a shared atomic
cell take effect across all participants before the loop returns.

Nested loops run on their current worker. Boxes, regions and tiled
sequences require the calling thread. The JIT also keeps a loop on that
thread if its checked callback needs a live lexical handler.

The Unix JIT binds direct library imports before starting workers.
Each participant owns its argument
buffers and resumes on the thread that made the call. A failed worker
reports the error after the join. Its calls are never replayed.

The evaluator, WebAssembly compiler and ordinary executables use a
sequential schedule. A module can define its own `parallel_for` without
opting in to the worker prelude.

## Ownership at a suspension

A nursery borrows its captures until the children finish. Each handle
must be joined once. Portable sibling closures can write separate fields
of a record and read a common configuration. An overlapping write is an
error even on a serial schedule. `spawn_local` accepts pinned captures.
The native compiler can run portable children alongside independent
parent work before the first handle use. Pinned children stay on the
calling worker. A handler with external mutable state can require a
serial schedule.

Moving a handle into a record or a queue keeps its loans live. In
the [nested queue example](../tests/executable/pulse-structured/src/children.ves),
`outer.spawn` puts a child in the outer nursery even when the call
appears inside the inner scope. The inner child joins before that scope
ends. The outer child can stay in the queue until the parent drains it.
Moving the inner child's handle into that queue and leaving it there
would let it outlive its nursery (`E0205`).

You can [reuse a mutable variable](../tests/cli/sim-fibers-live/data/reuse_join.ves.in)
after joining its child. Overwriting a live handle leaves the first
child unjoined (`E0302`). The replacement keeps its own nursery and
borrows, even when both handles have the same type.

```vesper
use @vesper-std/pulse::Pulse;

fn main() -> u64 {
    Pulse::scope(|inout s| {
        let a = s.spawn(|| 20u64);
        let b = s.spawn_local(|| 22u64);
        a.join() +% b.join()
    })
}
```

For an effectful function, `Scope::spawn_scoped[T]` returns a linear
`JoinHandle[T]`. The short row `eff [Scope]` collects the result types
of explicit requests and follows calls between non-generic functions,
including calls across modules. The [mixed children](../tests/executable/pulse-structured/src/main.ves)
return a count and a flag. The caller spawns the count directly and
gets the flag through [a helper](../tests/executable/pulse-structured/src/children.ves).
For a generic result or a callback whose body is unknown, write the
instances explicitly, such as `eff [Scope[T]]` or
`eff [Scope[u64], Scope[bool]]`. Install both concrete instances under
an `Async` handler with
`Pulse::with_scope[u64](|| Pulse::with_scope[bool](|| test_mixed()))`.
Installing just one leaves an unhandled effect (`E0401`). A helper can install
one instance and forward the other in its row. When the function's row
specifies `Scope[u64]`, `Scope::spawn_scoped(|| 42u64)` can use that
instance inside `Pulse::with_scope[bool]`. Write `Scope::spawn_scoped[bool]`
to select the local handler. The [scope tests](../tests/cli/sim-fibers-live/data/scope_lint.ves.in)
exercise both calls in the same callback.

A bare `Scope` with no typed child request can use any enclosing nursery.
A child that yields or checks cancellation uses the handlers at its
invocation. The compiler rejects a callback that would erase a captured
capability from its creator (`E0403`).

The lower-level [worker pool](../packages/vesper-pulse/pool) accepts
portable and pinned continuations. `PoolStep::PoolJoin` parks the caller
until the target terminates. Several workers can wait on one target.
The wait graph records the target even when results are discarded. A
closed pool in which every remaining task waits on a join reports
`PoolDeadlocked` and returns the stranded continuations. Cancellation
wakes waiters even while the pool is open.

Join all worker threads before collecting the report. `pool_destroy`
closes the pool and keeps its handle valid so a late spawn reports a
closed pool. Once every spawner and other copy of the handle is retired,
the owner calls `pool_dispose` once to free the backing storage.

`Pulse::linear_oneshot[T]()` returns a linear producer and an affine
consumer. The producer calls `send` or `abort_with`. For a fallible
protocol, use `Result[Value, Error]` as the message type and send the
error variant on abort. The consumer receives the message directly.

`Cancel::check`, `Pulse::timeout`, `Pulse::race` and `recv_cancel`
are cancellation boundaries. A live linear owner across one of them is
`E0402`. Check for cancellation before opening a transaction. Commit or
abort the transaction, finish or abort a frame, join children and finish
all outstanding reads before the next checkpoint. Ordinary linear
`Async`, `Clock`, `Net` and `Storage` operations can suspend with these
values live.

In a block passed directly to `Pulse::timeout` or `Pulse::race`, an
unlabelled `Cancel::check()` uses the handler that the operation installs.
An explicit label keeps its handler. A task bound to a local before the
call also keeps the handlers it captured.

While a race has no winner, each candidate forwards its checkpoints to
the enclosing cancellation handler. A deadline inside `Pulse::timeout`
can therefore stop a candidate at its next check. Once a candidate
publishes a result, its sibling stops at its next check. The race keeps
both candidates' captures borrowed until the scope ends.
The race uses the effects of both candidates. For example, a clock
handler is required even when only the second candidate sleeps.

A read through `Net::read_some` borrows a pinned destination for one
operation. On a Linux socket the `io_uring` driver lends the allocation
directly to the kernel. If a file read completes during a socket operation,
the driver saves its completion for the original ticket. The next poll
delivers saved completions before newer ones. An attached event loop
receives a wake even if the socket operation drained the event counter.

`submit_read` takes ownership of a buffer for pipelining.
A refused submission returns it immediately. A successful submission
returns an `InFlightRead` with the ring and request identities.
`await_cqe` returns the result and buffer. `cancel_and_reap` returns the
original buffer only after the terminal completion. A cancellation
acknowledgement alone cannot release a stack or buffer.

## Reproduce a schedule

```text
vesper test --sim tests/executable/pulse-structured --seed 42 --workers 4 --compare
vesper test --sim tests/executable/simpulse-reactor --entry test_replication --seed 42
vesper test --sim tests/fixtures/sim_fibers/scoped.ves --entry test_siblings --seed 42 --workers 4 --compare
vesper test --sim tests/fixtures/sim_fibers/pulse.ves --entry test_cancel --seed 42 --workers 4 --compare
```

Give the runner a source file or a Loom package directory. A package
uses the checked definitions from its imports. Each selected entry
takes no arguments and returns `bool` or `Unit`. A false result fails
the run. Without `--entry`, the runner selects `test_` functions or
falls back to `main`.

The scheduler supplies `Async`, `Clock`, `Cancel` and `Scope[T]`.
The [same functions](../tests/executable/pulse-structured/src/main.ves)
run under explicit handlers in the executable. Each `Scope[T]` installation
specifies the copyable result type of its children. For example, a function
with `eff [Scope[u64]]` can call `Scope::spawn_scoped[u64](|| 42u64)`
and join the resulting `JoinHandle[u64]`. In an executable,
`Pulse::with_scope` installs the handler around that function.

SimPulse gives each `Scope::spawn_scoped` child its own activation and
copies eligible captures into it. A child can yield and check cancellation.
Its parent can join in any order. The simulator rejects captures that
would share mutable storage or transfer a live handler across activations.

In a `Pulse::scope` nursery, SimPulse explores interleavings of
`spawn` and `spawn_local` callbacks. Children can write disjoint fields
and elements of a sequence or slice. A borrowed root occupies one slot
in the family's shared storage, so a write through a projection preserves
changes to other fields by the parent and its siblings. Joining a child
releases its loans.

Children can also borrow an `Atomic` or `AtomicBox` and take ownership
of a one-shot endpoint. The children and parent see the same cell. An
empty receive parks until publication, so a producer can sleep on the
virtual clock even if the reader starts first. The explorer treats access
to shared cells as dependent. A callback that needs a local handler or an
array view with a stack write-back runs in source order on the parent's stack.

The `lost_update` entry deliberately splits an increment into a load,
a yield and a store. The two children can read the same value, leaving
the counter at one. Both commands below report that the test returned false.
The second reproduces the failure without exploring other schedules.

```text
vesper test --sim tests/executable/pulse-structured --entry lost_update --seed 42 --max-depth 32 --workers 4 --compare
vesper test --sim tests/executable/pulse-structured --entry lost_update --seed 42 --max-depth 32 --replay 0,0,0,0,1,2,1,0,0,2,0
```

The explorer uses dynamic partial order reduction to avoid redundant
interleavings. `--compare` checks its outcomes against exhaustive
enumeration. A replay takes the exact comma-separated choices after
`--replay` and the same seed. Omit `--compare` and `--workers` for a replay.
`Clock::sleep_ns` advances virtual time when no fiber can run.

Install the pure `Net` and `Storage` handlers around package clients.
`Scenario::seed()` in `@vesper/simpulse-reactor` returns the command's
seed without advancing the scheduler's random stream. Set a
one-way partition with `Network::partition`. Changing a direction's delay
affects later sends and can reverse arrival order. `Disk::cut_during_flush`
controls how many whole records and how many bytes of the next record
survive a power loss. Recovery accepts the complete, checksum-valid
prefix. A host log uses an exclusively owned file and the same framing.
Call `Reactor::recover_wal` to truncate a torn suffix and flush the repair.
The [asymmetric session](../tests/fixtures/sim/asymmetric.json) exercises
directed links in the record and replay protocol.

## Inspect a live worker

Run `vesper top --attach PID` in the worker's current directory. The
worker checks for the request even during a blocking reactor wait. To
capture initial transitions, set `VESPER_PULSE_TRACE=1` before startup.
`VESPER_PULSE_TRACE_PATH` selects the ring file. Use a different path for
each process. The reader accepts a live ring or a saved JSON snapshot.

```text
vesper top --trace target/worker.ring --write-trace target/worker.json --json
vesper top --trace target/worker.json --fail-on-cycle
```

The recorder publishes per-worker sequences. The reader checks both ends
of each record and follows the fiber's revision across migrations. Elapsed
run and idle times are cumulative. The active percentage is the share of
that time spent running, rounded down to one decimal place. Each retained
transition records the duration of the state it leaves. A dispatch from
the runnable queue contributes both an idle interval and a wake-to-poll
latency. Attaching to an already parked worker starts timing at the first
observation.

In the human report, each duration bucket shows the number of running
intervals followed by the number of idle intervals. For example, `1-10us 3/2`
means three running intervals and two idle intervals in that range.
The JSON fields `run_intervals` and `idle_intervals` give the bucket counts
and percentiles for each fiber. A saved snapshot keeps the measured
durations. If a source supplies only totals, the report omits interval
statistics. An incomplete observation is marked as truncated. A cycle in
the reported wait edges makes `--fail-on-cycle` exit unsuccessfully.

`vesper top SOURCE.ves` uses the evaluator to inspect source obligations.
Compiled sessions record the linear owners at a park, including their
slot IDs and short type names. The ring holds up to 16 effects and 16
obligations per sample. A stack label holds 16 bytes. The ring excludes
the contents of owned values and the worker's stack addresses.

The [two-read session](../tests/fixtures/session_exe/owners/src/main.ves) makes
this visible in two terminals. Build it with the Pulse runtime linked.

```text
VESPER_PULSE_RT=target/pulse.o vesper build tests/fixtures/session_exe/owners -o target/owners
target/owners
```

While it waits for the first line, attach from the same directory.
The first read shows a transaction, a join handle, a sender and the
outstanding read. Enter one line and attach again. Only the sender in
the caller, a permit in `next` and the second read remain. A second
line finishes the session.

## Package and interface checks

An empty `capability_ceiling = []` or `effects = []` in the package
manifest excludes unhandled Pulse effects, including in private helpers.
Renaming an imported effect keeps this restriction. A function can
install a local handler and expose a pure row.

Adding `Cancel` or `Net` to a public function's row is a major
`SV-EffRow` change. Changing a portable callback or generic bound to
pinned changes the interface under `SV-Signature`. Reordering the
same mode axes leaves the signature unchanged.

To compare a package with an earlier release, save its interface before
changing the source and emit the candidate under the same package name.

```text
vesper emit packages/vesper-std/pulse --emit interface --package @vesper-std/pulse -o target/before.vhir
vesper emit packages/vesper-std/pulse --emit interface --package @vesper-std/pulse -o target/after.vhir
vesper semver target/before.vhir target/after.vhir --json
```

Lean extraction represents callback effects with explicit handler
evidence, so a child can yield and check cancellation without adding
those operations to its caller's row. The [client fixture](../tests/cli/sim-fibers-live/data/pulse_client.ves.in)
imports the six Pulse effects, submits a child, flushes the WAL, writes
to a stream and joins the child. For a package with these imports, run
`vesper emit path/to/package --emit lean -o Client.lean` and check the
result with `lean Client.lean`. Vesper checks the package graph before
extraction. The Lean module includes private client functions and the
imported definitions they use, including `JoinHandle::join`.

The [handler fixture](../tests/cli/sim-fibers-live/data/pulse_handler.ves.in)
installs a Boolean nursery inside an integer nursery. It joins a child
from each, then adds the result of a local child. To check the result in
the Lean kernel, append this line to the extracted module
and run Lean again.

```lean
example : Vesper.installed = 42 := by decide +kernel
```
