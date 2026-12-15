# Nexus interpreter and component linker

`wasm_core` takes a binary module, an export name, arguments encoded as raw bits, caller-owned linear memory and a fuel budget. The binary reader bounds sections, UTF-8 names and LEB128 fields. The validator checks all defined functions before running the optional start function and selected export. The host can inspect the returned status, result bits and consumed fuel. Direct calls, recursion and branch tables use explicit guest frames with a limit of 1,024 saved callers. Ring memory is imported as `nexus.ring`. The SIMD subset covers v128 loads, stores and constants and i64x2 addition.

Functions and typed blocks accept i32, i64, f32, f64, funcref and externref arguments and result tuples. A branch to a loop carries its input tuple. Other branches carry the target's results. Use `wasm_core` for exports returning zero or one value. For multiple results, pass `wasm_values` a slice with exactly one word per result. A successful call fills the slice in declaration order and reports its length in `value`. A wrong length fails at link time. A trap leaves the result slice untouched.

Zero represents a null reference. A nonzero externref is an opaque identifier managed by the caller. A nonzero funcref result is the module's function index plus one. The host may only supply null funcref arguments.

`wasm_open_core` validates a reusable core module and applies its data segments and optional start function once. It accepts a separate fuel budget for startup. Pass the returned instance, the same memory image, an exact result slice and a fresh fuel budget to each `wasm_invoke` call. A trap preserves completed writes to memory and scalar globals. The instance remains callable.

The host owns the memory image. Supply at least the declared minimum number of 64 KiB pages for a defined memory on a reusable instance. Extra pages reserve growth capacity. A successful `memory.grow` zeroes the new pages and charges one additional fuel unit per page. Growth beyond the image or declared maximum returns the Wasm failure sentinel. Imported ring memory uses the full supplied size from the start. Scalar memory operations cover all Wasm32 widths, signed extensions and alignments. Each scalar store checks the entire destination before writing.

Bulk memory operations check both ranges before changing memory and charge one additional fuel unit per byte. `memory.copy` handles overlapping ranges in either direction. `memory.init` reads passive segments until `data.drop` marks the segment empty in that instance. Active segments become empty after initialization. Even zero-length operations check their offsets.

The core profile supports up to 4,096 scalar globals with constant initializers and 16 funcref or externref tables with 65,536 live entries in total. Each instance retains its own tables across calls and traps. Reads, writes, fills and copies check the complete range before accessing an entry. Copies support overlapping ranges and separate tables of the same kind. Growth preserves entries and returns the previous size, or the Wasm failure sentinel if it exceeds either limit.

Element segments accept function indices, `ref.func` and `ref.null` initializers. Active segments initialize tables once. Active and declarative segments have zero elements at runtime. Passive segments provide up to 65,536 additional entries for `table.init`. Calling `elem.drop` empties the segment for that instance and leaves earlier writes intact. Both the segment and destination offsets must remain in range even when copying zero elements.

Indirect calls compare structural signatures, including distinct declarations of the same type. A bad index, a null element and a type mismatch have separate trap statuses. Hosted blob plugins still require a module without memory, globals or instructions that modify tables.

Floating-point constants, loads, stores, reinterpretation and sign operations preserve the payload bits. The arithmetic instructions operate at the declared precision. Rounding and conversion handle subnormal inputs, signed zeros, infinities and NaNs. A trapping conversion reports `BAD_CONVERSION` for NaN and `OVERFLOW` for an out-of-range integer. The saturating opcodes return zero for NaN and clamp out-of-range values.

The WasmFX profile supports the Nexus Yield handler. A declared producer returning i32 can suspend through nested calls using an i32 tag. A resume has at most one label arm and dispatches to its immediate handler. The interpreter traps on a null or reused continuation. The 256-fiber arena collects unreachable stacks under pressure. It conservatively retains any reference whose token appears in an i64. There is no general WebAssembly GC object heap.

`wasm_plugin` links the resource operations of the blob plugin world. It checks the component's types, aliases, canonical lifts and lowers, core imports, instance and export. It needs two persistent, tenant-private arrays of vacant slots and tickets. The host discards an instance after a trap. See `tests/interpreter.rs` for the differential against the Wasmtime plugin fixture.

`wasm_host` links a memory-free blob plugin once and shares capacity across tenants. `wasm_instantiate` admits up to 256 live instances, one per tenant, with up to 4,096 resources and 4,096 tickets in the host. A core start function runs once and a failed start rolls back the tenant's slots. `wasm_call` accumulates fuel across invocations and a trap poisons only the failing instance. `wasm_state` reports fuel, poison status and live counts. `wasm_destroy` returns the same fields as a teardown report, reclaims lends and owned values, and invalidates the instance ID. Resource slots keep their generations and are reused in last-released order. See `tests/components.rs` for the cross-tenant differential and startup fixtures.

The caller holds host-local integer IDs and explicitly destroys instances. The Rust host retains automatic leak accounting for dropped owners, detailed rejection logs, and the API for holding different compiled components in one engine.

To drive a custom scheduler on the same host, submit one `PluginRequest` per instance to `wasm_admit`. The host checks the entire batch before issuing any calls. `wasm_dispatch` takes a zero-based request index and returns one event. With work remaining, an invalid choice or an idle scheduler advances a round-robin fallback and increments the violation count in `wasm_progress`. A deadline counts dispatches from the start of the batch. Drain the batch or call `wasm_cancel` before starting another batch, invoking guests directly, changing instance membership or dropping the host. Cancellation poisons only preempted guests.

`wasm_replay` executes a recorded sequence of decisions and checks the job, tenant, slice, status, result and cumulative fuel at every step. Start from a fresh host with the same guest and initial state. Replay executes guest operations, so discard the host if a mismatch occurs. The tests compare priority, round-robin and broken scheduler traces against Wasmtime. They also replay decisions from three serialized SimPulse journals.

`wasm_record_journal` and `wasm_play_journal` drive a newly admitted hosted batch through the SimPulse kernel. The version-one JSON profile covers the four scheduler transitions `Spawn`, `Dispatch`, `Yield` and `Finish`. It accepts up to 1 MiB. Invalid JSON or a version mismatch leaves the batch untouched. A replay that diverges while executing guests reports the number of rejected transitions and unconsumed events, then drains runnable guests using the fallback scheduler. Supply room for one `PluginEvent` per dispatch. An exhausted trace cancels the remaining work and reports `BOUNDS`.

The four-seed differential in `tests/pulse.rs` checks byte equality against the Rust SimPulse serializer and replays each side's JSON with the other implementation. It also compares fault counts, dispatch order, results and fuel after a workload change.

`wasm_job` prepares a resumable invocation of the same plugin. Pass the same slot and ticket arrays to each `wasm_poll`. A preemption preserves the program counter, operands, local variables and caller stack. Polling after completion returns `FINISHED`. The quantum is checked at guest loop headers and calls, so a straight-line block can cross the quantum.

`wasm_schedule` links the component once for all jobs and allocates private resource tables per tenant. Round robin and seeded `@vesper/simpulse` dispatch return a sequence of slice events. The virtual epoch increments with each dispatch. Set a job's deadline to the maximum u64 to disable epoch interruption. The batch limits are 256 guests, 4,096 slots per guest and 65,536 slots in total, with the same ticket capacity. A short trace buffer aborts with `BOUNDS`. See `tests/fuel.rs` and `tests/pulse.rs` for epoch, replay, stale poll and trace comparisons.

`wasm_kv` covers the `plugin-kv` guest in `tests/wit_gen.rs`. It links the memory provider, nested tuning interface, floor and log imports, active data segments and both guest entry points. Supply the results of the low and high floor lookups and a bounded buffer for concatenated UTF-8 logs. The result carries the number of log messages and bytes written. The differential checks the three fault variants, call fuel, UTF-8 and malformed component graphs. The budget covers guest instructions, including a start function when present. Wasmtime separately charges four fuel units during instantiation of this KV fixture. Each call here instantiates a fresh guest.

These are opt-in execution paths. The KV linker admits the fixture's interface subset, one-page memory provider and instance layout. The other store operations, general stack switching, the full SimPulse journal with timer and I/O events, and production scheduling still use the Rust host.

## WIT bindings

`wit_vesper` emits guest capability declarations and `wit_rust` emits Wasmtime host bindings. Both take UTF-8 bytes for one package and a short or qualified world name. An empty selector picks the only world. The shared reader resolves local interfaces, imported and renamed types, aliases, records, enums, variants and resource operations. It computes the ownership mode of each type and checks generated names before emitting either target.

The reader caps source size at 1 MiB, identifiers at 256 bytes, tokens at 131,072, scopes at 256, members at 4,096, type depth at 64 and output at 8 MiB. It reports distinct statuses for limits, parse errors, world selection, unsupported constructs and name collisions. The Rust generator remains the default. It has richer diagnostics and resolves a wider range of packages, including world includes, version annotations and declarations that depend on later definitions.

`tests/wit_gen.rs` compares both outputs to the Rust generator and six checked-in golden files. It exercises the generated host code with Wasmtime, compares acceptance and successful outputs for 600 deterministic mutations, and covers shared record chains, selected worlds, nested signatures, keywords and typed rejections. Run the ignored `abba_wit_bindings` test to time both targets over the plugin, KV and handles fixtures. The native test calls each generator entry point separately, so Vesper parses the input twice.

On this machine the optimized standalone Stage 2 object took a median 0.132× the time of the Cargo test-profile Rust generator. The seven ABBA rounds ranged from 0.132× to 0.135×, with 16 repetitions of all three fixtures per arm. The build profiles differ, so this comparison only characterizes the local test setup.

## Reproduce the scalar differential

Set `VESPER_WASM_SPEC_CORE` to the absolute path of the [pinned WebAssembly spec test directory](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca/test/core), including its `bulk-memory` subdirectory. The pinned scripts cover scalar constants, arithmetic, comparisons, bit operations, conversions, control flow, addressing, alignment, byte order, floating-point memory, stores, bulk memory and malformed UTF-8 names. See the file list in `upstream_scalar_actions` in `tests/interpreter.rs`.

```
bazel test --config=stage2-ports //crates/vesper-nexus:test/interpreter --test_env=VESPER_WASM_SPEC_CORE --test_arg=--include-ignored --test_output=all
```

The test instantiates 700 modules from 58 scripts. It checks 19,901 returns, 105 additional calls and 518 traps with exact Wasmtime fuel. It compares scalar result bits exactly, except where the script specifies a NaN class. There it checks both engines against that class. Table and typed select scripts also check reference nullability and externref identity. Five more recursive calls exhaust both stacks. Their depth limits differ, so those calls check the trap and the fuel budget. The `i32` and `i64` invocations also run with each exported function in isolation and through the one-shot module path.

The test checks 1,234 invalid modules and 885 malformed inputs. Both validators see every binary module. A module outside the supported profile can fail at decode time. Malformed text that cannot be encoded exercises the WAT parser only. The pinned counts prevent partial input from silently passing.

The regular suite also compares both ring filters and three tenant filters across complete 64 KiB images, the SIMD increment filter, invalid access, fuel exhaustion, the typed plugin resource boundary and WasmFX continuations. Keep both Wasmi and Wasmtime while other programs depend on their broader language support.

The explicit `abba_plugin_execution` benchmark in `tests/fuel.rs` times execution after linking and instantiation. It compares 4,096 guest loop iterations per call against the Wasmtime host. The standalone Stage 2 native object and Cargo test-profile host measured a median 32.999× over seven ABBA rounds of 16 calls per arm, with a range of 27.459–36.499×. This is a local diagnostic for one workload.
