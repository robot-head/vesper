# Known gaps

The manuscript mixes proposed designs, implemented components and Lean 4
models. This file lists the gaps that remain between what the manuscript
describes and what the implementation and proofs establish. Each Lean model
proves properties of its stated fragment only; the warnings in the manuscript
mark these limits but do not close them.

[Appendix A](content.typ) and the Chapter 1 evidence table (Appendix A.1) name
the theorems that are checked and the assumptions they rely on. `aspect
manuscript verify` checks that cited declarations exist and pass the axiom
audit. It does not check that the prose claims match the proofs; reviewers
still compare stated claims and assumptions with the proofs by hand.

## Whole-language soundness

- The separate calculi (`MetatheoryAppendix`, `MetatheoryFull`,
  `Metatheory/Closures`, `Metatheory/Polymorphism`, `MetatheoryPlaces`) each
  prove progress, preservation and resource properties for their own model.
  They are not one proof of all features together, and none covers the native
  runtime.
- The `MetatheoryAppendix` fragment covers variables, literals, mint, consume,
  fail and let only: no higher-order functions, ADTs, heap, borrowing,
  handlers, recursion or ghost erasure.
- The heap-field lens, capsule admission, ghost, handler and place results
  are not integrated into a single calculus with dependent heap updates,
  graded effects, guarded proof recursion, quotients, ordered contexts,
  solver limits and SemVer, ABI and model-brand rules.
- `PlacePolymorphismBridge` does not merge heap-stored closures, captured
  borrows, allocation or source elaboration into either calculus.
- Correspondence between source programs and the Lean models is open
  wherever a proof scope names a gap.

## Part I: core language (Chapters 1–7)

**Modes and crossings.** The modal restriction and crossing proofs cover
decoded declarations, masks and signatures through the extracted transfer
functions. `ModalCorrespondence.Access.registered_block` connects successful
name registration to local lookup, alias selection and the generated read
for supplied rows. `Access.nested_names` restores enclosing name tables
at saved lengths. Derive these rows, registrations and scope operations
throughout traversal. General method resolution and the remaining crossings
are open.
`ModalCoverage` models restriction propagation and crossing containment over a
declaration graph apart from the checker. `DecisionCorrespondence` proves that
the checker's extracted join keeps the facts of both inputs. The walk that
chooses the inputs lies outside this result.

**Projections, modal closures, and destinations.** Separation is proved for
registered arguments through the emitted conflict scan. Still open: aligning
the scan's order pairs and conflict flags with checker state; registration and
release of loans from typed scrutinees; source elaboration and mechanized
correspondence for mutating (`inout`) and consuming (`sink`) lent closure
capture sets (`[T-LentAbs]`), boxed generic adapter captures (`E0324`), sparse
0-CFA caller-provided closure environments, and defunctionalized `lazy` enum
forcing with Schorr-Waite pointer reversal; proof that every receiver and
operand form enters the scan and deriving expression rows from the parser
with stable slot resolution, layout and access coverage. One explicit
mutable view can still update two sibling fields.

`LoanCoverage` models element-range loans, subranges and a two-way join.
`ModalCorrespondence` connects the extracted prefix and branch tests to
byte accesses for recorded origins with a common backing path. Under those
checks, `reschedule_origins` preserves the final memory and private worker
states when a finite trace is reordered. `WorkerScheduleCorrespondence`
covers threaded Wasm pool slab sizing, control and lane separation, atomic
index claiming, self-hosted native SSA record emission, byte and word view
guards, sequence-loan separation, worker storage reservation, Cranelift
scope-fork context offsets and touch-record conflict scans, composing each
backend with `ScopedMemory.Workers`. Deriving origin tables from arbitrary
source expressions, verifying host thread and futex primitives, and
proving machine-code simulation for arbitrary lowered worker bodies remain
open.

`FunctionalBehavior`
proves facts about small models of capture scaling and destination holes,
written apart from the checker. Functions in
`@vesper/check-diagnostics` (lent capture sets, `E0324`, skew usage grades),
`@vesper/check-dyn` (type substitution for function objects) and
`@vesper/check-fip` (hole ages) state these rules with their own tests, and the
compiler calls none of them. The checker applies the usage rules to closures
that move a capture (`E0303`, `E0305`, `E0309`, `E0312`), refuses a generic
adapter that would let a lent callback leave its call (`E0324`), and refuses a
capability that leaves its handler (`E0403`). It declines some closures that
carry a capability out of a handler whose clause resumes; a package `check`
passes such a program and `run` and `build` refuse it
([#9108](https://github.com/robot-head/vesper/issues/9108)).
`vesper check` types `open_hole`, `try_open_hole`, `fill_ctor`, `fill_leaf` and
the `abandon` operations in a single-file module and in a package, with no hole
ages: a block's value and error hold no `linear` value, an `open_hole` or
`try_open_hole` body performs no effect but `Alloc`, and a `try_open_hole` body
captures no `linear` value. `vesper run` and `vesper build`, native and
`wasm32-wasip2`, execute the holes. In a package, `fill_ctor` of a constructor
another module declares needs the types of its fields imported and a type name
that only one module declares, and a module that declares or imports one of the
hole names uses no holes. A Wasm module that uses holes is unoptimized, and in
it a function resets the heap only when no argument can hold a hole or a
callback and it performs no effect but `Fail` and host effects. A `reuse_hole`
or `open_hole` body may capture a `Box` or a value that holds one; a native
build refuses one that captures any other value that owns memory (#9486).

**Closures in native builds.** A native build expands a closure in the function
that receives it, or, where it cannot, compiles a copy of that function with
the closure built in. It copies only a function without type parameters that
calls its function parameter or passes it on to such a function, and that holds
no closure or handler of its own. It does this for a closure literal written at
the call, or bound by a `let` that the call alone reads, where no `handle` or
closure separates the two and nothing writes a `copy` variable the closure
captures. A call through a local that a `let` binds to a function, and that
nothing else reads, counts as a call of that function. It refuses any other
call with a closure it cannot expand, such as a call through a function value,
or a generic function given a closure that captures a struct, and it refuses a
value that is a named function on one path and a closure on another. A function
that can call itself and takes a second function is not copied: it takes only a
lent closure that captures scalars it reads, with scalar arguments and result
and no effect (#9681).

`@vesper-std/core::fip` is a library arena of lazy catenable lists, separate
from `lazy` constructors.

For destination holes (`[T-HoleOpen]`, `[T-HoleFill]`, `[T-HoleLeaf]`,
`[T-Abandon]`), `LinearCorrespondence` proves that a walk which asks Stage 2's
extracted whole-use and debt checks about each hole operation accepts exactly
the traces that the hole model accepts, where no leaf value carries a hole.
Stage 2's native ownership walk calls those checks. Unproved: that the hole
operations consume and introduce the bindings that walk states by hand,
including one token collecting several holes through `abandon_more`; that the
ownership walk reaches every operation, in execution order; that the separate
walk of `vesper check` makes the same decisions; that no `linear` value leaves
a hole block and no leaf value carries a hole, which other type rules refuse;
the sorts and field types the operations are
checked against; and the release of what a failed block wrote.

**Lazy variants (Chapter 13).** The compiler lowers a `lazy` variant to a
strict one with a function for its body, and a `match` whose first arm names a
variant of the enum forces its scrutinee first, as do `if let`, `while let` and
`let else` with such a pattern. When a match on the `!` child is the first
observable operation in the body, the driver reverses the links in the
existing `Box` cells and restores them on the way back. It follows local
moves and `Box` unpacking. A helper in the same module can take the
child by `sink` and decide whether to force it. The driver evaluates
the helper's scalar arguments in order, with their declared types.
It can follow `if`, early returns, literal and wildcard match arms,
and the right side of `&&` or `||`.

The driver can evaluate a prefix of scalar computations, assignments
to local variables and direct calls to functions on integers or
Booleans. It does so before descending, so a trap in the prefix takes
precedence over a divergent child. The pure body repeats the computation
on the way back. A leading `if` can instead test a predicate stored in
the constructor. When this is the predicate's only use and the arguments
are scalar expressions available at entry, the driver calls it once and
saves the Boolean result in a private variant. This works even when
calling the predicate consumes it.

These matches take constant stack, as does following a body that returns
another lazy variant. The compiler bounds the amount of code it inspects
and duplicates. A force beyond that limit, after other indirect calls
or after a write through a borrow can still recurse.

An owned scrutinee is consumed. For a place lent `inout` or the operand of
`match inout`, the driver replaces the value with a private marker and writes
the result back. Forcing a marked cell traps. A forcing match through a
shared borrow and a nested pattern of such an enum are refused.
The exclusive loan keeps other code out of the cell. An enum with lazy
variants cannot be `pub` or derive traits. A body may diverge. The checker
rejects heap growth in the body and its callees, with one exception. A
`Box::new` of the same enum can form a field of the returned constructor.
When a body matches its marked child directly, an arm can reuse the
child's cell for one field of the same type. The manuscript's `Append`
uses this form and can be forced in `eff []`. For this form of concatenation
the driver rotates nested left links to the right in the same cells. Reading
the whole chain takes linear time. Callers that force a
stream pay for any fresh cell. Section 13.4 admits only an empty or
`Div` row.
[Issue 9491](https://github.com/robot-head/vesper/issues/9491) tracks these.

**Lent closures in Lean.** The extractor models a lent closure's captured
writes only where it can make the callback's environment explicit, and refuses
the closure otherwise. It refuses when a method that takes such a callback shares
its name with another function or a built-in mutator, when the call lends a
stored function value or a named function with a parameter that is not `in`, when
the call writes type arguments, when a closure uses a callback parameter of the
enclosing function, when a closure inside another closure would put a name the
outer closure captures into a record of several captures, and when the closure
binds a captured name again. Inside a `handle` body, it also refuses an abortable
call through a function value with `inout` parameters made outside that body. No
check proves in general that the module with explicit environments means what the
source means.

**`match inout` in Lean.** The extractor spells out an arm's writes as a
rebuild of the matched place when the arm ends, and refuses the module where
that could differ (§9.2): for example an arm that returns early, or one in a
function that declares an effect row. No check proves in general that the
rewritten module means what the source means.

**Scoped memory and worker access.** `ElementCorrespondence` covers selected
Wasm guards and address saves, and `WorkerScheduleCorrespondence` covers
threaded Wasm pool slab sizing, control and lane separation and atomic index
claiming, self-hosted native SSA record emission, byte and word view guards,
sequence-loan separation and worker storage reservation, and Cranelift
scope-fork context offsets and touch-record conflict scans. Symbol decoding,
general source-to-origin elaboration, host thread and futex primitives, and
machine-code simulation for arbitrary lowered worker bodies remain open.

**Handlers.** The extracted WAL writer synchronizes its frame before
returning or raising in any lawful monad. For a client that saves this
frame and discards the failure continuation, `emitted_client` covers
arbitrary captured state, state updates and exit actions.
`ScheduledHandlers.issued_cps` connects the extracted queue and cleanup
decisions to finite one-shot trees in `HandlerGrades.General`. The caller
supplies the task selector, the scope lookup and representations that
round-trip each capture and state. Each request waits for a selected
reply. Elaborating arbitrary source handlers into these trees and deriving
those inputs are open. So are source grade inference, full dependent-heap
calls and integration with linear handler state.

For a supplied allocation table and decoded unwind rows, the AArch64,
System V x86-64 and Win64 switch proofs check the listed general-register
identities, spill bounds and aliases together. On a complete, aligned
copy of the stack, the extracted byte reader recovers the words used for
register and spill lookups. The nested example recovers both handler
identities. For the scheduler stack, `captured_view` derives the copy
premise from the park loop's ordered word transfers and the reader's
byte loop. The result covers only the whole words in the first 256 KiB
of the saved range. It assumes separate live mappings, successful word
accesses and a stable parked handle. For the fiber itself, `fiber_view`
derives the word view from a byte-for-byte transfer and `windows_failure`
rules out using a partial read.

For supplied DWARF rows based on the stack pointer, the [row
proofs](../../packages/vesper-fiber-unwind/CfiRows.lean) derive the
general-register and spill lookup from the packed rules. An expression
or a computed value supplies no physical location for this check.
[`DwarfCorrespondence`](../../packages/vesper-fiber-unwind/DwarfCorrespondence.lean)
checks bounded byte and LEB128 decoding, backend call-frame emission,
function-table validation, `.eh_frame` indexing and CFA row execution on
the canonical System V and AArch64 call frames.
[`PlatformUnwindCorrespondence`](../../packages/vesper-fiber-unwind/PlatformUnwindCorrespondence.lean)
checks Win64 PE `UNWIND_INFO` encoding and stepping, Darwin arm64
compact unwind decoding, generated-before-host format routing, and
parked-handle and continuation generation lifetime. Deriving
`cfi_event` sequences from arbitrary lowered source calls, evaluating
DWARF expression-valued locations, and verifying foreign `.vsys` image
discovery and memory-copy calls remain open. The native prototype needs
a parking clock at each required depth.

**Refinements.** The Sundance checker handles direct, deterministic scalar
expressions and scalar loop invariants. The proof uses its extracted
candidate storage, retirement, round and acceptance operations. The circuit
model covers all nine qualifier shapes on unsigned words and flags.
The scan supplies the tag numbering and the result of each query. Proving
that the checker generates the right queries from source and that its
solver justifies each positive verdict remains open.

A scalar `while` invariant can admit a state the program never visits.
If a counterexample depends on that approximation, the source prover
[checks short executions](VALIDATION.md#bounded-inference) from the entry
state. It can miss failures that require several trips through the loop.
The search can report a failed proof but cannot establish a contract.

The refinement solver covers less than the logic of Section 4.5
([#9907](https://github.com/robot-head/vesper/issues/9907)). A `u128` or
`i128` term adds, subtracts, compares and applies bitwise operators, and a
`u128` term also multiplies, divides and takes remainders by a constant. The
checker declines a refinement that multiplies two `u128` variables, divides
by a variable of any width, or multiplies, divides or takes a remainder of an
`i128`. It does not prove a signed checked product such as `x * 2`, for an
`i64` `x` in `0..=10`, free of overflow. Its proof budget leaves some true bounds undecided, among them some products of
two variables, and an undecided obligation is rejected. `vesper semver`
compares constant integer ranges by their endpoints and uses Sundance for
integer difference constraints and typed word expressions. The word
reader accepts Boolean and integer columns, literals with one word of
magnitude and a fixed set of operators. Arbitrary calls, missing types
and exhausted search budgets give `unknown`.

**Strong updates.** For calls that borrow static product projections of
fully initialized locals, `UpdateCorrespondence` derives the packed rows,
authorized walks, addresses and snapshots from typing and an owned heap
representation. For two mutable arguments of the same type within one
local, `exchange_call` derives permission from the typed call. The exchange
preserves the ownership tree and both slot addresses. Every leaf reads
the value specified by the swap, even across products at different depths.
The proof assumes stable versions, a path pool that fits in a word and
a representation of the original locals. Deriving those facts from the
checker, covering reborrows and mixed calls with moves, and proving a
callee satisfies its dependent obligations remain open.

**Ghost code.** Erasure is proved for checked annotations and closed,
terminating ghost computations. `GhostCorrespondence` derives call recording,
reachability, body screening, arbitrary-depth totality, wrapper stripping and
AST runtime projections from `GhostExtracted`, preserving finite traces and
infinite streams across changes to erased inputs and proof schedules when
retained runtime keys, values and step relations agree. `CodegenComposition`
erases ghost rows in slot IR, and `OperationalGhostBridge` instantiates Wasm
and native `BackendSimulation` targets preserving observable traces and
exact-once linear exhaustion. Captured ghost tokens, dependent heap typing,
clocked ghost recursion, surface parsing and binary emission provenance remain
outside this scope.

**Ordered contexts and capsules.** Source event emission, solver integration
and combined operational soundness for ordered (LIFO) contexts are open.
Capsule admission checks explicit evidence; deriving that evidence from a real
heap graph is open. Clock quotients: source elaboration and binding
certificates to implementation bodies are open.

**Linear exhaustion.** For one tracked whole binding, `branch_uses_exact`
characterizes the continuing paths that the use, join and debt checks
accept. It takes the finite tree of accesses and branches as input.
For a fixed collection of distinct element IDs,
`LinearCorrespondence` relates the extracted use and debt tests to the
frame model. It takes the interleaving, ID resolution and indexed
disjointness decisions as inputs. `LinearExhaustionBridge` accounts for
every mint and consumption, including reused IDs. Its translation of frame
actions has no continuation capture or resume events. Relating arbitrary
index expressions, latent effects and continuations to the translated
actions, and proving the required simulation for compiled binaries, remain
open.

**Grammar (Chapter 2).** The LL(2) checker and Lean parser proofs cover the
encoded productions. Given a digit position and a plain integer return,
`DecisionCorrespondence.Literal.number_span` derives the body bounds and
alphabet. The word proof covers separators and both overflow branches.
Dispatch to the number routine, suffixed tokens and the 128-bit fallback
remain open. The full parser, general diagnostic formatting and
dispatch, and item recovery are not proved. Preservation of the exported
grammar tables through export and execution, and equivalence over the full
grammar including error recovery and contextual tokens, are open. Not every
manuscript example has a parser test.

**Generators (Chapters 5 and 8).** `GeneratorStateSafety`,
`GeneratorDelegation`, `GeneratorEffectTrace`, and `GeneratorOwnedPlaceIR`
prove frame fusion, slot and continuation clearing, delegation cursor
preservation, lawful-monad poll correspondence, and local root preservation
for their admitted fragments; general correspondence for all generator bodies
is open. Standalone Stage 2 lowers copy, affine, and linear item and capture
ADTs (`Option`, `Result`, `Box`, `[K-Adt]` field-floor records, and generic
`struct`/`enum` ADTs instantiated with copy, affine, or linear type
arguments), lowers deferred generator shells alongside `dyn Stream[T]`,
`Box[dyn Stream[T]]`, and Pact traits in one module, and lowers scalar
`ChunkSeq` operations in `verified-codegen`. Full type inference across
arbitrary unannotated generator bodies, non-scalar `ChunkSeq` lowering in
`verified-codegen`, suspension in remaining expression positions, and general
iterator loops remain open.

**Continuation fission (Chapter 6).** This chapter is a proposed extension.
`lean/ContinuationFission.lean` assumes installed loans and a correct terminal
acknowledgement from the I/O boundary. The grammar, production lowering,
hardware completion guarantees, detachment timing and quarantine admission
bounds are open.

**Macros (Chapter 7).** Forge checks mount grants and cached requests;
`AnvilIntegrationSafety` proves grant-table construction, host expansion
lifecycle transitions, and the unified authority boundary across builds,
macros, zero-authority editor invocations, and runtime execution, while
`ForgeCorrespondence` connects those bounds to the extracted invocation gate.
Macro provenance and FFI authority need further evidence.

## Part II: compiler, verification and packages (Chapters 8–12)

**Compiler pipeline and PlaceIR analyses (Chapter 8).** The shipped compiler
and tools (`//:vesper_shipped`, `@vesper/cli`) build and run without linking
`vesper-cranelift-sys` (which lives only in the manual oracle workspace
`tools/cranelift-oracles/cranelift-sys`). `OrderedContexts`,
`ResourceGrades`, `LinearExhaustionBridge`, and the generator proof modules
certify their modeled stack, grade, exhaustion, and poll-CFG fragments;
proving end-to-end refinement from the production `vesper-check-*` and
`vesper-place-ir` implementations to `HasType`, `CallProjValid`, `FrameSafe`,
and emitted machine code remains open.

**Extraction, semantic linearity, and transient sequences (Chapters 8–10, 13).**
`ArenaCorrespondence` compares extracted and modeled monads; relating general
extractor output—including defunctionalized `inout` callback lenses across
abortable rows, partial enum/slice prisms, and predicate-transformer adequacy
for fuelled stream loops—to accepted source programs is open.
General Simuliris/`blaze` replay lies outside the arithmetic and side-condition
models in `lean/RewriteWitness.lean`. The unified multi-arity `Sek`
representation of the built-in `ChunkSeq[T]` remains open.
`@vesper-std/collections::sek` implements that tree as a library. Its
snapshot modes are two types: `LocalSnap` appends in place into a tail buffer
beside the tree, not into the tree's own blocks, and `SeqSnap` never writes a
shared block. Its `par_map`, `par_filter` and `par_reduce` split a snapshot by
index into at most eight parts, not by `split` and `concat` of the tree, and take
pure functions with no effect row. Also open are
per-effect handler lowering with
abortive stack hoppers, the classifier check against capability scope
extrusion in `sugar` expansions (`E0412`), a proof that the split index of a
`split_out` lies within the slice (an index out of range traps when the program
runs), a `par_reduce` span bound below the snapshot's whole length, a work bound
for the two halves of a `split_out` below twice the slice's length, grades for
`par_reduce` with a combining function that is not a closure literal or on a
snapshot that is not a parameter, grades for `fill` on an `inout` slice,
and parts of function-object coercion after monomorphization. The checker
copies a generic function that lowers a closure to `dyn` once for each list of
type arguments it is called with, and refuses the closure (`E0633`) where the
function has an effect-row parameter or a trait bound, or where a call's type
arguments are not written and cannot be read from a literal, a parameter, an
annotated `let`, the result of a function without type parameters, or the
annotation of the `let` that takes the result. `vesper run`, `vesper test` and
`vesper build` compile function objects written in a program's root module,
and refuse an object type that holds itself, as when a closure captures a
function object of its own signature. `vesper run` also refuses them in a
module with generators or `dyn Trait` objects. For lent closures
(`[T-LentAbs]`), the checker judges capture overlap by root binding rather than
by field path, and the explicit capture clause is not parsed. A generic adapter can hold a callback
lent to the function that builds it only in a single-file program, where the
struct is bound by a `let` and only its fields are used; a use of the adapter
itself is refused (`E0324`), and an adapter cannot hold a closure that
captures a handler capability. `vesper build` holds in a plain
`fn` struct field a closure that captures at most three words, each a number or
`bool` it only reads; a `Box[dyn Fn(..)]` field holds any closure.
`FunctionalBehavior` proves properties of
small models of `$sync` write-back, slice prisms, fuelled folds, case-of-case
token traces, chunk merge density and snapshot isolation. The models are written
apart from the compiler, so they do not show that an implementation matches
them. `@vesper/lean-extract` and `@vesper/sugar`
(`E0412`) hold functions for these rules that no compiler stage calls. A
`sugar` expansion is checked as source written in place, so the handler and
borrow rules apply to it under their own codes. `@vesper/ir-check` validates
ownership in the program as lowered (`E0410`). A native build re-checks linear
balance after the optimizer's rewrites (`E0414`, `@vesper/place-ir::balance`):
it refuses a program in which more functions fail to balance after the
rewrites than before. The re-check follows the values a function owns and its
`in` and `inout` parameters, which are live at every return of a balanced
function. It does not follow what a closure or handler body receives as
`sink`, which may be a borrowed capture. `vesper run`, `jit` and `emit` only
forward scalar reads and are not re-checked.
`@vesper/optimize` serializes and checks arithmetic rewrites before installation.
A single-source Wasm build can emit a version 2 `VRWC` chain for those
rewrites and closed tail-arena specializations. `@vesper/rewrite-cert` replays
both versions. Its version 2 reader also checks destination, region,
handler and SIMD premises. The CLI does not emit a certificate for every
optimization. The Lean proofs concern decoded steps. Relating the byte
readers to the models and binding arbitrary step records to their program
remain separate obligations. The sequential extractor model is not
proved to match the emitted Lean text in general. The input proof starts from
a parsed JSON tree; parsing the text, including duplicate keys, is outside
it. Dominance of definitions over uses and constructor field typing are not
checked. General translation of source bodies into handler templates is open.
Termination, extraction correctness, publication integration and native
executable correspondence need separate justification. A zero-`sorryAx`
count alone does not establish correctness.

**Code generation (Chapter 10).** The arena allocator evidence certifies one
exported implementation (`allocate_once`) against both linked targets. Open
obligations include local initialization and register preservation through
whole-graph lowering; producer dispatch, operand selection, request decoding,
nonzero coercions and translation to native code; storage and reload through
plan temporaries; the decoder, stack mapping and physical register assignment
during clause traversal; source inference and name registration for the
operator index; faithfulness of the scanner projection for all helper effects,
scanner termination and agreement with native instructions; the remaining
lexer branches, runtime slicing and parser dispatch; binding the optimizer and
lookups to the shipped binary; and proof that general lowering preserves
result, charge and alignment for all requests, including dynamic ones.
`ArenaLoweringModel` models SSA resolution, stack-base bounds and request
accounting apart from the native backend. `DecisionCorrespondence` compares the
backend's block-parameter collapse rule with it, and the frame rounding and value
homes of the RISC-V and bare-metal AArch64 encoder. The x86-64 and AArch64 native
backend's frame layout has its own proofs and is not compared with the model, and
neither is the model's request accounting. For the extracted builder,
`builder_nested` covers finite trees of incoming reads, including recursive
misses. It assumes a valid block, enough space and a tree for each pending
variable. Deriving these trees from all source graphs remains open.

**Guarded code-generation certificates.** Each RV64 scratch input still needs
a source trace satisfying the postcondition. Execution of the external stub
and the operating system is outside the proofs. `CodegenHeapBounds` derives
the RV64 heap index from a checked allocation and view. Proving allocation
liveness across calls is open. `CodegenFailureEdges` models the relevant
AArch64 and x86-64 flag updates before the failure branch. Its input registers
and the link between a certified image and the loaded executable still need
justification. `CodegenComposition` and `CodegenControlFlow` do not prove
lowering, discharge the invariant for compiler output, or cover calls, frame
layout, physical addresses, byte encodings or hardware semantics.

**Bootstrap and DDC.** The reference compiler in `tools/ddc-path-b` parses
the Stage 2 source subset independently. The argument assumes a faithful
translation to C11 and a trusted translator executable, runtime and host.
A native Vesper compiler built from the same seed may introduce a common
fault. The test uses public keys and simulated report data. The separate
release verifier needs a trusted operator registry, platform pins, current
collateral and an authenticated TDX quote or SEV-SNP report. The bootstrap
check compares the CLI core, the generated Lean sources and reports, and
the WAL executable byte for byte. The release model needs a complete plan,
a fixed recipe and an independent faithful build. It leaves the actual
optimizer witnesses, backend simulation, linker and remaining products
to check separately.

**Package resolution (Chapter 11).** `LoomCorrespondence` covers feature
visits, scheduling, retained edges, capability closure, diagnostics and the
snapshot decision on decoded tables with stated invariants. The proofs assume
the input spans, lookup tables, ordering and storage bounds they use.
They leave open the construction of those inputs from arbitrary manifests,
the full root traversal, system lookup and name validation, conformance to
external SemVer, completeness of version search, the wording and order of
the full report, and native execution. For a finite graph that contains all
the callees and callbacks of its members, `CapabilityEffects` derives the
least fixed point of the modeled per-function effect masks. A rejected
entry point has a simple path to a direct effect outside its ceiling.
The checker tests declared effect rows at each call, and the unused-capability
lint takes a union over the package. The [host import check](VALIDATION.md#host-effects)
constructs a graph for a restricted core WebAssembly module. It trusts the
decoder, considers every table initializer a possible indirect target and
allows the host to call back through any function export. The mask describes
which bindings a caller can reach in this graph. It leaves open what those
imports do, how the loader enforces their permissions and how to derive
the graph from native code.

`@vesper/loom-registry` requests a declared `default` feature when admitting
one edge. A catalog solve does not request that feature by name
automatically.

**Scripts and schema generation (Chapter 11).** `ScriptSafety` covers a
canonical Windows argument codec and successful cleanup in a child-process
model. It does not establish correspondence with each platform's launcher
or with programs that parse their own command lines. The standard-library
script path cannot combine native execution with a script lock. The script
launcher does not maintain a persistent executable cache.

The schema planner accepts the manifest tables in Section 11.10, and
`vesper check` and `vesper build` run the root package's `[[codegen]]` steps
through the schema driver. The driver expects a host-supplied
`VESPER_LOOM_BUILD_CONTEXT` and a runner that accepts
`run --cache DIR --request FILE --out DIR`. The command
`vesper-loom-step` runs a component directly or serves the sandbox protocol.
The mixed-protocol acceptance test checks its output in a temporary package
independently of the scheduler. `SchemaCodegenSafety` takes effect rows as
input and models tag allocation and retirement within one message lineage.
It leaves open the extraction of effects, guest isolation, compiler lowering
and wire compatibility of generated codecs. A generated function can grow
a `ChunkSeq` without declaring `Alloc`. With both bounds empty,
`lower_schema_outputs` accepts this function. Ordinary package checking
rejects the same source in a handwritten module with `E0700`.

For the delivery handler in Section 11.10, `vesper check` diagnoses a
parameter consumed on only one branch (`E0309`). It accepts two successive
`(sink lease).ack()` calls on the same branch if the first result is
discarded. A native build that reaches the handler rejects this example
at the check of linear balance after optimization (`E0414`).

**Package registry (Chapter 11).** `vesper-fetch`
(`packages/vesper-tool-fetch`) reads a manifest's `[registries]`, verifies the
releases its registry dependencies can reach and writes them to a catalog, from
which `vesper resolve --catalog` selects a release for each registry
dependency. The following limitations apply.

- On Windows the registry state directory of `vesper fetch` is protected only by
  its access control list: `@vesper/loom-tuf` checks no owner and no permissions
  there.
- Nothing removes what `vesper fetch` keeps in the content store, which every
  workspace shares and which does not record who uses a blob; `vesper cas`
  maintains a store.
- `vesper fetch` accepts at most 262,144 delegated roles, which bounds the
  packages of one registry. It fetches only the roles of the packages it
  resolves, and reads the whole `targets.json` and snapshot, which list every
  package: about 80 MB and 30 seconds for each package fetched at that size.
- Requests are HTTP/1.1, one at a time.
- A `releases` row records no builder receipt or `.olean` certificate digest,
  and no tool verifies either.
- A registry is written only by `@vesper/loom-publish`, a library that holds it
  in memory and signs with seeds its caller supplies, for tests. It takes a root
  that `sign_root` signed apart from it, and makes its daily signatures through
  `daily_public` and `daily_signature`, which use keys in a Cloud KMS key
  ring, through `gcloud`, when the seeds name one: an ECDSA P-256 key for the
  targets, snapshot and timestamp, and Ed25519 keys for the rest. The root
  cannot be rotated, and the targets, delegated roles and snapshot expire on the
  one date the caller gives, the timestamp on another.
  `@vesper/loom-replay` publishes into it from the upload alone: the compiler
  exports the interface `--as-published`, against the newest published release
  that meets each dependency, without backtracking. The caller may have the
  compiler run under `vesper-confine`, which on Linux keeps it off the network
  and, apart from what the run needs, off the file system, or under
  `vesper-gvisor`, which runs it in gVisor where `runsc` is installed. Neither
  limits its memory, it can read the system's directories, and nothing makes a
  registry use gVisor rather than the host's own kernel. A release
  whose interface the compiler cannot export is refused. It yanks a release
  by logging a new revision of its record, which carries no withdrawal reason and
  asks for no token; the library's caller is trusted. Nothing tombstones a release.
- `@vesper/loom-local` keeps such a registry in a directory and serves it over
  plain HTTP on the loopback address. A test registry has fixed public seeds. A
  public one signs with a Cloud KMS key ring and a witness key of its own, signs
  its metadata again each hour as it serves, one Cloud KMS call a document with
  no request answered meanwhile, so that it expires within a week, under
  a root that `vesper-loom-root` signs on another machine from a key in a file,
  and is reached by an `https` URL through a web server that ends TLS, as
  `deploy/registry` sets up. It runs on Linux and macOS, takes one request at a
  time and confines the compiler on Linux; elsewhere only a test registry
  publishes, `--unconfined`. Its server takes uploads and yanks with the tokens
  of `@vesper/loom-auth`: a capability token bound to the client's key, and a
  proof of that key on every request. A test registry's identity provider is a
  test one whose seed is public, so it authenticates nobody unless given GitHub's
  key set. A public one takes GitHub Actions OIDC tokens alone, and reads
  GitHub's key set again as it ages. With those tokens a scope is kept to the
  GitHub owner of the same name, by the owner's numeric id. It takes no other
  provider and no WebAuthn, has no way to move or release a scope, compares a new
  scope only with the scopes it has recorded and with `std`, and limits no
  account's requests. Its accounts and grants are lines in a file, and it
  remembers the proofs it has taken only while it runs. A yank's reason, and who
  published or yanked, are kept beside the journal and are not in the log or the
  index. The server is the only
  witness of its log. The directory commands `publish` and `yank` ask for no
  token.

Only `loom-local upload` uploads a package, and only to a `loom-local` server.
For a package directory `vesper publish` runs the
check, the SemVer gate over the package's interface, the SBOM and advisory
gates over a solution snapshot, the Lean replay gate and the builder quorum gate
over the archive's source tree. A public contract the exporter cannot represent
blocks the gate after the first release. There is no exchange with a WebAuthn
provider or any OIDC provider but GitHub Actions, no hosted registry service and no
`[L-RegPublish]` implementation. `vesper add` writes one dependency from the newest
release that fits and leaves the graph check to `resolve`, and it does not compare a
name with lookalikes or hold back a new release. `vesper login`, `yank` and `owner`
sign in only with a token of the registry's identity provider, which a public registry
takes from GitHub Actions alone, and a change of owners is not recorded in the
transparency log. A package's first owner is granted on the server. `@vesper/loom-tuf`,
`@vesper/loom-quorum`,
`@vesper/loom-admission` and `@vesper/tool-publish` have no Lean refinement
proofs.

**Compatibility (Chapter 12).** The checker compares nonnegative affine
resource grades on independent unsigned inputs and sequence lengths.
It checks work and span separately. It also decides bounded integer
differences and fixed-width word predicates. Nonlinear costs and general
program predicates lie outside these decision procedures. A checked caller
witnesses one use. The client theorem covers every finite prefix under
the stated ABI, model, precondition and postcondition assumptions.
For decoded manifests, `ExportCorrespondence.Catalogue` checks name matches
using the extracted comparison. Its separate slot model requires the old
order, target, widths and layout metadata. The CLI compares names. Neither
proof establishes JSON decoding or the provenance of the supplied metadata.
An embedded interface binds a compiler record to object bytes.
Establishing the provenance of those bytes and proving that their
instructions implement every recorded contract remain separate obligations.
An object with no record needs a reproducible source build.

## Part III: runtime (Chapters 13–17)

**Fiber parking and I/O requests.** The park emitter proofs cover request
emission and byte-buffer copyback. Scalar writeback and execution, deriving
the live binding across lowering, response execution and native effects,
deriving the input invariants from earlier lowering, and connecting every
return, failure and cancellation edge to the scheduler's actual pending
operation, scope and owners are open. Given the admitted inputs and
representable queue operations, `QueueCorrespondence.scheduled_balance`
accounts for every task and its data in the outstanding requests, ready
queue and replies. It assumes the request table model and proves no
eventual delivery.

For the native ready queue, [the batch proofs](../../packages/vesper-pulse/ReadyBatches.lean)
cover enqueue, marking the pending suffix for cancellation, taking its
oldest event, relocating the remaining reads and clearing an exhausted
inbox. For read completions, a
later poll cannot supply missing bytes to an earlier one. The proof ends
at the proposed byte copy or error. It assumes representable lengths and
enough fuel for the extracted loops. To connect a read to the request
table, it also assumes a live request, its task handle and selection of
the delivery branch. Derive these facts through mixed start, yield and
I/O histories, including failed cancellations, and verify the foreign
copy and the actual storage used by each driver.

**Cancellation and escrow.** `ContinuationFissionWorkers` models suspension
admission and escrow custody. `DecisionCorrespondence.Suspension.all_choices`
uses the extracted reaper conflict test in a model of the scan. It assumes
safe frozen loans, registered owners and a place comparison that detects
overlap between known places. It covers every selection of one recorded
origin per parameter. Derive those inputs and the completeness of the
origin lists, including aliases into mutable state, at every suspension
through lowering.

**Fiber stacks.** `DecisionCorrespondence.MappedStack` covers the Linux,
macOS and Windows stack plans and the usable address calculation under
alignment, placement and address bounds. Windows includes five pages for
overflow reporting in addition to the guard. Mapping, protection and
first-frame placement depend on operating system and ABI assumptions.
`RuntimeFrames` models completion leases. The timer wheel's generation
check is separate from matching I/O completions in the actual drivers.

**Systems requirements.** DMA cancellation and stack lifetime handling, region
escape and rewind safety, native-code isolation, snapshot transport teardown,
attestation and constant-time protections, and the remaining hardware,
alignment, SIMD, SMP and eBPF requirements are not implemented and verified.
The manuscript's warnings do not implement these controls.

## Parts IV–VII: tools and libraries

- The language server binds a generated preview to its schema input only when
  the input sits under the `.ves` file's directory, at the path the adjacent
  `.ves.map` sidecar records. It does not map that mount path through the
  `Loom.toml` input mappings, so a preview whose input lies elsewhere has no
  definition target (Section 11.10).
- Lint autofix verification is proposed. `projection_narrowing_preserves_disjointness`
  does not establish that a production autofix meets its subset premise.
- RDMA revocation and partition behavior, GPU backend fallbacks,
  deterministic floating point, UI targets, database latching and bounded
  stream state, migration alias handling and the other domain-specific
  constraints need design and tests.

## Publication

- Prose claims need owner review; the source checker validates only cited
  declaration signatures and replays cited proof artifacts.
- Illustrative code and crate or package references need an
  implementation-by-implementation audit.
- The bibliography needs a source-by-source check of links and claims.
- The publication checks validate structure, code preservation and cited
  proofs, not technical claims.
