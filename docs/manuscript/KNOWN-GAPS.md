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

**Modes and crossings.** `ModalCorrespondence` covers decoded declarations,
masks, receiver method resolution, lexical binder search, recursive `mentions`
walks and signatures through the extracted transfer functions, and
`ModalCoverage` models parser symbol registration, lexical scope push/shadow/pop
restoration, graph seed retention and transitive crossing containment. Direct
refinement from the production parser AST elaborator into `ModalExtracted`
remains a model boundary.

**Projections, modal closures, and destinations.** Separation is proved for
registered arguments through the emitted conflict scan. Still open: aligning
the scan's order pairs and conflict flags with checker state; registration and
release of loans from typed scrutinees; source elaboration and mechanized
correspondence for mutating (`inout`) and consuming (`sink`) lent closure
capture sets (`[T-LentAbs]`), boxed generic adapter captures (`E0324`), sparse
0-CFA caller-provided closure environments, age-graded constructor holes
(`[T-HoleFill]`), and defunctionalized `lazy` enum forcing with Schorr-Waite
pointer reversal; proof that every receiver and operand form enters the scan;
deriving expression rows from the parser with stable slot resolution, layout
and access coverage; and `LoanCoverage` relates modeled element-level projected loans, subrange
lenses and branch joins to `ScopedMemory` byte separation and `2^width` machine
bounds, while direct AST-to-layout refinement across every aggregate form
remains open. One explicit mutable view can still update two sibling fields.

**Scoped memory and worker access.** `ElementCorrespondence` and
`ViewCorrespondence` verify Wasm access guards and worker permutations under
supplied operands, stable descriptors and backing storage, and
`ScopedMemory.Workers` (`backend_schedule_covered`, `cross_backend_reschedule`)
models cross-backend byte coverage and schedule permutation independence across
Wasm, x86-64, AArch64 and RV64 lowering records. Symbol decoding, operand
selection, local lifetime, allocation stability and concrete native instruction
extraction remain open.

**Handlers.** `HandlerGrades.General` extends one-shot CPS correspondence to
environment captures, threaded linear handler state invariants, scheduler
cancellation frames and terminal linear/affine capture discharge, while
`HandlerEvidence` verifies non-aliasing callee-saved/spill allocation tables,
8-byte spill disjointness and multi-frame prologue/unwind round-trip across
`arm64`, `sysvX64` and `winX64` alongside `StateExports`. Source grade
inference, full dependent-heap calls, physical Win64 switch-image decoding and
per-depth native parking clocks remain open.

**Refinements.** The Sundance checker handles direct, deterministic scalar
expressions and scalar loop invariants, while `CircuitTranslation`,
`QualifierInference` and `SourceEncoding` (`src_pipeline_end_to_end_sound`)
verify the AIG bit-blasting, bounded Houdini/fixpoint qualifier-inference and
`while`-loop verification-condition encoding models. Connecting those models to
a general shipped refinement solver binary remains open.

**Strong updates.** `UpdateCorrespondence` verifies versioned heap updates
and swaps under path-accuracy, authorization and representation premises, while
`StrongUpdate.Graph.dependent_call_authorized` and
`TypedPlaceRefinements.dependent_exchange_accurate_and_represented` derive
target distinctness, call compatibility, walk existence and frame-preserving
value representation in the owned-tree heap model. Elaborating arbitrary source
calls into `OwnedTree` witnesses remains open.

**Ghost code.** `GhostCorrespondence` verifies totality-walk budget decrease,
argument relevance and absence of silent divergence on extracted ghost records,
and `OperationalGhostBridge` proves finite annotation draining without runtime
leakage plus observable trace equivalence across Wasm, x86-64, AArch64 and RV64
`BackendSimulation` records. Captured ghost tokens, dependent heap typing and
concrete binary instantiations of `BackendSimulation` remain outside the bridge,
and the instrumentation is not a source elaboration.

**Ordered contexts and capsules.** Source event emission, solver integration
and combined operational soundness for ordered (LIFO) contexts are open.
Capsule admission checks explicit evidence; deriving that evidence from a real
heap graph is open. Clock quotients: source elaboration and binding
certificates to implementation bodies are open.

**Linear exhaustion.** Stage 2 tracks declared linear types through records,
projections, closures and branches, and `LinearExhaustionBridge` proves
sequential frame-debt composition, abort rejection under non-empty debt,
partitioned `n`-element container exhaustion and `compiled_program_machine_theorem2`
under `BackendSimulation` and `CompiledProgramEvidence`. General static
array-index disjointness inference and concrete machine-binary instantiations of
`BackendSimulation` remain open.

**Grammar (Chapter 2).** `GrammarCertificate`, `BracketCorrespondence`,
`GrammarNonMalleability.Classification` and `ParserDriverExecution` cover the
731 exported LL(2) productions, wire serialization round-trips, signed/unsigned
unary negation literal classification, contextual token stream resolution and
stalled-item `[.issue, .bump]` recovery refinement. General diagnostic
formatting and full AST construction equivalence across every production and
manuscript example remain open.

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
`AnvilIntegrationSafety` and `ForgeCorrespondence` verify grant-table
construction, host expansion lifecycle transitions and the unified authority
boundary, while `CapabilityEffects` models transitive effect-graph coverage
across `.vsys` FFI bindings, downstream callees, re-entrant callbacks and WASI
host ceilings. Macro token provenance and foreign C body verification remain
outside the Vesper model.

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
for fuelled stream loops—to accepted source programs is open. Semantic
`Linear PlaceIR` edge tokens (`E0414`), pointer-threshold beta-inlining,
Simuliris/`blaze` certificate replay in `lean/RewriteWitness.lean`, and the
unified multi-arity `Sek` representation of `ChunkSeq[T]` / `SeqSnap[T]` with
per-chunk reference-counted supports remain open between the specification and
the shipped self-hosted toolchain. So do per-effect handler lowering with
abortive stack hoppers, the classifier check against capability scope
extrusion in `sugar` expansions (`E0412`), work and span grades on `Pulse`,
and function-object coercion after monomorphization: the checker refuses a
closure lowered to `dyn` whose captures or signature mention the enclosing
function's type parameters (`E0633`). `ExtractorSoundness`, `FuelWrapperEquiv`, `ExtractorInput` and `EffectPlaces`
connect JSON-decoded `Intake.J` programs, monotone `$fuel` companions and lawful
`HandlerCPS` lifting to emitted monadic evaluation for the modeled OwnedPlaceIR
fragment, though raw JSON text lexing (including duplicate keys) and unmodeled
source constructs remain outside `Intake.J`. Dominance of definitions over uses and constructor field typing are not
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
operator index; faithfulness of the scanner projection for all helper
effects, scanner termination and agreement with native instructions; the
remaining lexer branches, runtime slicing and parser dispatch; binding the
optimizer and lookups to the shipped binary; while `ArenaLoweringModel` models fuel-bounded recursive predecessor lookup,
block sealing during local traversal, 16-byte linked stack-base bounds and
direct-versus-CFG dynamic request lowering; extracting the full production
native backend into that model remains open.

**Guarded code-generation certificates.** Each RV64 scratch input still needs
a source trace satisfying the postcondition. Execution of the external stub
and the operating system is outside the proofs. For failing arithmetic rows on
AArch64 and x86-64 the proof decodes the branch from the abstract inputs, not
from executed flags. General correspondence with the compilers' emitted
images is open. `CodegenComposition` and `CodegenControlFlow` do not prove
lowering, discharge the invariant for compiler output, or cover calls, frame
layout, physical addresses, byte encodings or hardware semantics.

**Bootstrap and DDC.** The Stage 2 fixed point and WebAssembly release
builders (`cli_wasm_core`, `exe_builder`, `port_builder`) are checked by
`BootstrapDdc` (`fixed_point_generations_agree`,
`release_quorum_refines_all_artifacts`) and the `release-builders` /
`bootstrap-evidence` tasks under explicit digest-injectivity and backend
simulation hypotheses. A full Wheeler-style diverse front-end Path B and
unconditional machine-code refinement of the entire self-hosted compiler remain
design targets.

**Packages (Chapter 11).** The Loom closure and ceiling proofs cover the
emitted worklist and table decisions. Not verified: system lookup
construction, spelling order, system name syntax, external semver ordering,
input offsets, candidate and feature-table ordering, full root traversal,
scheduling and target resolution across packages, active graph construction,
diagnostic text and order, and native execution. The full launcher path for
cross-platform scripts is not verified.

**Compatibility (Chapter 12).** Source compatibility is separate from layout
and binary compatibility. `ExportCorrespondence` and `ReleaseContract`
(`emitted_abi_layout_identity_authenticated`, `passing_mode_by_value_or_pointer`,
`emitted_abi_chain_tables`) verify exported layout bounds, passing-mode
stability and multi-release symbol-table chaining in the ABI contract model,
while model-brand transport and full source-level SemVer proof transport remain
open.

## Part III: runtime (Chapters 13–17)

**Fiber parking and I/O requests.** The park emitter proofs cover request
emission and byte-buffer copyback. Scalar writeback and execution, deriving
the live binding across lowering, response execution and native effects,
deriving the input invariants from earlier lowering, while `FiberLease.EdgeCorrespondence` models single-delivery terminal
arrival matching across normal return, `Fail` abort and cancellation edges; end-to-end
native binary extraction into that arrival model remains open.

**Cancellation and escrow.** The extracted lookup and overlap proofs assume
complete alias rows, while `ContinuationFissionWorkers` models suspension-site
owner resolution, overlapping mutable-alias rejection and transitive
escrow-to-reaper custody; deriving complete alias rows directly from full
compiler lowering remains open.

**Fiber stacks.** `StateExports` verifies reservation and first-frame
layouts under ABI, symbol and caller-placement assumptions, and `RuntimeFrames`
models guard-separated 16-byte-aligned frame admission, monotonic lease
generations and single-delivery completion matching across Linux `io_uring`/`epoll`,
macOS `kqueue` and Windows `IOCP`; host OS memory mappings and kernel driver
queues remain external.

**Systems requirements.** DMA cancellation and stack lifetime handling, region
escape and rewind safety, native-code isolation, snapshot transport teardown,
attestation and constant-time protections, and the remaining hardware,
alignment, SIMD, SMP and eBPF requirements are not implemented and verified.
The manuscript's warnings do not implement these controls.

## Parts IV–VII: tools and libraries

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
