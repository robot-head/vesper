# Source-linked symbolic predicate protected state

The selected symbolic checker routines maintain the source product/pending pools,
loan path, owned locals, unpacking state, and marker through predicate encoding,
checking, and assumption. The correspondence concerns returned states of the
normally emitted finite-fuel routines, including semantic refusal. A fuel
exhaustion returns no state. The checker can legitimately change its Context,
wire arena, wide-literal storage, proof status and proof budget.

The source projection retains actual recursive `encode`, `constant_term`,
`encode_pred`, `assume_pred`, and `check` bodies, the selected guards and
scalar helpers, and the fresh/field product routines. The finite AST/metadata
read adapters supply explicit resolved type, name, field, constant, expression
and enum queries without changing Prover. The Context-only solver adapters
supply explicit response data, not an assertion of actual SAT soundness.
A Context result is copied into Prover only at the original projected
assignment; the recursive full-Prover encoder response is derived by finite
fuel induction, not assumed. The protected projection is not full Prover
equality. No parser, arbitrary source typing, source semantic contract truth,
or backend runtime equivalence is established.

`CheckPredCommon_check` is the actual emitted check preservation theorem.
Its proof uses each of the 44 emitted successor blocks and a finite fuel
induction, together with the actual recursive encoder proof. The original
bounded solver calls retain their Context state and actual branching on verdict.
`ScalarCommon` establishes the same nonliteral scalar shape fit/settle
identity and term read congruence. `FreshPublish` establishes exact successful
finite product publication, append-only arena prefix and ordinal read,
and pending prefix rollback by the actual product routines. The finite recursive fresh producer's separate custody projection
is described below. Arbitrary field summary correctness is not established.

The finite field-name scan follows the actual field_decl generated loop
and its selected read-only row and refinement-query results at precise
residual fuel. The terminal classification checks zero matching refinements
before distinguishing one matching field from an ambiguous name. The
`FieldNameModel` list count/last-field lemmas describe the finite accumulator
separately; a complete arbitrary source interner-to-scan correspondence is
not established. `BoxCheckPartJoin` proves the actual boxed check preserves
the same protected projection, including its full recursive check callback.

`FreshFieldBind` distinguishes actual full-state child calls from the
restricted ctx/wires tag response. `FreshMulti` gives the actual
predecessor-fuel Option, Result (both recursive child states), and ordinary
child successor obligations. These individual obligations use their
predecessor family theorems, which the finite-fuel fresh-family induction
below discharges for the protected custody projection. For admitted ordinary row traces with
actual child responses, append-only arena prefix, pending prefix and custody
premises, `FreshOrdinaryLoop` derives the actual next source state and
ordered pending rows. `FreshOrdinaryTerminal` replays the actual projected
make_product publication and failed-child pending rollback, preserving
original pending rows and retaining earlier child allocations. The actual finite-fuel field checking and assumption families extend the
predicate protected-state theorem. `ResultCheckPartJoin`,
`OptionCheckPartJoin`, `FieldKeepPartJoin`, `EnumIsPartJoin`,
`ResultAssumePartJoin`, and `FieldAssumePartJoin` cover the separately
emitted successor blocks for `check_result`, `check_option`,
`keeps_field_invariant`, `enum_is`, `assume_result`, and the mutually
recursive `assume_box`, `assume_fields`, `assume_option`, and
`assume_enum`. Their entry theorems derive preservation of the protected
product/pending pools, loan paths, owned locals, unpacking, and marker in
returned states. Context, wire and status evolution is not equated to the
input. All finite AST queries and metadata adapters, and the Context-only
solver responses, remain explicit. This is a state-footprint theorem, not
a field invariant truth or solver soundness theorem.

`FreshFamilyPartJoin` proves the returned-state custody projection
`FreshPreservesState` by finite-fuel mutual induction over the emitted
`fresh_typed`, `enum_fresh`, `fresh_val`, and `sequence_value` routines.
It uses each actual successor block and the original predecessor-fuel
recursive callbacks, including both full-state Result child calls.
The returned state preserves loan path, owned locals, unpacking, marker,
wide literals, proofs, declined, quiet, approximate, while_proof, and
failure. Context, wires, kids, labels, and pending rows may change.
The narrower custody theorem alone does not imply arena-prefix or
descriptor-shape guarantees. A fuel exhaustion has no returned state.

`ArenaFamilyPartJoin` establishes a separate actual general append-only
arena theorem, `ArenaResult`, over the same four emitted finite-fuel
producer families. It derives the returned wires, kids and labels as
extensions of their input arrays for every returned state, including
semantic refusal. The proof uses the original `intern`, `make_product`,
Option/Result packing and recursive state callbacks; it keeps both
full-state Result child responses and both restricted sequence tag
responses. Pending rows are intentionally not included in this theorem.

`ArenaRead` derives stability of old live wire, child and label reads
against the actual append-only arena, including the original kind-gated
`kid` reader. Old index bounds are explicit; no out-of-bounds stability
is claimed. `ArenaPack` and `ArenaJoint` derive exact selected successful
Option, Result, sequence and enum terminal descriptors, ordered rows and
restored pending prefixes under explicit pending balance, representable
length and pool capacity guards. `ordinary_rows_next_actual` supplies the admitted ordinary
iteration's child arena and custody facts directly from an actual child
return, leaving child pending equality explicit in that intermediate
lemma.

`PendingCore` establishes the original emitted `make_product` and
`abandon_product` fixed pending-prefix truncation on both success and
refusal, together with the representable mark and paired-push budget
bounds. `PendingFamilyPartJoin` proves general guarded pending restoration
by finite-fuel induction over the same 108 original emitted successor
blocks and four producer entrypoints. The resource premise
`PendingBudget p fuel` consists of aligned input pending kid/label lengths
and the natural-number inequality `p.pending_kids.size + 3 * fuel < 2^64`.
This ensures representability of the actual UInt64 mark and allows the
predecessor-fuel paired append step. Ordinary and enum marked internal
cuts restore the current prefix through their original captured mark;
sequence preappend cuts use equality of the mark with the pending length,
since the refusal path can return unchanged. The proof retains genuine
full-state child callbacks, including both Result children, and the
restricted ctx/wires tag callbacks. Exact child pending restoration is
derived by the predecessor-fuel induction rather than assumed.

`PendingJoin` combines the proved append-only arena, custody and
guarded pending families into `InitPrefix` and `FreshCustody` for any
returned state of each of the four producer entrypoints satisfying the
explicit input budget. `ordinary_rows_next_guarded` discharges the
intermediate ordinary schedule's child arena, pending and custody
premises from the actual child return, leaving the actual healthy-child
condition, representable aligned budget, finite trace and terminal
guards. These facts concern returned states, including semantic refusal;
a fuel exhaustion has no returned state. The proofs do not assert
arbitrary descriptor semantic validity, source metadata correctness,
arbitrary source typing, source/runtime equivalence or linked solver
soundness.

## Guarded actual scalar and ordinary descriptor shape

`RealFreshLoop`, `RealFreshGuard` and `RealFreshSuccess` prove that every
successful return of the actual normally emitted `fresh$fuel` routine
passes the original width, Boolean-width, Context input bound and cursor
wrap guards. The loop proof derives the exact indexed raw modular
`input_bit(ctx.next+j)` schedule, term kind and width, updated cursor
and defined flag; it does not assert AIG valuation or linked solver truth.
The same normal emission already used below contains the 27 actual fresh
declaration lines (concatenated in emitted order, with their LF, SHA-256
`f753246e904e1b5fe2fe204d39259149cc73dbb33f05294ffd500bbda3d38d8a`).
No additional emitted source or fixture is required.

`OrdinaryDescriptorDispatch` follows the actual ordinary scalar and
product dispatch, including the precise residual-fuel metadata query
responses and original intern. `OrdinaryDescriptorModel` defines physical
recursive descriptor realization for unsigned widths and nonempty ordered
ordinary products of at most 256 children. It retains actual raw ordinal
kid and label rows, in-bounds scalar wire spans, and strictly earlier
product-child extents. Existing realization is stable under arena growth.
The actual scalar term result and admitted actual parent publication
construct realized descriptors under representable capacity and aligned
pool guards.

`OrdinaryDescriptorRun` and `OrdinaryDescriptorSound` use a mutually
recursive finite admitted source-run certificate and induction to derive
the actual returned source state, recursively realized descriptor and
balanced stored pool. Child realization, arena growth, pending restoration
and custody are derived through the inductive source return and the
previous actual family theorems; they are not supplied as child-shape
conclusions. The certificate retains the actual finite schedule, exact
read-only metadata responses at their original residual fuel, healthy
child conditions, representable wire and arena capacities, aligned
pending budget, and terminal guards. `OrdinaryDescriptorIndex` proves
the nonwrapping iteration reaches the actual element count from ordinal
zero. `OrdinaryDescriptorOrigin` identifies each actual raw label and
recursive child type at its original ordinal.

These 38 named audits cover successful scalar construction and soundness
of the admitted ordinary descriptor certificate, not completeness or
inversion for arbitrary successful source runs, ordinary source nominal
metadata correctness, arbitrary enum or special-type descriptor shape,
semantic bit valuation, actual linked SMT solver soundness, source/runtime
equivalence or complete item 7. The earlier native fixture source and its
controls are unchanged.

## Inversion of actual successful ordinary source runs

The ordinary loop inverse follows the original emitted branch and fuel
schedule. `OrdinaryInverseCuts` extracts the actual recursive child return
in block 64, rejects the unknown-child abandonment route on healthy
success, and extracts the genuine next ordinal or terminal branch. The
actual next iteration consumes five fuel units; the terminal consumes
two. `OrdinaryInverseTrace` derives the complete ordered child trace from
a healthy actual returned loop state by strong finite-fuel induction.
Pending restoration, arena growth and custody for each actual returned
child follow from the previous family proof; no admitted schedule is
supplied. The inverse extracts the original make_product refusal guards
as necessary conditions for healthy output.

`OrdinaryInverseScalar` inverts the actual unsigned fresh_val return,
including insufficient fuel and the unknown-return branch. It extracts
the actual successful term, exact Context and intern result.
`OrdinaryInversePublish` uses original pending order and representable
fuel/size arithmetic to derive the natural-number row count, positive
width and maximum width/store guards. The actual terminal's prepublication
store representability follows from the final returned store size, since
the actual healthy publication appends rows. The exact returned root and
stored row publication follow from the actual previous publication proof.

`OrdinaryInversePrefix` extracts the successful original option/result
metadata queries at their exact residual fuels, and follows the actual
ordinary dispatch. Its read-only metadata exclusion concerns returned
query values only; it does not require arbitrary low-fuel queries to
return. `OrdinaryInverseBranch` inverts the actual leaf or product route,
including the original product depth refusal.

`OrdinaryInverseDomain` defines a finite independent static
`OrdinaryDomain` over the actual Ast, written type and depth. It excludes
Option, enum, sequence and Result, identifies the actual unsigned or
ordinary direct product shape, and recursively classifies each real
element type at its ordinal. It contains no Prover, returned descriptor,
execution trace or realization premise. `ordinary_run_complete` in
`OrdinaryInverseComplete` then uses strong induction on actual fuel to
derive an existential `OrdinaryRun` certificate for any healthy actual
returned fresh_typed result in this domain, under `PendingBudget p fuel`
(aligned, representable input pending arrays) and `OrdinaryFits q`
(final wire count at most 2^64 and stored kid count below 2^64). In the
product case, the strictly smaller actual child fuel, returned child
values, recursive static metadata classification and retained arena
prefix discharge the child certificate obligations. No schedule, returned
child realization, terminal row count or exact parent result is assumed.
With input stored kid/label alignment, `ordinary_actual_realization`
composes the inverse and previous soundness proof to derive recursive
physical descriptor realization and final stored alignment.

These 22 named audits prove completeness in the stated finite ordinary
metadata domain, not arbitrary special types or arbitrary successful
source typing. The source metadata exclusion and child domain remain
external static facts; actual nominal metadata correctness, AIG semantic
valuation, linked SMT solver truth, concrete source/runtime equivalence and
complete item 7 are not asserted. The previous native fixture and controls
are unchanged.

## Derived ordinary arena capacity and raw static table domain

`OrdinaryGrowthTrace` derives the healthy actual terminal's positive
count, count at most 256, exact returned wire size and stored kid growth
from the actual ordered pending trace and original publication guards,
without a final-store representability premise. Its ordered child
growth lemma uses actual child returns and smaller-fuel induction.
The conservative depth allocation bound is
`OrdinaryAllocBound depth = 128 * 512^(6 - depth.toNat)`. Evaluator
fuel is reused among siblings, so a linear bound in that fuel would
not account for their total allocations. Instead, healthy actual scalar
construction allocates at most 128 wires, and the original product
depth and direct-child guards allow at most 256 child allocations plus
256 parent rows. The depth bound accommodates that growth and the
nonwrapping child-depth increment.

`ordinary_actual_growth` in `OrdinaryGrowthComplete` proves the actual
healthy ordinary source producer's returned wire and stored kid growth
by strong finite-fuel induction. Under conservative initial wire and
kid room and the original aligned representable pending budget,
`ordinary_actual_fits` derives final `OrdinaryFits`; that returned-state
capacity is no longer a separate assumption. With the static ordinary
domain and initial stored alignment,
`ordinary_actual_realization_bounded` composes actual completeness and
soundness to derive recursive physical descriptor realization and final
stored alignment. The five empty selected arena arrays imply initial
alignment, input pending budget with representable finite fuel, and
allocation room at depth zero (the bound there is 2^61). This is a
projection fact about the actual five empty fields, not a proof that the
entire production verify_pass initializer has been formally transported
into the common fixture.

`OrdinaryPlainQueries` derives the original normally emitted
option_payload and result_arg/result_type non-special results for a
nonnamed or zero-argument actual type row, using their actual arity and
return guards even when the named callback's result is unconstrained.
Fuel exhaustion may return no result. No returned option or result
query fact is assumed. In the explicit common read-only metadata
interface, `OrdinaryTableDomain` proves exact widened UInt32 row indices,
present shape/query/enum table reads and derives the sequence query
from the actual present metadata row. Its finite static table tree
induces the ordinary domain.

`OrdinaryRawTableDomain` proves original emitted read-only list
row/count and actual pool word lookup, with present raw rows, bounded
ordinal and no fallback lookup. Ordered raw type and label lists
establish actual element_count, element_type and element_label; the finite
raw metadata table tree then induces `OrdinaryDomain` without assumed
child query results or a returned descriptor.

These 24 named audits concern the actual emitted producer and its
explicit read-only metadata interface. The general production collector, source alias/type-shape/enum/sequence
classification to those common adapter rows, and arbitrary source
initialization linkage remain separate; the finite observed instances
are described below. No arbitrary special or
nominal metadata correctness, AIG valuation, linked SMT solver truth,
concrete source/runtime equivalence or complete item 7 is asserted.
The prior native fixture and controls are unchanged.

## Finite observed production metadata and initial arena projection

[ProductionOrdinaryReplay.md](ProductionOrdinaryReplay.md) defines the
scratch native source observer and the exact source and support locks.
[ProductionOrdinaryCapture.md](ProductionOrdinaryCapture.md) gives its
finite captured binary and decoded reference data. The production
source functions remain original; five reversible instrumentation
edits add read-only records at the actual original verify_pass initial
literal and actual returned ordinary parameter producer. The direct
selected function verification is a separately labeled invocation, not
an assertion of a complete module traversal.

The ObservedOrdinaryMetadata modules contain explicit Common adapter
tables derived from the captured actual source type rows, original
list/pool rows and actual source query responses, including original
resolve/base IDs, shape, ordinary argument-list evidence, enum/sequence
exclusion and actual ordered child type/label rows. The adapter-only
child and label lists are formed from the observed production element
queries, and the source original list/field order is checked. The
finite OrdinaryRawTableTree and OrdinaryDomain proofs use those
concrete data, not guessed source shapes. The source parameter and
typed let written type IDs retain their separate source row origins.
Six positive ordinary metadata fixtures cover unsigned scalar, alias,
named sibling, mixed nested named product and nested tuple. Case22 has
actual healthy Option, Bool and signed returned descriptors; its
concrete negative theorems exclude these types from the ordinary
domain, not from Vesper.

The fourteen genuine initial literal observations show empty selected
wire/kid/label/pending arrays. The concrete selected initial projection
room theorems retain arbitrary other Common state and distinguish finite
Lean evaluator fuel from the actual checker work fuel. The captured
actual parameter return rows provide finite native physical descriptor
and retained arena evidence (including the nested mixed 56-wire,
4-child-row cases). These observations and the 60 named concrete kernel
audits establish the finite production-source metadata to Common
adapter link and initial selected field projection. They do not prove
a full kernel replay of every observed production parameter return,
arbitrary metadata collection, global nominal/special semantics, AIG
valuation, linked SMT solver truth, concrete runtime equivalence or
complete item 7.

## Finite actual scalar entry preparation

`ActualScalarForward` derives the original emitted successful scalar fresh
loop result by induction on the remaining width, including the actual
ordered wire schedule and Context/cursor result. Its actual ordinary
unsigned forward branch retains the precise residual metadata queries
and original intern result. The eight actual scalar parameter returns
in cases 2, 3, 10 and 11 replay the recorded selected arena and Context
projection via the forward theorem and derive recursive physical
realization with conservative input room. Unrelated adapter fields are
explicit defaults, not whole original state equality.

[EntryProjectionReplay.md](EntryProjectionReplay.md) documents the exact
normally emitted selected original initial five arena field and ordered
parameter-entry projection. Removing the appended new declaration
ranges reconstructs the complete old Common emission byte-for-byte.
The two actual source case10 and case11 formal sequences use selected
recorded before/after metadata and nonerased branch observations. The
projected finite entry loop derives both ordered entry and frame local
pushes from actual emitted scalar returns and guard outcomes, without
assuming the returned descriptor. Its projected missing-row,
unsupported-shape and unknown-child refusal cases publish no local.
The last retains actual returned producer state. The projection uses
explicit metadata rows; it does not claim full original verify_pass
extraction, actual solver truth, arbitrary nominal/special metadata,
logical AIG valuation or concrete runtime equivalence. The 53 additional
named audits cover these finite scalar and projected entry results;
an entire nested observed parameter-return replay remains outside
this proof. The existing native source evidence is unchanged.

## Finite observed nested named and tuple parameter return

`OrdinaryNestedForward` composes the original ordinary-product dispatch
with both actual ordered five-fuel iteration cutpoints and the original
terminal block65 publication. Its actual recursive child equations use
the exact predecessor fuel. The original terminal `make_product` and
selected returned-state copy determine the parent descriptor and pending
restoration, rather than supplying the parent result as a premise.

`ObservedNested20` and `ObservedNested21` use the existing observed
Common type table and each actual source child type and label query.
For each captured case, three scalar producer proofs establish the
actual ordered 8-, 16- and 32-wire allocations; two product proofs
compose those smaller-fuel results at the proper ordered source
cutpoints. The internal intermediate states are constructed from the
actual source recurrence and metadata, not independently observed
native child states. The capture comparison is at the actual original
parameter return boundary: both roots are kind7,width2,at2 with
56 wires, cursor56, four child rows
`[(1,8,0),(1,16,8),(7,2,0),(1,32,24)]` and empty pending arrays.
The named outer root labels are `[22,24,27,28]`; the tuple outer root
labels are `[22,24,4294967295,4294967295]`. The exact boundary includes
the captured input count4096 and falsity8194, with unrelated adapter
fields still explicit defaults. A separate pure terminal equality
checks the recorded data; the whole recursive producer is not
definally reduced in one step. Both actual recursive descriptor
realizations and final stored alignment follow from the existing
bounded ordinary completeness theorem.

The 57 named audits check these finite cases and the general two-child
cutpoint. The existing captured raw/decoded data in
ProductionOrdinaryCapture.md identify the actual observed boundary.
The two checked-in finite observed modules retain all selected data,
actual query and producer equations and actual nested realization.
Their proof fuel200 is Lean evaluator fuel, not observed checker work
fuel. The corresponding root child calls have fuel182 and177;
the inner product child calls have fuel164 and159. This does not
establish arbitrary production nominal or special metadata, full
verify_pass, AIG/solver truth, semantic runtime values or complete
item 7. No new native run is required for this kernel replay.

## Finite ordinary selected entry inventory

The actual emitted selected parameter entry projection has a guarded
inverse for all three nonerased ordinary modes In, Inout and Sink.
The original Inout-only refined update query is required at its actual
residual fuel; the other modes take the original separate bypass.
An actual accepted projected step derives its actual returned
fresh_typed descriptor and producer state, healthy descriptor and exact
ordered entry/frame pushes. The actual accepted loop successor derives
the successful step and the next loop result at the original seven-fuel
decrement, not an assumed successful trace.

The independent `EntryRowsReady` condition uses the actual selected
row table, supported shape, mode/erased classification, precise
Inout query outcome and static OrdinaryDomain. It does not mention a
returned descriptor, state, step or execution schedule.
`entry_inventory_inverse` inducts over the finite remaining count,
inverting the actual selected loop return. The original actual
ordinary producer's inverse and growth theorems derive each
OrdinaryRun witness, its exact input/output state, preserved arena and
pending prefix, and conservative resource bound. The inventory retains
each source row, corresponding local descriptor and recursive ordinary
schema. Its count and per-index row identity are derived from the
actual selected source order; its descriptor names and physical
realizations remain valid in the actual final arena. The returned
entry/frame arrays are the original prefix followed by those ordered
locals, with the original reach retained. Final arena prefix growth and
StoredAligned are proved.

The source initial literal's actual selected five empty array fields
give initial stored alignment and aligned pending room for the
`entry_initial_inventory` corollary. It still requires a finite
representable selected row table, the independent static row guard at
the precise query fuel, accepted projected execution and conservative
input arena room. The sufficient bound uses
`rows.size * OrdinaryAllocBound 0`, i.e. 2^61 per row. Under empty
initial strict kid room below 2^64 this conservatively admits at most
seven parameters; it is not a compiler parameter limit or unrestricted
source-run completeness claim. The source evaluator fuel and resource
bounds are distinct from production checker work fuel.

These eleven named audits extend the previous concrete projected
entry controls without a new native run. They operate on the existing
normally emitted selected projection, not a full original verify_pass
extraction or general production metadata mapping; solver truth, AIG
valuation, arbitrary nominal/special semantics, concrete runtime
ownership and complete item 7 are not established.

## Ordinary structural allocation and selected entry capacity

The independently finite `OrdinaryStaticCost` metadata witness charges
each ordinary unsigned leaf its actual declared width in wire rows and
zero kid rows. Each ordinary product charges the ordered recursive
child costs plus its actual direct child count as kid rows. This is
a static source metadata tree, independent of returned Prover,
descriptor, evaluation fuel or actual source success. Every finite
OrdinaryDomain yields such a cost witness and every such witness
implies OrdinaryDomain, excluding special forms.

The actual accepted ordinary source producer's exact wire and kid
array growth is derived by strong finite-fuel induction on the genuine
source inverse trace and exact original terminal publication
equations. Its leaf width and actual terminal child count are derived,
not supplied as a result premise. Label row growth is equal to the
kid charge under the original aligned, representable input and exact
actual derived aligned output. These theorems derive physical final
capacity from the static source cost and actual accepted return.

`EntryRowsCostReady` strengthens the independent selected row metadata
condition with a per-row static structural cost. Existence of that
cost function follows from EntryRowsReady independently of execution.
The actual accepted projected entry inverse derives the same ordered
actual row/local/schema inventory, source OrdinaryRun witnesses,
retained reach, final prefix and alignment using the remaining finite
row cost sum at each step. It also derives exact total wire/kid
growth. The empty selected initializer corollary requires room for
the actual static sum instead of the earlier coarse per-parameter
depth bound: there is no artificial seven-row cap. Finite row
representability, actual projected guard metadata, healthy accepted
ordinary producer and representable pending/physical room remain
explicit. The arithmetic witness for one hundred 8-bit scalar charges
is 800 wire rows and zero kid rows; it is a capacity example, not a
claim of executing a hundred-parameter source fixture.

The captured nested named and tuple cases have independently
constructed source metadata trees of 56 wire rows and four kid rows.
Both costs imply exact original accepted producer growth using
the earlier actual captured return replay. The distinct source
label identity and ordered physical rows remain checked by the
earlier concrete proofs. These nineteen named audits introduce no
new native run. Arbitrary production collector/nominal or special-form
metadata, whole original verify_pass, AIG valuation, linked solver
truth and concrete source/runtime criterion remain outside this proof.

## Source locks

The projection uses the selected declarations from these current source files.
The explicit read-only AST and Context adapters are independent fixture
interfaces; matching source declarations do not imply the entire linked checker
is extracted.

| Path | Blob |
|---|---|
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |
| packages/vesper-ast/src/lib.ves | b24f4e8beccbee99e3bfaebefe87494698969822 |
| packages/vesper-ast/src/generators.ves | 03f4c107561db525f508dc47fab6816103708c6a |
| packages/vesper-ast/src/refined_values.ves | ad16687ab103ebe14a5b89e7b1f531be7608b549 |
| packages/vesper-check-diagnostics/src/source_contracts.ves | a99ec19764a78386f7e7873bdd01b7460d2ec433 |
| packages/vesper-sundance/src/terms.ves | 8eb32f8458b5b8628ffb0c13115de59a33daa8d8 |
| packages/vesper-sundance/src/refine.ves | de92306f314063fea8d3fd0ddb50a49c459ea939 |
| packages/vesper-sundance/src/word_proof.ves | e9680323a219be36458e138767885a87cd10f6cc |
| packages/vesper-sundance/src/bitvec.ves | 842a70e2903d9f88bc9e3c81e88f2cdae2370911 |
| packages/vesper-check-data/src/util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |

## Replay

Copy the Vesper block in `Replay.md` to a scratch `Native.ves` file,
preserving the source bytes. Use bootstrap-4 (executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`) and
Lean 4.37.1. Run the ordinary Vesper check and native build on this scratch
unit; the entry returns 42 if all fixture controls pass. Its SHA-256 is
`093db3421b970a4392c0acbc18b0971da637994b3437d5f71cea2043128a7921`. The fixtures cover explicit type and solver
responses, field guards and ordinary/special product construction. They are
not a full checker validation.

For the proof input retain the exact source prefix before `fn fixture_type(`
and append `fn main()->i32 {42}` followed by one LF. This only omits the
fixture harness, leaving the selected source definitions unchanged. Save
as `Common.ves` (SHA-256 `53a9551117f04530c73b23d21753fd4e20e0153b2aa13dff0204063c6b58cfd6`). Use the pinned
`vesper check Common.ves --json` and
`vesper emit Common.ves --emit lean`, writing the emitted text to
`CommonHooks.lean` (SHA-256 `6ff774be46b114d57a73852cb36751700863915ace29db3462eeaf68b836df17`).

To keep the Lean module memory bounded, partition the exact generated
namespace body into twelve consecutive units; preserve every source line,
including its LF. The body is the text immediately following the complete
line `namespace «Vesper»` (and its LF), ending immediately before the final
complete line `end «Vesper»`. The character counts below are Unicode
characters, not UTF-8 byte offsets. Each partition ends on a declaration
boundary, and a mutual block remains indivisible.

| Module | Body characters | Body SHA-256 |
|---|---:|---|
| CHChunk0 | 169710 | 93f3c9a18ce83a8942f9e2b85aedfd6f2b16bffe58fa05f695ddcb0f7f47de59 |
| CHChunk1 | 169950 | c3728b7bdc651d091ac2c4e3a98509142e0dbca18bd02ece83a48527f34a3f6e |
| CHChunk2 | 169815 | cfed36d296c5bb4156ef76ec335d7a16290696765ccbbad00218ff9abcf99411 |
| CHChunk3 | 169893 | b83be481a06f364da93a66da5a190800dc08c95f7f6a9e42c9152c0fcbe7611f |
| CHChunk4 | 167724 | 3692140e68b1f93572bc9dc1e2694ecebe10a900a45ace48fa26443ca85d72ad |
| CHChunk5 | 169989 | d0eae775574733dd41f8507d9e0e2212b3c54244cea1e387a6cace43a15ceedd |
| CHChunk6 | 169708 | c6f9819d3452c352f35c5f02487b6bfed692cbcaf2eabd78b78bca5ec02305d7 |
| CHChunk7 | 169678 | f622e692a4cd59a5c11831d586cba2fdaa63965b3fb95f44ecccb4dbc36bdc9a |
| CHChunk8 | 100448 | bff9a6fa4ef85c3ff05c54a18314e6deaca22f1306fa185cbd553da6389ddf1c |
| CHChunk9 | 169831 | 8d6771ca3e3ea1d3f4feaf265c9e8ecc16198e6207315d13d67bba2bdce06dde |
| CHChunk10 | 153904 | ec6d4532e8e45956a83f1e69b9ba50db4057bbfce47ecdf6012cb3c3969406b5 |
| CHChunk11 | 16590 | cc82745eca54ea8f243fed914bd121d11d476c2c66e6583a36cd5913b8fd48f5 |

For each partition, add its header consisting of `import «Std»` for
CHChunk0, otherwise `import CHChunk<i-1>`, then
`set_option linter.unusedVariables false`, then `namespace «Vesper»`
(each on its own line, LF). Append the exact body partition, then
`end «Vesper»` and LF. After the namespace line of CHChunk4 only,
insert the explicit proof-only existing-constructor witness
`instance : Nonempty FieldDecl := ⟨FieldDecl.FieldPlain⟩`, followed by LF.
No emitted routine body is altered. The original hash for that body is
checked before inserting this witness. Compile CHChunk0 through CHChunk11
in sequence with Lean `--trust=0 -DmaxRecDepth=32000`, writing each module's
olean. Define `CommonHooksSplit.lean` in scratch with the single line
`import CHChunk11` and LF, and compile it.

Construct the exact additional `EntryProjectionEmitted.lean` from the
normal emission per EntryProjectionReplay.md before compiling it.

Copy the adjacent Lean proof modules to that scratch directory (their
basenames are their module names), and compile in the following order, with
the scratch directory on `LEAN_PATH` and the same trust/depth settings.
The module `#print axioms` reports expose dependencies of each named proof.

- `EncoderComposition.lean`
- `ConstantFootprint.lean`
- `RecursiveFootprint.lean`
- `PredCommon.lean`
- `AssumePredCommon.lean`
- `ScalarCommon.lean`
- `CheckCommonSpec.lean`
- `CheckCommonSteps0.lean`
- `CheckCommonSteps1.lean`
- `CheckCommonSteps2.lean`
- `CheckCommonSteps3.lean`
- `CheckCommonSteps4.lean`
- `CheckCommonSteps5.lean`
- `CheckCommonSteps6.lean`
- `CheckCommonSteps7.lean`
- `CheckCommonJoin.lean`
- `FreshPublish.lean`
- `FieldScanCuts.lean`
- `FieldScanTrace.lean`
- `FieldScanTerminal.lean`
- `FieldNameModel.lean`
- `FreshFieldBind.lean`
- `FreshMulti.lean`
- `FreshOrdinaryLoop.lean`
- `FreshOrdinaryTerminal.lean`
- `BoxCheckPartSpec.lean`
- `BoxCheckPartSteps0.lean`
- `BoxCheckPartSteps1.lean`
- `BoxCheckPartSteps2.lean`
- `BoxCheckPartJoin.lean`
- `ResultCheckPartSpec.lean`
- `ResultCheckPartSteps0.lean`
- `ResultCheckPartSteps1.lean`
- `ResultCheckPartSteps2.lean`
- `ResultCheckPartSteps3.lean`
- `ResultCheckPartSteps4.lean`
- `ResultCheckPartSteps5.lean`
- `ResultCheckPartJoin.lean`
- `OptionCheckPartSpec.lean`
- `OptionCheckPartSteps0.lean`
- `OptionCheckPartSteps1.lean`
- `OptionCheckPartSteps2.lean`
- `OptionCheckPartSteps3.lean`
- `OptionCheckPartJoin.lean`
- `FieldKeepPartSpec.lean`
- `FieldKeepPartSteps0.lean`
- `FieldKeepPartSteps1.lean`
- `FieldKeepPartSteps2.lean`
- `FieldKeepPartSteps3.lean`
- `FieldKeepPartSteps4.lean`
- `FieldKeepPartSteps5.lean`
- `FieldKeepPartJoin.lean`
- `EnumIsPartSpec.lean`
- `EnumIsPartSteps0.lean`
- `EnumIsPartSteps1.lean`
- `EnumIsPartSteps2.lean`
- `EnumIsPartSteps3.lean`
- `EnumIsPartSteps4.lean`
- `EnumIsPartJoin.lean`
- `ResultAssumePartSpec.lean`
- `ResultAssumePartSteps0.lean`
- `ResultAssumePartSteps1.lean`
- `ResultAssumePartSteps2.lean`
- `ResultAssumePartSteps3.lean`
- `ResultAssumePartSteps4.lean`
- `ResultAssumePartSteps5.lean`
- `ResultAssumePartJoin.lean`
- `FieldAssumePartSpec.lean`
- `FieldAssumePartSteps0.lean`
- `FieldAssumePartSteps1.lean`
- `FieldAssumePartSteps2.lean`
- `FieldAssumePartSteps3.lean`
- `FieldAssumePartSteps4.lean`
- `FieldAssumePartSteps5.lean`
- `FieldAssumePartSteps6.lean`
- `FieldAssumePartSteps7.lean`
- `FieldAssumePartSteps8.lean`
- `FieldAssumePartSteps9.lean`
- `FieldAssumePartSteps10.lean`
- `FieldAssumePartSteps11.lean`
- `FieldAssumePartSteps12.lean`
- `FieldAssumePartSteps13.lean`
- `FieldAssumePartSteps14.lean`
- `FieldAssumePartSteps15.lean`
- `FieldAssumePartSteps16.lean`
- `FieldAssumePartSteps17.lean`
- `FieldAssumePartSteps18.lean`
- `FieldAssumePartSteps19.lean`
- `FieldAssumePartSteps20.lean`
- `FieldAssumePartSteps21.lean`
- `FieldAssumePartSteps22.lean`
- `FieldAssumePartSteps23.lean`
- `FieldAssumePartSteps24.lean`
- `FieldAssumePartJoin.lean`
- `FreshFamilyPartSpec.lean`
- `FreshFamilyPartSteps0.lean`
- `FreshFamilyPartSteps1.lean`
- `FreshFamilyPartSteps2.lean`
- `FreshFamilyPartSteps3.lean`
- `FreshFamilyPartSteps4.lean`
- `FreshFamilyPartSteps5.lean`
- `FreshFamilyPartSteps6.lean`
- `FreshFamilyPartSteps7.lean`
- `FreshFamilyPartSteps8.lean`
- `FreshFamilyPartSteps9.lean`
- `FreshFamilyPartSteps10.lean`
- `FreshFamilyPartSteps11.lean`
- `FreshFamilyPartSteps12.lean`
- `FreshFamilyPartSteps13.lean`
- `FreshFamilyPartSteps14.lean`
- `FreshFamilyPartSteps15.lean`
- `FreshFamilyPartSteps16.lean`
- `FreshFamilyPartSteps17.lean`
- `FreshFamilyPartJoin.lean`
- `ArenaBase.lean`
- `ArenaBind.lean`
- `ArenaMulti.lean`
- `ArenaFamilyPartSpec.lean`
- `ArenaFamilyPartSteps0.lean`
- `ArenaFamilyPartSteps1.lean`
- `ArenaFamilyPartSteps2.lean`
- `ArenaFamilyPartSteps3.lean`
- `ArenaFamilyPartSteps4.lean`
- `ArenaFamilyPartSteps5.lean`
- `ArenaFamilyPartSteps6.lean`
- `ArenaFamilyPartSteps7.lean`
- `ArenaFamilyPartSteps8.lean`
- `ArenaFamilyPartSteps9.lean`
- `ArenaFamilyPartSteps10.lean`
- `ArenaFamilyPartSteps11.lean`
- `ArenaFamilyPartSteps12.lean`
- `ArenaFamilyPartSteps13.lean`
- `ArenaFamilyPartSteps14.lean`
- `ArenaFamilyPartSteps15.lean`
- `ArenaFamilyPartSteps16.lean`
- `ArenaFamilyPartSteps17.lean`
- `ArenaFamilyPartJoin.lean`
- `ArenaRead.lean`
- `ArenaPack.lean`
- `ArenaJoint.lean`
- `PendingCore.lean`
- `PendingBind.lean`
- `PendingFamilyPartSpec.lean`
- `PendingFamilyPartSteps0.lean`
- `PendingFamilyPartSteps1.lean`
- `PendingFamilyPartSteps2.lean`
- `PendingFamilyPartSteps3.lean`
- `PendingFamilyPartSteps4.lean`
- `PendingFamilyPartSteps5.lean`
- `PendingFamilyPartSteps6.lean`
- `PendingFamilyPartSteps7.lean`
- `PendingFamilyPartSteps8.lean`
- `PendingFamilyPartSteps9.lean`
- `PendingFamilyPartSteps10.lean`
- `PendingFamilyPartSteps11.lean`
- `PendingFamilyPartSteps12.lean`
- `PendingFamilyPartSteps13.lean`
- `PendingFamilyPartSteps14.lean`
- `PendingFamilyPartSteps15.lean`
- `PendingFamilyPartSteps16.lean`
- `PendingFamilyPartSteps17.lean`
- `PendingFamilyPartJoin.lean`
- `PendingJoin.lean`
- `RealFreshLoop.lean`
- `RealFreshGuard.lean`
- `RealFreshSuccess.lean`
- `OrdinaryDescriptorDispatch.lean`
- `OrdinaryDescriptorModel.lean`
- `OrdinaryDescriptorRun.lean`
- `OrdinaryDescriptorSound.lean`
- `OrdinaryDescriptorIndex.lean`
- `OrdinaryDescriptorOrigin.lean`
- `OrdinaryInverseCuts.lean`
- `OrdinaryInverseTrace.lean`
- `OrdinaryInverseScalar.lean`
- `OrdinaryInversePublish.lean`
- `OrdinaryInversePrefix.lean`
- `OrdinaryInverseBranch.lean`
- `OrdinaryInverseDomain.lean`
- `OrdinaryInverseComplete.lean`
- `OrdinaryGrowthTrace.lean`
- `OrdinaryGrowthComplete.lean`
- `OrdinaryPlainQueries.lean`
- `OrdinaryTableDomain.lean`
- `OrdinaryRawTableDomain.lean`
- `ObservedOrdinaryMetadata2.lean`
- `ObservedOrdinaryMetadata3.lean`
- `ObservedOrdinaryMetadata10.lean`
- `ObservedOrdinaryMetadata11.lean`
- `ObservedOrdinaryMetadata20.lean`
- `ObservedOrdinaryMetadata21.lean`
- `ObservedOrdinaryMetadata22.lean`
- `ObservedOrdinaryMetadata22Negative.lean`

- `ActualScalarForward.lean`
- `ActualScalarObserved10.lean`
- `ActualScalarObserved11.lean`
- `ActualScalarObserved3.lean`
- `ActualScalarObserved2.lean`
- `EntryProjectionEmitted.lean`
- `EntryProjectionCuts.lean`
- `EntryProjectionObserved.lean`
- `EntryProjectionRefusal.lean`

- `OrdinaryNestedForward.lean`
- `ObservedNested20.lean`
- `ObservedNested21.lean`

- `EntryGeneralInverse.lean`
- `EntryGeneralInventory.lean`

- `OrdinaryStructuralCost.lean`
- `EntryStructuralCost.lean`
- `OrdinaryStructuralCostControls.lean`

The proof set is standalone, imports no other Chapter 1 proof branch, and
does not change the manuscript acceptance gate.
