# Canonical projection admission and ordered mode replay (Chapter 1 item 7)

Refs #7802. This replay closes a **conditional arbitrary-length projection
permutation premise** using actual emitted production loops, and proves
the actual mode publication and mapped-path scans over arbitrary
bounded rows. It extends the concrete public checked-source / IR
evidence in #12467. It does not import that queued PR or change the
production compiler, CI, or manuscript gate.

## Source lock and adapter boundary

Base main `3992a8b5a015c95759ac22b2f95da9dfec8a0957`. Actual source blobs:

| File | Git blob |
| --- | --- |
| `packages/vesper-check-diagnostics/src/projections.ves` | `adc73ca1bf06af512080977864bcf2743769aa68` |
| `packages/vesper-check-lower-input/src/ircheck.ves` | `5714180db6f0d4bd123d20d028d6fdc48f748b4f` |
| `packages/vesper-check-core-typing/src/exprs.ves` | `500472e2f206bc023474cddb6279a924225f51a8` |
| `packages/vesper-ast/src/lib.ves` | `f8d1eb63c58bcd933940d3159e73c6b4afa8a43a` |
| `packages/vesper-std/arena/src/lib.ves` | `5a7d952bc061573d8aef44981b3ff7a493b9f546` |
| `packages/vesper-check-data/src/util.ves` | `f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25` |
| `packages/vesper-place-ir/src/lib.ves` | `2dfd7966f04bdb8c96cf72cea35e07a09c0e3814` |
| `packages/vesper-place-ir/src/codes.ves` | `03af8da6cb8447d87e71614c7be5ad04132e18d9` |
| `packages/vesper-check-data/src/types.ves` | `b3222345e83dff5ccdb1f3143fa49781048576cd` |

The replay retains the production function bodies of
`projections_of`, `projected_at`, `proj_param`, `path_count`,
`path_at`, `path_pass`, `declared_path`, `field_root`,
`direct_argument`, `argument_projection`, `argument_matches`,
`first_mode`, `multiple_projections`, `projected_read` and
`read_modes`. It also retains the relevant source record fields,
list/arena accessors, core typing row readers and lowered Program
row readers. The supplied AST, Ck and L are reduced records containing
only accessed fields. The canonical-name adapter substitutes
the supplied result of `name_text(...).as_bytes()` and
`Names.intern(...)` with the canonical checker symbol; its
identity `intern` is not a theorem about the real spelling interner.
The direct-unqualified `callee_fn` adapter follows the real lookup
branch. We require supplied well-formed finite list tables, valid source
name resolution/canonical symbol agreement, admitted unqualified
call/parameter rows and nonwrapping indexing. No full parser, world
collection, name interning, lexical binding, arbitrary call resolution,
or actual compiler root-alias provenance is claimed.

Names and lowered numeric paths in the fixture are supplied canonical
rows, not a capture of the opaque public compiler packed stream. Source
spans match the real #12467 public copy control; a deliberately
nonidentity symbol map tests the actual `projected_read` comparisons.
`projected_read` itself checks a matching span/Read/pass/count and
ordered path names, not root identity: case21 changes the lowered root
without changing the observed mode result. The source binder-to-root
relation must come from the upstream lowering (`argument_with` /
`place` / aliasing), independently observed for concrete controls in
#12467. This premise is not removed.

`argument_matches` also assumes declarations are already separately
admitted: case23 has duplicate declared first/first and one unrelated
written path, and the actual inner loop accepts. The distinctness
premise is therefore essential. `projections_sound` independently
rejects overlapping declarations. This replay does not change that
checker rule.

## Kernel results

Official bootstrap-vesper-4 executable SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
(release source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`,
Linux archive SHA256
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`).
Official Lean 4.37.1 release commit
`6be762c4573d467cf3159beda61a8e74cc269a36`, archive SHA256
`dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`.

Exact final replay source SHA256
`9dd9df7874eeb2ede2697aa21f841420827c67faee3651d73c82494f657d52e6`
(47,892 bytes); actual **normal** emitted Lean module SHA256
`890df18aac64f065504cdb52496d044e5725ee86bdf0a922f4212e08bf02ae10`.
The actual module imported successfully unchanged. All final proofs tested
on that exact emission using `--trust=0`; the original 51 baseline statements
and six selected mutation statements audited only standard
`propext, Classical.choice, Quot.sound`, no sorry or admissions. The additive
replay rechecked the 51 baseline statements and adds 26 kernel/audit
statements, for 77 baseline statements at the second head; the complete enumeration extension added another 22 audited kernel statements (99 total). The declaration producer extension adds 28 distinct kernel statements (127 total); the direct binding extension adds 33 distinct statements (160 total). See below.
No hosted CI run claimed.

- **28 concrete actual emitted observation equations** with independent
  complete state vectors. All actual source fixtures pass `check --json []`,
  evaluator 42 and Linux native build / exit 42. Not a JIT claim.
- **13 symbolic theorems in PermutationProof:** arbitrary component scan
  with exact early-exit fuel and state continuity; per-written-branch
  mode/length/symbol comparison and hit accumulation; outer declaration
  guards, actual outer scan; exact computed total replay of
  `argument_matches$fuel`. The latter's accepted result under actual
  branch-word count equality and nonwrap, plus `declRows.Nodup`, entails
  `List.Perm` of the canonical (mode, path) rows. Declaration path
  distinctness is a stronger source admission premise satisfying this
  logical Nodup requirement. No arbitrary parser/Names theorem.
- **3 symbolic ModeAppendProof statements:** actual read_modes
  emitted blocks50/52→54 append one row keyed by operand offset with
  first = previous pass-vector size, and append precisely declaration
  pass words in canonical order for any bounded count. The theorem
  describes the continuation at block54; it assumes the preceding
  actual argument/Read selection permitted arrival at block50.
- **7 symbolic ReadPathProof statements:** actual declared_path loop
  publishes indexed declared symbols in order, mapped component scan
  matches every canonical symbol via nmap against the lowered path with
  exact success/refusal continuation fuel, and the actual per-candidate
  projected_read gate rejects a duplicate found offset, wrong uniform
  pass, or wrong path count; if those gates pass it enters the path
  scan with the exact count. These are real arbitrary-length component
  and per-candidate guard results. The additive replay below proves the
  full arbitrary projected_read traversal. Neither packed wire
  serialization/decoder nor general source-to-model PCG/root/version/physical
  representation correspondence is inferred.

The standalone result is not the complete Chapter 1 criterion.
It supplies the actual arbitrary admitted argument permutation and
ordered mode publication needed for subsequent source-to-model
composition. #12452 and #12467 concern root/place mapping, #12463
version stability, and #12464 occurrence representation; not dependencies
of these proofs.

## Additive arbitrary projected-Read and selected argument composition

The exact unchanged replay and normal emission above now have six
additional Lean modules (26 audited statements). They establish:

- **AllBranches (5):** declared symbol count and actual declared-path
  subcall replay at sufficient fuel; exact arbitrary branch-array scan
  using the emitted blocks24–42, including empty, length-mismatched and
  symbol-mismatched paths. The logical all-branches condition gives
  every path's nonempty/equal-width shape and mapped name equality in
  declaration order, not merely a successful first path.
- **OuterScan (6):** actual outer instruction selection and traversal
  blocks1–12, 26, 43–44, computed replay cost, and the full actual
  projected_read function. The independent singleton-match model
  returns the operand offset iff precisely one matching Read opcode
  and source start/end exists and its uniform pass, count and every
  path agree; otherwise it returns the sentinel. Finite word bounds
  and sufficient declaration subcall fuel are explicit. The singleton
  corollary additionally requires all scanned instruction offsets not to equal the
  absent sentinel: an invalid sentinel offset cannot be treated as
  proof of unique identity.
- **SelectedMode (5):** actual first_mode (duplicate offset search) and
  actual read_modes block43 chooses the checker expression reached
  through actual_arg, executes the verified projected-read scan, checks
  for previous operand offset, rejects failures, or executes block50
  and the existing ordered append proof to block54. The logical
  no-duplicate interpretation requires every prior recorded first
  field to differ from the sentinel. This is an explicit array/
  representation premise, not an assertion about arbitrary malformed
  input.
- **Classify (4):** actual read_modes block27 classification for every
  mode; any non-In/non-Inout value refuses, and homogeneous flags skip
  publication while both flags enter block43. Block21 dispatches on the
  actual argument_projection subcall result; the result is an explicit
  premise rather than an assumption that every source expression
  selects a declaration.
- **ProjectedAt (2):** actual arbitrary declaration-span lookup.
- **Composition (4):** full projected_read singleton theorem at
  sufficient fuel, count/offset and ordered mode stream, and actual
  block21 → block25 → block43 → block54 composed for an actual selected
  projection and both classified modes. The resulting row's first
  offset is the previous pass vector length encoded as u64 and exactly
  path_count mode bytes are appended in declaration order; an
  interpretation as a nonwrapping packed offset requires the existing
  word/representation premise.

At the second head these theorems did not prove the entire read_modes
outer call and argument enumeration: block21's actual argument_projection
return value and the incoming modes were premises. The final extension
below discharges that particular selection/iteration premise. The exact selected argument
path begins with that real result, not a guessed mode stream. The full
arbitrary callee resolution/parser/root identity, global packed wire
encoding/decoder, stable version and physical representation remain
separate. The adapter and counterexamples above remain unchanged.

Additive verification: same source SHA and **normal** emitted Lean
SHA; all 28 original independent state cases checker JSON[], evaluator
42 and Linux native exit42. The unchanged 51 original baseline and 26
new baseline kernel statements replayed at Lean 4.37.1 `--trust=0`, with
77 axiom reports, no warning/error or `sorryAx` in the logs. Eight
affected actual single-hunk mutations 9, 11, 13, 14, 15, 17, 18, 19
were independently rechecked, rebuilt and rerun; evaluator/native
both returned respectively 115, 117, 100, 118, 112, 120, 100, 100.
The other twelve source mutations and three mutated Lean emission
pairs below refer to the original exact-source validation, not a new
rerun. No CI or production code change.

## Complete arbitrary canonical source mode enumeration

The complete enumeration extension retains the same exact 47,892-byte Vesper source
and the same normal emitted Lean module, and adds five modules (22
kernel/audit statements):

- **ArgumentProjection (3):** actual direct unqualified canonical
  callee resolution via fn_index (zero entry means unresolved; otherwise
  entry minus one), actual declaration-span selection and count check,
  and complete arbitrary argument_projection replay for any finite
  supplied rows. The independent model exactly rejects non-name or
  shadowed callee, absent function, effectful signature, wrong signature
  arity or index, unprojected formal, explicit pass mismatch, missing
  formal span, or mismatched declared path count. The implicit argument
  does not require an explicit pass equality. This only uses the
  adapter's direct canonical name mapping; no claim about arbitrary
  qualified/generic/dynamic resolution or lexical source binding.
- **ModeStep (2):** explicit monotone sufficient-fuel premise and
  actual read_modes block20 transition, using the proved actual
  argument_projection result rather than assuming the parameter.
  Ordinary or absent projected selection skips, invalid selected
  modes refuse, homogeneous flags skip, and actual accepted mixed Read
  selection publishes one typed row and advances or refuses on invalid
  or duplicate offset. The model does not confuse lack of a projection
  in this producer with source checker validity.
- **ModeFold (6):** arbitrary actual nested argument and expression
  iteration loops, actual non-Call skip, call arity bound, argument
  index advance, source expression index advance, and the actual
  block11 initialization. Fuel costs reflect each emitted continuation;
  sufficient fuel is a conservative explicit condition for real
  subcalls and every reached prefix state.
- **ReadModesComplete (5):** actual multiple_projections finite
  traversal, skipped lowering refusal, no-multiple empty output, and
  the actual public read_modes function. The nontrivial case takes the
  actual emitted projections_of subcall returning `(proj, ck')` at
  the computed parent fuel as an explicit premise (not an arbitrary
  supplied result without a real subcall). The resulting `proj.valid`
  gate refuses or traverses the updated checker rows. The theorem is
  conditional on this declaration producer, not a proof of arbitrary
  parser or full projections_of extraction.
- **ModeStream (6):** independent ordered list of all selected mixed
  argument entries from the finite source-expression index list and
  each actual call's argument-index list. Each entry's operand is the
  read-selection model and its mode words are the declared path passes.
  For every successful actual emitted read_modes call under the
  stated premises, the returned `reads` and `passes` are exactly the
  independently flattened entries and their cumulative prior-prefix
  offset rows, starting from zero. The actual compiler outer and inner
  loops are not replaced by an unproved source-order assumption.

The complete enumeration theorem `read_modes_complete_stream` proves
the complete canonical enumeration and ordered publication conditional
on the actual declaration result, canonical resolved typed rows, exact
fuel, and finite word/accessor bounds. Its readiness predicate is
defined recursively over reached prefix states; it supplies sufficient
arithmetic fuel for subcalls, not their semantic result. The prior
argument_projection premise is now derived by the real emitted
argument_projection theorem. A source expression index must also fit
u32 to interpret the model's actual n32 conversion as identity. Offsets
are actual u64 conversions; interpretation as nonwrapping offsets and
the previous-mode duplicate-refusal guarantee require the existing
representation/sentinel bounds. The emitted helper's span/path
comparison is **not** root identity (case21); the actual upstream
root/alias/version/physical heap/source-to-PCG mapping and packed wire
encoding/decoder still need independent evidence. This is not a proof
of the full Chapter 1 criterion.

Complete enumeration replay validation on the exact unchanged source: JSON checker [],
28 complete independent runtime states, evaluator42 and Linux native
exit42. Fresh normal emission SHA unchanged; all previous 77 and new 22
kernel statements replayed (99 total). Every axiom report was checked:
only subsets of `propext, Classical.choice, Quot.sound`, no errors,
warnings or `sorryAx`. Eight affected previous actual source mutants
9/11/13/14/15/17/18/19 again checked []/built and produced changed
evaluator and native results 115/117/100/118/112/120/100/100. Three new
actual source mutations (each single occurrence, unchanged fixture and
oracle) independently check [], build, and change both outcomes:

| Mutation | Exact old → new fragment | Evaluator and native exit |
| --- | --- | --- |
| Argument selection shadow | `if callee.kind != E_NAME || ex_site(in ck, ex.x) != NONE64 {` → `if callee.kind != E_NAME {` | 107 |
| Argument selection arity | `if sig.effect != NONE32 || sig.param_count != ex.n || i >= widen_u64(sig.param_count) {` → `if sig.effect != NONE32 || i >= widen_u64(sig.param_count) {` | 109 |
| Actual call traversal | Exact block below | 100 |

Old:
```vesper
if call.kind != E_CALL {
            continue;
        }
        for i in 0..w(call.n) {
```
New:
```vesper
if call.kind == E_CALL {
            continue;
        }
        for i in 0..w(call.n) {
```

These three mutations are runtime/evaluator evidence, not separate
mutated kernel emission audits. The original three kernel mutant
pairs and other prior mutation controls below remain historical
exact-source evidence. No hosted CI or compiler production change.

## Actual full declaration producer and validation linked to read_modes

The declaration extension discharges the previous arbitrary declaration
generation subcall premise. It adds five exact checked Lean modules
(28 distinct kernel/audit statements) without changing the source
or the normal Lean emission. At that head the remaining direct-argument binding
premise was explicit: for each visited AST argument with written
projections, the actual emitted `direct_argument$fuel` subcall must
return the given direct row at sufficient fuel. The direct binding extension below derives that actual returned-row
premise for the reduced canonical checker adapter. Neither extension
proves the full lexical root/alias/name resolver or concrete IR slot
identity.

- **DeclGeneration (5):** actual `projections_of` blocks1–27, nested
  arbitrary parameter/path/component loops; actual zero-count skip,
  mode count mismatch refusal with prefix rows retained, default formal
  pass when the written mode list is empty, explicit mode byte from
  the supplied mode list otherwise, ordered canonical symbols, and
  exact param/path prefix offsets. The emitted name adapter leaves
  checker state unchanged; it does not prove the real spelling interner.
- **DeclValidation (6):** full actual argument validation blocks28–44.
  Ordinary arguments with no written projections skip. The actual
  direct_argument subcall result is an input equality premise at each
  visited projected argument; a missing place or nonexplicit marker
  invalidates and clears accumulated mismatches, and returns. Otherwise
  the already proved actual argument_projection and complete
  argument_matches execute at sufficient fuel, including absent or
  wrong branch-word count refusal. A mismatch invalidates and appends
  that exact place; valid matches continue. Declaration storage is
  preserved. All actual prefix-state and finite fuel requirements
  are explicit in `validationReady`.
- **DeclProducerComposition (5):** actual `projections_of$fuel`
  equals the complete model under the direct-row premise. It supplies
  the exact emitted declaration producer result required by
  `read_modes_complete_stream`. The resulting
  `read_modes_from_producer` theorem composes the actual full
  declaration and argument-validation traversal with the actual
  complete source mode enumeration at compatible sufficient fuel.
  Separate logical pairwise nonoverlap implies distinct mode/path
  rows, not a theorem of the entire projections_sound checker.
- **DeclEncoding (6):** independently enumerated AST parameter entries
  and per-parameter branches in source list order; exact flattened
  canonical symbol lists, path records (symbol prefix count, length,
  declared mode) and formal parameter records (span, path prefix count,
  count). Successful complete producer preserves these exact list
  encodings despite subsequent argument validation.
- **DeclValidity (6):** actual producer validity establishes that
  every reached AST argument validates, with no recovery to valid
  after mismatch/refusal; a successful selected argument with written
  branches satisfies the earlier actual branch permutation theorem
  under the separate nonoverlap and nonwrapping count premise. This
  is distinct from mere declaration generation: case23 permits
  duplicate declaration rows and still requires the separate actual
  projections_sound overlap guard.

For the actual `read_modes_from_producer` composition, the given
direct rows occur in the premises as equalities to the real
`direct_argument$fuel` subcalls at every relevant visited argument,
not as an unconstrained guessed result. The actual parser, lexical
root/alias identity, arbitrary direct_argument resolver proof, real
interner, full projections_sound, packed wire encoding/decoder,
version stability and physical ownership correspondence remain
external. UInt32/UInt8 conversion wrap semantics are retained; source
identity and nonwrapping offsets/mode words require the admitted
typed-row and representation bounds. No proof of the complete Chapter
1 criterion is claimed.

Final validation: all 99 previous distinct baseline kernel statements
rechecked against a fresh byte-identical normal emitted module plus
28 distinct new statements (127 total). Every axiom report checked
only standard subsets of `propext, Classical.choice, Quot.sound`;
no warnings, errors or sorry. The old Permutation module and the
existing AllBranches module both define a private theorem-side helper
named branchPath. For the new composition only, the exact existing
Permutation proof is imported via a reproducible namespace-only
scratch copy (below). All 13 statements of this copy also replayed,
not counted anew. No original proof is edited. The same 28 complete
independent runtime cases pass checker JSON[], evaluator 42, Linux
native exit42. Four new exact single-hunk actual source mutations
check clean, build and distinguish both evaluator and native results:

| Mutation | Evaluator and native exit |
| --- | --- |
| Ignore declaration mode count mismatch | 124 |
| Invert default/explicit declaration mode selection | 100 |
| Shift first projected path offset by one | 100 |
| Keep validity after argument branch mismatch | 102 |

Exact old → new fragments (each occurs once):

```vesper
if modes != 0 && modes != count {
```
→
```vesper
if false {
```

```vesper
let pass = if modes == 0 {
                p.pass
```
→
```vesper
let pass = if modes != 0 {
                p.pass
```

```vesper
first: paths.len(),
            count,
```
→
```vesper
first: paths.len() +% 1,
            count,
```

```vesper
if !argument_matches(inout ck, in a, in proj, arg, pi) {
                proj.valid = false;
```
→
```vesper
if !argument_matches(inout ck, in a, in proj, arg, pi) {
                proj.valid = true;
```

These four mutations are new actual runtime/evaluator checks, not
mutated kernel emission audits. Earlier source mutations and mutated
Lean pairs refer to prior runs with the same source bytes; they were
not re-executed in this final extension. No hosted CI or production
compiler change. All nine production source blob locks rechecked
against current main and unchanged.

## Actual direct_argument and field_root binding producer

The direct binding extension discharges the remaining previous actual
direct_argument returned-row subcall premise for the reduced canonical
checker adapter. Six additional modules (33 distinct audited kernel
statements) use the exact same source/normal emission:

- **FieldRoot (4):** actual `field_root$fuel` finite parent walk,
  including index bounds, resolved unqualified E_NAME with present
  site, E_FIELD parent continuation, other expression refusal, and
  bounded cycle/exhaustion refusal. A successful root result has a
  checked inductive chain of field-name words in leaf-to-root order,
  ending at a present named root row of the supplied checker table.
  This is not a proof the field words have their actual types or that
  the corresponding lowered IR root slot is that root.
- **DirectGate (2):** actual short-circuit guard chain: prior found
  expression, explicit marker, pass mismatch, actual field_root result,
  callee kind or qualification, and shadowed callee; then actual
  resolved callee index, signature effect/arity and formal pass
  refusal. All emitted branches and successful continuation are
  represented, including the distinction between the returned argument
  expression id and its resolved field root.
- **DirectLoops (5):** actual complete nested expression/argument
  traversal, candidate call containment and exact actual argument
  span match, skip/accept/refuse, and final result at sufficient
  computed fuel. It returns the actual (argument expression, call
  expression, argument position), not a root slot.
- **DirectComposition (5):** derive the actual direct_argument
  subcall result for every projected AST argument from the verified
  binding model, with conservative bounded subcall fuel readiness.
  Theorems `projections_of_from_binding` and
  `read_modes_from_direct_binding` compose the actual whole
  declaration producer, direct binding, argument validation and
  canonical mode publication. The previous real direct_argument
  returned-row equality is now derived, not an external premise.
- **DirectCandidate (8):** a successful non-sentinel binding has an
  actual candidate call and argument from the supplied finite typed
  checker rows, exact source spans, explicit/pass/formal guard success,
  and the verified root field-chain witness.
- **DirectUnique (9):** under the explicit checker expression-count
  bound excluding the u32 absent sentinel, an accepted non-sentinel
  actual direct_argument result has **exactly one** matching candidate
  among an independent flattened list of enclosing call and matching
  argument spans. The root field-chain and successful candidate hold
  together with that uniqueness. No claim about malformed source
  identity outside the admitted word/canonical-row domain.

The final composed producer theorem `read_modes_from_direct_binding`
requires admitted canonical AST/type/name/IR rows, finite fuel and
word/offset bounds, but no externally supplied direct_argument return.
The field_root model follows only supplied checker field rows and
their already-resolved site; it does not prove `field_path` type
resolution, source parser/interner/lexical binding, or actual lowerer
slot/root/alias/version/physical representation correspondence. An
implicit ordinary argument selected by read_modes does not necessarily
go through the explicit direct_argument guard. The actual
`projections_sound` type/overlap/shared-use/forwarding checker remains
separate (case23 demonstrates why separate nonoverlap is needed).
The packed wire, ownership proof model and full Chapter 1 criterion
are not inferred from this producer.

Final direct binding validation: fresh unchanged exact normal emitted
Lean SHA, all 127 prior baseline statements and 33 new statements
kernel-checked (160 distinct baseline statements). Every audit report
verified standard subset of `propext, Classical.choice, Quot.sound`.
No warning/error/sorry. Prior 13 namespace-copy statements also replayed
but not counted twice. Exact unchanged original 28 state controls
checker JSON[], evaluator42/native42; all nine current main source
blob locks unchanged.

A separate supplemental runtime probe (`CanonicalProjectionRootProbe.md`)
does not modify the original fixture or its hash. It appends exact
probe source to the original after renaming its main, resulting SHA256
`b2d31c6900409ab9f3d6ba25b9358fc0cfd743d97a8cb3d69fa6f92a6683f524`.
It checks nested field walk; absent-site, out-of-bounds parent, self-cycle,
qualified name, nonfield, mutual-cycle and out-of-range refusal; then
a nested direct argument where the selected expression is 0, while the
root is 4, call is 2 and position is 0. The ten checks execute on the
actual retained helper code (canonical checker adapter), not the
abstract model. Actual checker JSON[], evaluator42/native42.

Three new genuine single-hunk mutations applied separately to that
supplemental source all check [], build and change evaluator/native
observations, without changing the oracle:

| Mutation | Evaluator and native exit |
| --- | --- |
| Remove actual field_root site guard | 102 |
| Skip actual field_root nonfield rejection | 106 |
| Return the resolved root instead of the actual argument expression | 110 |

Old → new fragments:

```vesper
if ex.kind == E_NAME && ex.y == 0 && ex_site(in ck, at) != NONE64 {
```
→
```vesper
if ex.kind == E_NAME && ex.y == 0 {
```

```vesper
if ex.kind != E_FIELD {
            return NONE32;
        }
        at = ex.x;
```
→
```vesper
at = ex.x;
```

```vesper
found = arg.expr;
```
→
```vesper
found = field_root(in ck, arg.expr);
```

Five original direct_argument source mutations 4/5/6/7/8 were also
rechecked, rebuilt and rerun on the original unchanged oracle;
both evaluator/native returned 111/106/108/107/109. Other prior
source mutations and mutated kernel emission pairs are historical
same-source evidence, not rerun in this extension. No CI or production
code change.

## Independent complete fixture cases

| Case | Expected discriminator |
| --- | --- |
| 0 | written permutation (reordered caller branches) |
| 1 | written permutation (declared order) |
| 2 | wrong branch mode |
| 3 | duplicate written branch |
| 4 | missing written branch |
| 5 | shorter written prefix |
| 6 | implicit marker used with explicit branches |
| 7 | shadowed direct callee |
| 8 | unresolved source root |
| 9 | signature arity mismatch |
| 10 | formal parameter span mismatch |
| 11 | ambiguous direct source argument |
| 12 | wrong Read span start |
| 13 | reordered lowered paths |
| 14 | bad nonidentity nmap |
| 15 | duplicate matching Read |
| 16 | wrong uniform Read pass |
| 17 | wrong Read count |
| 18 | wrong instruction opcode |
| 19 | skipped lowered program |
| 20 | homogeneous permissions (no mixed row) |
| 21 | root substitution (same mode result: root openness) |
| 22 | declared Sink mode |
| 23 | duplicate declaration with unrelated written path (outside distinctness hypothesis) |
| 24 | malformed formal mode count |
| 25 | empty declared path |
| 26 | implicit whole-place argument |
| 27 | longer written path with exact declared prefix |

Cases21 and23 are deliberate limiting counterexamples, not safety rule
changes. The 28th case distinguishes a formerly surviving length-check
mutant: a longer written path with exact declared prefix must reject.

## Actual source mutations

Each is a single exact substitution in the source A selection, with
the B oracle unchanged. All 20 final mutants separately checked clean,
built natively, and produced the listed changed evaluator and native
result (not compiler refusals). A source mutation only establishes a
changed concrete observation. Exactly three independently normal-emitted
and imported mutations also prove their complete altered result and
inequality to the original baseline (two theorem audits each); the
remaining 17 are native/evaluator only.

| ID | Mutation | Actual evaluator and native exit |
| --- | --- | --- |
| 0 | allow_missing_hit | 102 |
| 1 | ignore_written_mode | 102 |
| 2 | ignore_path_length | 127 |
| 3 | invert_symbol_match | 100 |
| 4 | ignore_direct_uniqueness | 111 |
| 5 | ignore_direct_explicit | 106 |
| 6 | ignore_resolved_root | 108 |
| 7 | ignore_callee_shadow | 107 |
| 8 | ignore_direct_arity | 109 |
| 9 | ignore_ir_uniqueness | 115 |
| 10 | ignore_ir_pass | 116 |
| 11 | ignore_ir_count | 117 |
| 12 | ignore_empty_path | 125 |
| 13 | invert_ir_name_map | 100 |
| 14 | ignore_read_op | 118 |
| 15 | ignore_read_start | 112 |
| 16 | ignore_skipped | 119 |
| 17 | allow_uniform_as_mixed | 120 |
| 18 | reverse_passes | 100 |
| 19 | offset_plus_one | 100 |

For exact reproduction the following old → new strings occur once in
the final replay:
### Mutation 0: allow_missing_hit

Old:
```vesper
if hits != 1 {
```
New (empty block means remove):
```vesper
if hits > 1 {
```

### Mutation 1: ignore_written_mode

Old:
```vesper
if mode != widen_u32(declared.pass) || list_len(in a, path) != declared.len {
```
New (empty block means remove):
```vesper
if list_len(in a, path) != declared.len {
```

### Mutation 2: ignore_path_length

Old:
```vesper
if mode != widen_u32(declared.pass) || list_len(in a, path) != declared.len {
```
New (empty block means remove):
```vesper
if mode != widen_u32(declared.pass) {
```

### Mutation 3: invert_symbol_match

Old:
```vesper
if sym != u32_at(in proj.syms, declared.at +% n) {
```
New (empty block means remove):
```vesper
if sym == u32_at(in proj.syms, declared.at +% n) {
```

### Mutation 4: ignore_direct_uniqueness

Old:
```vesper
if found != NONE32
                || !arg.explicit
```
New (empty block means remove):
```vesper
if !arg.explicit
```

### Mutation 5: ignore_direct_explicit

Old:
```vesper
if found != NONE32
                || !arg.explicit
```
New (empty block means remove):
```vesper
if found != NONE32
```

### Mutation 6: ignore_resolved_root

Old:
```vesper
                || field_root(in ck, arg.expr) == NONE32

```
New (empty block means remove):
```vesper

```

### Mutation 7: ignore_callee_shadow

Old:
```vesper

                || ex_site(in ck, ex.x) != NONE64
```
New (empty block means remove):
```vesper

```

### Mutation 8: ignore_direct_arity

Old:
```vesper
                || sig.param_count != ex.n
                || ck.param
```
New (empty block means remove):
```vesper
                || ck.param
```

### Mutation 9: ignore_ir_uniqueness

Old:
```vesper
if found != NONE64
            || p.op(add(inst.a, READ_PASS))
```
New (empty block means remove):
```vesper
if p.op(add(inst.a, READ_PASS))
```

### Mutation 10: ignore_ir_pass

Old:
```vesper
            || p.op(add(inst.a, READ_PASS)) != widen_u64(TyPass::Inout)

```
New (empty block means remove):
```vesper

```

### Mutation 11: ignore_ir_count

Old:
```vesper
            || p.op(add(inst.a, READ_COUNT)) != count

```
New (empty block means remove):
```vesper

```

### Mutation 12: ignore_empty_path

Old:
```vesper
if names.is_empty() || p.path(path).n != names.len() {
```
New (empty block means remove):
```vesper
if p.path(path).n != names.len() {
```

### Mutation 13: invert_ir_name_map

Old:
```vesper
if nmap.try_get(symbol) != Option::Some(p.path_name(path, k)) {
```
New (empty block means remove):
```vesper
if nmap.try_get(symbol) == Option::Some(p.path_name(path, k)) {
```

### Mutation 14: ignore_read_op

Old:
```vesper
if inst.op != Op::Read || inst.s0 != start || inst.s1 != end {
```
New (empty block means remove):
```vesper
if inst.s0 != start || inst.s1 != end {
```

### Mutation 15: ignore_read_start

Old:
```vesper
if inst.op != Op::Read || inst.s0 != start || inst.s1 != end {
```
New (empty block means remove):
```vesper
if inst.op != Op::Read || inst.s1 != end {
```

### Mutation 16: ignore_skipped

Old:
```vesper
if l.skipped != 0 {
```
New (empty block means remove):
```vesper
if l.skipped > 1 {
```

### Mutation 17: allow_uniform_as_mixed

Old:
```vesper
if !shared || !exclusive {
```
New (empty block means remove):
```vesper
if !exclusive {
```

### Mutation 18: reverse_passes

Old:
```vesper
modes.passes.push(path_pass(in proj, parameter, j));
```
New (empty block means remove):
```vesper
modes.passes.push(path_pass(in proj, parameter, (count -% 1) -% j));
```

### Mutation 19: offset_plus_one

Old:
```vesper
modes.reads.push(MixedRead { operands: at, first: modes.passes.len() });
```
New (empty block means remove):
```vesper
modes.reads.push(MixedRead { operands: at, first: modes.passes.len() +% 1 });
```

Selected kernel mutant proofs: 2 (longer path case27), 9 (duplicate
Read case15), 18 (reversed pass order case0).
For cases27 and15, the changed complete state equals the original
accepted case0 state. For case0 reversed append, the last three mode
words change from [1,1,0] to [0,1,1].

## Reproduction

Use the exact Vesper release above as `VESPER`, Lean 4.37.1 as `LEAN`,
and from the repository root (with an isolated work directory):
```sh
repo="$PWD"
work="$(mktemp -d)"
proofs="$repo/packages/vesper-check-diagnostics/proofs"
awk '/^```vesper$/{p=1;next}/^```$/{p=0}p' \
  "$proofs/CanonicalProjectionReplayA.md" \
  "$proofs/CanonicalProjectionReplayB.md" > "$work/replay_final.ves"
cd "$work"
sha256sum replay_final.ves
"$VESPER" check --json replay_final.ves
"$VESPER" run replay_final.ves --fuel 100000000
"$VESPER" build replay_final.ves -o replay_final
./replay_final  # expected process exit 42
"$VESPER" emit replay_final.ves --emit lean > Extract.lean
sha256sum Extract.lean
"$LEAN" --trust=0 -o Extract.olean Extract.lean
for name in CanonicalProjectionObservationProof CanonicalProjectionPermutationProof CanonicalProjectionModeAppendProof CanonicalProjectionReadPathProof; do
  LEAN_PATH="$work" "$LEAN" --trust=0 "$proofs/$name.lean"
done
# Compile the additional modules in their actual import order, using
# short scratch module names (the repository files retain unique names).
cp "$proofs/CanonicalProjectionReadPathProof.lean" ReadPath.lean
cp "$proofs/CanonicalProjectionModeAppendProof.lean" ModeAppend.lean
for name in AllBranches OuterScan SelectedMode Classify ProjectedAt Composition; do
  cp "$proofs/CanonicalProjection${name}Proof.lean" "$name.lean"
done
for name in ReadPath ModeAppend AllBranches OuterScan SelectedMode Classify ProjectedAt Composition; do
  LEAN_PATH="$work" "$LEAN" --trust=0 -o "$name.olean" "$name.lean"
done
for name in ArgumentProjection ModeStep ModeFold ReadModesComplete ModeStream; do
  cp "$proofs/CanonicalProjection${name}Proof.lean" "$name.lean"
  LEAN_PATH="$work" "$LEAN" --trust=0 -o "$name.olean" "$name.lean"
done
# The original exact permutation proof remains unchanged; isolate its
# Lean namespace mechanically to avoid the duplicate branchPath name.
sed 's/Vesper\.CanonicalProjection/Vesper.CanonicalPermutation/g' \
  "$proofs/CanonicalProjectionPermutationProof.lean" >PermutationLinked.lean
LEAN_PATH="$work" "$LEAN" --trust=0 -o PermutationLinked.olean PermutationLinked.lean
for name in DeclGeneration DeclValidation DeclProducerComposition DeclEncoding DeclValidity FieldRoot DirectGate DirectLoops DirectComposition DirectCandidate DirectUnique; do
  cp "$proofs/CanonicalProjection${name}Proof.lean" "$name.lean"
  LEAN_PATH="$work" "$LEAN" --trust=0 -o "$name.olean" "$name.lean"
done
# Separate supplemental root fixture; leave original source unchanged.
sed 's/^fn main() -> u64 {/fn original_main() -> u64 {/' replay_final.ves >root_probe.ves
awk '/^```vesper$/{p=1;next}/^```$/{p=0}p' \
  "$proofs/CanonicalProjectionRootProbe.md" >>root_probe.ves
sha256sum root_probe.ves
"$VESPER" check --json root_probe.ves
"$VESPER" run root_probe.ves --fuel 100000000
"$VESPER" build root_probe.ves -o root_probe
./root_probe # expected exit42
```
(The source SHA includes the final newline after the last blank line;
the two segments' final blank lines intentionally preserve the original
source bytes.) For each selected mutant create `final_mutantN.ves` by
the exact single substitution above, verify the unchanged expected
state oracle's changed exit, then:
```sh
for n in 2 9 18; do
  "$VESPER" emit "final_mutant$n.ves" --emit lean > "Mutant$n.lean"
  "$LEAN" --trust=0 -o "Mutant$n.olean" "Mutant$n.lean"
  LEAN_PATH="$work" "$LEAN" --trust=0 "$proofs/CanonicalProjectionMutant${n}Proof.lean"
done
```


## Declaration-local admission extension

See [CanonicalProjectionSoundReplay.md](CanonicalProjectionSoundReplay.md) for
actual exact declaration-prefix extraction, independent controls, five runtime
mutations and **198** total distinct clean kernel statements on expanded normal
emission. Its accepted prefix now proves the previously separate canonical
declaration nonoverlap premise consumed by the argument permutation chain,
subject to the same selected formal identity. Full `projections_sound` tail,
actual field type resolution and physical root/alias correspondence remain
separate; no manuscript criterion is closed here.


## Full source checker control-flow extension

See [CanonicalProjectionFullSoundReplay.md](CanonicalProjectionFullSoundReplay.md)
for the complete normal emitted `projections_sound` result theorem. The
previous declaration-prefix success premise is now replaced by the actual
full returned true via all pairs, including arbitrary mixed flag and complete
diagnostic vectors. The whole checker diagnostic acceptance remains separate.
205 unique clean kernel statements (including prior198) and 67 runtime case
oracles (49 prior +18 new); six actual source mutations. One of the 18
concrete full-result states is also kernel checked; the all-18 batch was
resource-limited. No compiler or gate changes.
