/-!
# Chapter 10 bootstrap simulation, diverse double-compiling and audit

The simulation theorems use abstract evaluators and compilers. `gate`
models the fixed-point checks in `audit_ddc_bootstrap_quorum` on artifacts,
digests and verified operator identities. `attested` adds the replay and
binding requirements of `audit_ddc_release`. Passing from equal digests
to equal artifacts requires an explicit injectivity hypothesis. Direct
comparison of artifacts can supply equality without that hypothesis.
-/
namespace Vesper.BootstrapDdc

def modelId : String := "vesper.bootstrap.ddc-gate-model/1"

theorem end_to_end_verified_codegen_simulation
    {Ir Mach Outcome : Type}
    (evalIr   : Ir -> Outcome)
    (evalMach : Mach -> Outcome)
    (verifyWitness : Ir -> Ir -> Bool)
    (emitMach      : Ir -> Option Mach)
    (h_witness_sound : forall ir1 ir2,
      verifyWitness ir1 ir2 = true -> evalIr ir2 = evalIr ir1)
    (h_backend_sim   : forall opt m, emitMach opt = some m -> evalMach m = evalIr opt)
    (srcIr optIr : Ir) (machBin : Mach)
    (hw : verifyWitness srcIr optIr = true)
    (hc : emitMach optIr = some machBin) :
    evalMach machBin = evalIr srcIr := by
  rw [h_backend_sim optIr machBin hc, h_witness_sound srcIr optIr hw]

theorem ddc_eliminates_seed_trojan_on_compiler
    {Src Bin : Type} [DecidableEq Bin]
    (specCompile : Src -> Bin)
    (compileRef  : Src -> Bin)
    (execStage2  : Bin -> Src -> Bin)
    (compilerSrc : Src) (stage2Bin : Bin)
    (h_ref_correct : compileRef compilerSrc = specCompile compilerSrc)
    (h_fixed_pt    : execStage2 stage2Bin compilerSrc = stage2Bin)
    (h_ddc_match   : stage2Bin = compileRef compilerSrc) :
    execStage2 stage2Bin compilerSrc = specCompile compilerSrc := by
  rw [h_fixed_pt, h_ddc_match, h_ref_correct]

/-! ## The fixed-point and quorum gate -/

/-- Digests recorded in `stage3_ddc.lock` and its required quorum. -/
structure Lock (D : Type) where
  stage2 : D
  stage3 : D
  pathB : D
  quorum : Nat

/-- Artifact bytes and the operators whose signatures verified. -/
structure Evidence (B : Type) where
  stage2 : B
  stage3 : B
  pathB : B
  operators : List Nat

inductive GateError where
  | lockNotAtFixedPoint
  | stageFixedPointDivergence
  | ddcCrossCompilerMismatch
  | tamperedDigest
  | insufficientQuorum
  deriving DecidableEq, Repr

/-- Number of distinct operators: one operator signing twice counts once. -/
def distinctOperators (ops : List Nat) : Nat := ops.eraseDups.length

/-- Same check order as the Rust gate. -/
def gate {B D : Type} [DecidableEq D] (hash : B → D) (lock : Lock D) (ev : Evidence B) :
    Except GateError D :=
  if lock.stage2 ≠ lock.stage3 ∨ lock.stage3 ≠ lock.pathB then .error .lockNotAtFixedPoint
  else if hash ev.stage2 ≠ hash ev.stage3 then .error .stageFixedPointDivergence
  else if hash ev.stage3 ≠ hash ev.pathB then .error .ddcCrossCompilerMismatch
  else if hash ev.stage3 ≠ lock.stage3 then .error .tamperedDigest
  else if distinctOperators ev.operators < lock.quorum then .error .insufficientQuorum
  else .ok (hash ev.stage3)

variable {B D : Type} [DecidableEq D]

/-- An accepted gate means every artifact and every locked digest is the
fixed point, and the distinct-operator quorum was met. -/
theorem gate_accepts_only_fixed_point (hash : B → D) (lock : Lock D) (ev : Evidence B) (d : D)
    (h : gate hash lock ev = .ok d) :
    hash ev.stage2 = d ∧ hash ev.stage3 = d ∧ hash ev.pathB = d ∧
      lock.stage2 = d ∧ lock.stage3 = d ∧ lock.pathB = d ∧
      lock.quorum ≤ distinctOperators ev.operators := by
  unfold gate at h
  by_cases h1 : lock.stage2 ≠ lock.stage3 ∨ lock.stage3 ≠ lock.pathB
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : hash ev.stage2 ≠ hash ev.stage3
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : hash ev.stage3 ≠ hash ev.pathB
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h
        by_cases h4 : hash ev.stage3 ≠ lock.stage3
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h
          by_cases h5 : distinctOperators ev.operators < lock.quorum
          · rw [ite_eq_left h5] at h; cases h
          · rw [ite_eq_right h5] at h
            cases h
            have e1 : lock.stage2 = lock.stage3 := Decidable.byContradiction (fun n => h1 (Or.inl n))
            have e2 : lock.stage3 = lock.pathB := Decidable.byContradiction (fun n => h1 (Or.inr n))
            have e3 : hash ev.stage2 = hash ev.stage3 := Decidable.byContradiction h2
            have e4 : hash ev.stage3 = hash ev.pathB := Decidable.byContradiction h3
            have e5 : hash ev.stage3 = lock.stage3 := Decidable.byContradiction h4
            refine ⟨e3, rfl, e4.symm, ?_, e5.symm, ?_, Nat.le_of_not_lt h5⟩
            · rw [e1, e5]
            · rw [← e2, e5]

/-- A lock at its fixed point with Stage 2 and Stage 3 differing is rejected
with the divergence error, whatever the signatures. -/
theorem gate_rejects_stage_divergence (hash : B → D) (lock : Lock D) (ev : Evidence B)
    (hl : lock.stage2 = lock.stage3 ∧ lock.stage3 = lock.pathB)
    (hd : hash ev.stage2 ≠ hash ev.stage3) :
    gate hash lock ev = .error .stageFixedPointDivergence := by
  unfold gate
  have : ¬(lock.stage2 ≠ lock.stage3 ∨ lock.stage3 ≠ lock.pathB) := by
    intro h; cases h with
    | inl h => exact h hl.1
    | inr h => exact h hl.2
  simp only [this, hd, ite_false, ite_true, ne_eq, not_false_eq_true]

/-- Path A agreeing with itself but not with Path B is the DDC error. -/
theorem gate_rejects_ddc_mismatch (hash : B → D) (lock : Lock D) (ev : Evidence B)
    (hl : lock.stage2 = lock.stage3 ∧ lock.stage3 = lock.pathB)
    (ha : hash ev.stage2 = hash ev.stage3)
    (hb : hash ev.stage3 ≠ hash ev.pathB) :
    gate hash lock ev = .error .ddcCrossCompilerMismatch := by
  unfold gate
  have : ¬(lock.stage2 ≠ lock.stage3 ∨ lock.stage3 ≠ lock.pathB) := by
    intro h; cases h with
    | inl h => exact h hl.1
    | inr h => exact h hl.2
  simp only [this, ha, hb, ite_false, ite_true, ne_eq, not_true_eq_false, not_false_eq_true]

/-- Too few distinct operators never pass, so a missing signature fails. -/
theorem gate_rejects_missing_signature (hash : B → D) (lock : Lock D) (ev : Evidence B) (d : D)
    (hq : distinctOperators ev.operators < lock.quorum) :
    gate hash lock ev ≠ .ok d := by
  intro h
  have := (gate_accepts_only_fixed_point hash lock ev d h).2.2.2.2.2.2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hq this)

/-- With a collision-free digest, acceptance means the three artifacts are
bit-identical. -/
theorem gate_accepts_identical_artifacts (hash : B → D) (lock : Lock D) (ev : Evidence B) (d : D)
    (inj : ∀ x y, hash x = hash y → x = y)
    (h : gate hash lock ev = .ok d) :
    ev.stage2 = ev.stage3 ∧ ev.stage3 = ev.pathB := by
  have ⟨a, b, c, _⟩ := gate_accepts_only_fixed_point hash lock ev d h
  exact ⟨inj _ _ (a.trans b.symm), inj _ _ (b.trans c.symm)⟩

/-- The gate discharges the DDC theorem's hypotheses: Stage 3 is what Stage 2
produced from the compiler source, Path B is the reference compiler's output,
and the reference compiler is correct. Then the self-compiled compiler's
output is the specification's. -/
theorem gate_eliminates_seed_trojan
    {Src : Type} [DecidableEq B]
    (hash : B → D) (lock : Lock D) (ev : Evidence B) (d : D)
    (specCompile compileRef : Src → B) (execStage2 : B → Src → B) (compilerSrc : Src)
    (inj : ∀ x y, hash x = hash y → x = y)
    (h_gate : gate hash lock ev = .ok d)
    (h_stage3 : execStage2 ev.stage2 compilerSrc = ev.stage3)
    (h_pathB : compileRef compilerSrc = ev.pathB)
    (h_ref_correct : compileRef compilerSrc = specCompile compilerSrc) :
    execStage2 ev.stage2 compilerSrc = specCompile compilerSrc := by
  have ⟨e23, e3b⟩ := gate_accepts_identical_artifacts hash lock ev d inj h_gate
  exact ddc_eliminates_seed_trojan_on_compiler specCompile compileRef execStage2 compilerSrc
    ev.stage2 h_ref_correct (h_stage3.trans e23.symm) (e23.trans (e3b.trans h_pathB.symm))

/-- Concrete check: an honest three-way match with three operators passes. -/
example : gate (fun n : Nat => n) ⟨5, 5, 5, 3⟩ ⟨5, 5, 5, [1, 2, 3]⟩ = .ok 5 := rfl
/-- Concrete check: the same operator signing three times is a quorum of one. -/
example : gate (fun n : Nat => n) ⟨5, 5, 5, 3⟩ ⟨5, 5, 5, [1, 1, 1]⟩ = .error .insufficientQuorum :=
  rfl


/-! ## Two independent builds and the attested profile

The caller supplies authenticated operator identities, the result of
certificate replay and verified report data. The context binds the recipe,
first build, lock, platform and certificate bytes. The model does not
implement quote verification, signature verification or hashing. -/

structure Bindings (D : Type) where
  context : D
  signedContext : D
  reportContext : D
  reportImage : D
  replayed : Bool
  minimum : Nat

def operatorFloor : Nat := 3

def attested (hash : B → D) (lock : Lock D) (ev : Evidence B) (b : Bindings D) : Option D :=
  if b.replayed ∧ b.signedContext = b.context ∧ b.reportContext = b.context ∧
      b.reportImage = lock.stage3 ∧ max operatorFloor b.minimum ≤ distinctOperators ev.operators then
    (gate hash lock ev).toOption
  else none

theorem attested_obligations (hash : B → D) (lock : Lock D) (ev : Evidence B)
    (b : Bindings D) (d : D) (ok : attested hash lock ev b = some d) :
    gate hash lock ev = .ok d ∧ b.replayed = true ∧ b.signedContext = b.context ∧
    b.reportContext = b.context ∧ b.reportImage = d ∧
    max operatorFloor (max b.minimum lock.quorum) ≤ distinctOperators ev.operators := by
  unfold attested at ok
  split at ok
  · next h =>
    cases result : gate hash lock ev with
    | error e => rw [result] at ok; contradiction
    | ok digest =>
      rw [result] at ok
      change some digest = some d at ok
      cases ok
      obtain ⟨_,_,_,_,locked,_,quorum⟩ := gate_accepts_only_fixed_point hash lock ev d result
      obtain ⟨replay,signed,reported,image,policy⟩ := h
      -- `omega` would bring in `Classical.choice`, which the axiom policy leaves out.
      obtain ⟨floor,minimum⟩ := Nat.max_le.mp policy
      exact ⟨rfl,replay,signed,reported,image.trans locked,
        Nat.max_le.mpr ⟨floor, Nat.max_le.mpr ⟨minimum, quorum⟩⟩⟩
  · contradiction

/-- When the caller compares the actual outputs, the correspondence
argument can use these equalities directly. No property of a digest
function is needed in this version. -/
theorem two_build_bytes {Src Ref : Type} (ev : Evidence B)
    (compileRef : Src → Ref) (execRef : Ref → Src → B) (execSelf : B → Src → B)
    (spec : Src → B) (src : Src) (first : Ref)
    (fixed : ev.stage2 = ev.stage3) (ddc : ev.stage3 = ev.pathB)
    (stage1B : compileRef src = first) (stage2B : execRef first src = ev.pathB)
    (stage3A : execSelf ev.stage2 src = ev.stage3)
    (faithful : execRef (compileRef src) src = spec src) :
    ev.stage2 = spec src ∧ execSelf ev.stage2 src = spec src := by
  rw [stage1B, stage2B] at faithful
  exact ⟨fixed.trans (ddc.trans faithful), stage3A.trans (ddc.trans faithful)⟩

/-- The first reference output may have a different type and instruction
set from a self-build. Independent parsing and faithful compilation are
premises of the reference semantics. A fixed point alone supplies neither. -/
theorem two_build_ddc {Src Ref : Type} (hash : B → D) (lock : Lock D)
    (ev : Evidence B) (b : Bindings D) (d : D)
    (compileRef : Src → Ref) (execRef : Ref → Src → B) (execSelf : B → Src → B)
    (spec : Src → B) (src : Src) (first : Ref)
    (inj : ∀ x y, hash x = hash y → x = y)
    (ok : attested hash lock ev b = some d)
    (stage1B : compileRef src = first) (stage2B : execRef first src = ev.pathB)
    (stage3A : execSelf ev.stage2 src = ev.stage3)
    (faithful : execRef (compileRef src) src = spec src) :
    ev.stage2 = spec src ∧ execSelf ev.stage2 src = spec src := by
  have accepted := (attested_obligations hash lock ev b d ok).1
  obtain ⟨fixed,ddc⟩ := gate_accepts_identical_artifacts hash lock ev d inj accepted
  exact two_build_bytes ev compileRef execRef execSelf spec src first
    fixed ddc stage1B stage2B stage3A faithful

example : attested (fun n : Nat => n) ⟨5,5,5,2⟩ ⟨5,5,5,[1,2,1]⟩
    ⟨8,8,8,5,true,2⟩ = none := by decide
example : attested (fun n : Nat => n) ⟨5,5,5,3⟩ ⟨5,5,5,[1,2,3]⟩
    ⟨8,8,7,5,true,2⟩ = none := by decide
example : attested (fun n : Nat => n) ⟨5,5,5,3⟩ ⟨5,5,5,[1,2,3]⟩
    ⟨8,8,8,5,true,2⟩ = some 5 := by decide

/-! ## Rebuilding a release from the same recipe

A key identifies a complete build request, including its options and target.
The two producers can be different compilers. A failed build supplies no
image. The inventory is part of the check, independently of byte equality. -/
namespace Release

variable {Key Image Compiler : Type}

theorem perm_erase {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l.Perm (a :: l.erase a)
  | [], h => nomatch h
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      rw [List.erase_cons_head]
    · have mem : a ∈ l := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h => exact h
      rw [List.erase_cons_tail (fun same => hb (eq_of_beq same))]
      exact ((perm_erase mem).cons b).trans (.swap a b _)

/-- The executable permutation test, proved without `Classical.choice`. -/
theorem isPerm_iff {α : Type} [DecidableEq α] (l₁ l₂ : List α) :
    l₁.isPerm l₂ = true ↔ l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons b l₂ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h.length_eq⟩
  | cons a l₁ ih =>
    simp only [List.isPerm, Bool.and_eq_true, List.contains_iff_mem, ih]
    constructor
    · intro ⟨mem, perm⟩
      exact (perm.cons a).trans (perm_erase mem).symm
    · intro perm
      have mem : a ∈ l₂ := perm.mem_iff.mp List.mem_cons_self
      exact ⟨mem, (perm.trans (perm_erase mem)).cons_inv⟩

/-- One entry per requested product. The order of a report is immaterial. -/
def compare [DecidableEq Key] [DecidableEq Image]
    (plan : List Key) (files : List (Key × Image))
    (early fixed : Key → Option Image) : Bool :=
  decide (plan ≠ []) && decide plan.Nodup && (files.map Prod.fst).isPerm plan &&
    files.all fun row =>
      decide (early row.1 = some row.2 ∧ fixed row.1 = some row.2)

theorem compare_iff [DecidableEq Key] [DecidableEq Image]
    (plan : List Key) (files : List (Key × Image))
    (early fixed : Key → Option Image) :
    compare plan files early fixed = true ↔
      (plan ≠ [] ∧ plan.Nodup ∧ (files.map Prod.fst).Perm plan) ∧
      ∀ row ∈ files, early row.1 = some row.2 ∧ fixed row.1 = some row.2 := by
  simp only [compare, Bool.and_eq_true, decide_eq_true_eq, isPerm_iff, List.all_eq_true,
    and_assoc]

/-- Every planned key has a unique image, even for a reordered report. -/
theorem coverage [DecidableEq Key] [DecidableEq Image]
    {plan : List Key} {files : List (Key × Image)} {early fixed : Key → Option Image}
    (ok : compare plan files early fixed = true) {key : Key} (hk : key ∈ plan) :
    ∃ image, (key, image) ∈ files ∧ early key = some image ∧ fixed key = some image ∧
      ∀ other, (key, other) ∈ files → other = image := by
  obtain ⟨⟨_, _, perm⟩, outputs⟩ := (compare_iff ..).mp ok
  obtain ⟨⟨k, image⟩, row, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr hk)
  change k = key at eq
  subst k
  obtain ⟨a, c⟩ := outputs _ row
  exact ⟨image, row, a, c, fun _ other => Option.some.inj ((outputs _ other).2.symm.trans c)⟩

/-- The same input tree and recipe are used at every self-build. -/
def generation (step : Compiler → Option Compiler) (seed : Compiler) : Nat → Option Compiler
  | 0 => some seed
  | n + 1 => (generation step seed n).bind step

theorem stable {step : Compiler → Option Compiler} {seed a b c : Compiler}
    (first : step seed = some a) (second : step a = some b) (third : step b = some c)
    (eq : b = c) (n : Nat) : generation step seed (n + 2) = some c := by
  subst c
  induction n with
  | zero => simp [generation, first, second]
  | succ n ih =>
    change (generation step seed (n + 2)).bind step = some b
    rw [ih]
    exact third

/-- A successful comparison with A and C covers B and every later build.
No assumption of an independent compiler occurs in this result. -/
theorem all_builds [DecidableEq Key] [DecidableEq Image]
    {plan : List Key} {files : List (Key × Image)} {step : Compiler → Option Compiler}
    {seed a b c : Compiler} {build : Compiler → Key → Option Image}
    (first : step seed = some a) (second : step a = some b) (third : step b = some c)
    (eq : b = c) (ok : compare plan files (build a) (build c) = true)
    {key : Key} (hk : key ∈ plan) :
    ∃ image, (key, image) ∈ files ∧
      ∀ n, (generation step seed (n + 1)).bind (fun stage => build stage key) = some image := by
  obtain ⟨image, row, early, fixed, _⟩ := coverage ok hk
  refine ⟨image, row, ?_⟩
  intro n
  cases n with
  | zero => simpa [generation, first] using early
  | succ n =>
    rw [stable first second third eq n]
    exact fixed

/-- Independent compilation identifies the compiler. The checked witness and
backend simulation then identify the behavior of each supplied executable.
The correspondence of the release recipe to those passes is a premise. -/
theorem executable [DecidableEq Key] [DecidableEq Image] {Src Ref Ir Obs : Type}
    {plan : List Key} {files : List (Key × Image)}
    {build : Compiler → Key → Option Image} {a : Compiler}
    (ev : Evidence Compiler) (compileRef : Src → Ref) (execRef : Ref → Src → Compiler)
    (execSelf : Compiler → Src → Compiler) (spec : Src → Compiler) (src : Src) (ref : Ref)
    (fixed : ev.stage2 = ev.stage3) (ddc : ev.stage3 = ev.pathB)
    (stage1B : compileRef src = ref) (stage2B : execRef ref src = ev.pathB)
    (stage3A : execSelf ev.stage2 src = ev.stage3)
    (faithful : execRef (compileRef src) src = spec src)
    (ok : compare plan files (build a) (build ev.stage3) = true)
    (lower : Key → Ir) (eval : Ir → Obs) (run : Image → Obs)
    (verify : Ir → Ir → Bool) (emit : Ir → Option Image)
    (sound : ∀ x y, verify x y = true → eval y = eval x)
    (backend : ∀ opt image, emit opt = some image → run image = eval opt)
    (recipe : ∀ key ∈ plan, ∀ image, build (spec src) key = some image →
      ∃ opt, verify (lower key) opt = true ∧ emit opt = some image) :
    ∀ key ∈ plan, ∃ image, (key, image) ∈ files ∧ run image = eval (lower key) := by
  have compiler := (two_build_bytes ev compileRef execRef execSelf spec src ref
    fixed ddc stage1B stage2B stage3A faithful).1
  intro key hk
  obtain ⟨image, row, _, matched, _⟩ := coverage ok hk
  rw [← fixed, compiler] at matched
  obtain ⟨opt, checked, generated⟩ := recipe key hk image matched
  exact ⟨image, row, end_to_end_verified_codegen_simulation eval run verify emit
    sound backend (lower key) opt image checked generated⟩

example : compare [1, 2] [(2, 17), (1, 8)] (fun k => some (9 * k - 1))
    (fun k => some (9 * k - 1)) = true := by decide
example : compare [1, 2] [(1, 8), (1, 8)] (fun _ => some 8) (fun _ => some 8) = false := by decide
example : compare [1] [(1, 8)] (fun _ => some 8) (fun _ => none) = false := by decide

end Release

end Vesper.BootstrapDdc

#print axioms Vesper.BootstrapDdc.end_to_end_verified_codegen_simulation
#print axioms Vesper.BootstrapDdc.ddc_eliminates_seed_trojan_on_compiler
#print axioms Vesper.BootstrapDdc.gate_accepts_only_fixed_point
#print axioms Vesper.BootstrapDdc.gate_rejects_stage_divergence
#print axioms Vesper.BootstrapDdc.gate_rejects_ddc_mismatch
#print axioms Vesper.BootstrapDdc.gate_rejects_missing_signature
#print axioms Vesper.BootstrapDdc.gate_accepts_identical_artifacts
#print axioms Vesper.BootstrapDdc.gate_eliminates_seed_trojan
#print axioms Vesper.BootstrapDdc.attested_obligations
#print axioms Vesper.BootstrapDdc.two_build_bytes
#print axioms Vesper.BootstrapDdc.two_build_ddc
#print axioms Vesper.BootstrapDdc.Release.perm_erase
#print axioms Vesper.BootstrapDdc.Release.isPerm_iff
#print axioms Vesper.BootstrapDdc.Release.compare_iff
#print axioms Vesper.BootstrapDdc.Release.coverage
#print axioms Vesper.BootstrapDdc.Release.stable
#print axioms Vesper.BootstrapDdc.Release.all_builds
#print axioms Vesper.BootstrapDdc.Release.executable
