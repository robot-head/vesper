import Metatheory.Polymorphism
import GhostErasure

/-!
Composition of checked closed ghost annotations with the existing polymorphic
operational calculus. An instrumentation function attaches a finite list of
checked ghost computations at each runtime configuration. Ghost computations
have their own resource store; they cannot capture runtime owners or influence
runtime transitions. Their termination follows from typing, not an evaluator
success flag supplied by the instrumentation.

This is an operational instrumentation model, not a surface elaboration or a
proof for dependent/captured ghost terms. It reuses the actual polymorphic
runtime semantics, including recursion, closures and stateful handlers.
-/
namespace Vesper.OperationalGhostBridge
open Vesper.Metatheory.Polymorphism

structure CheckedGhost where
  term : Vesper.Metatheory.Expr
  typed : Vesper.GhostErasure.GhostProofWellTyped term

abbrev Instrumentation := Conf → List CheckedGhost

structure State where
  runtime : Conf
  pending : List CheckedGhost

def Ready (state : State) : Prop := state.pending = []

def WellTyped (Sig : Nat → EffSig) (state : State) (ty : Ty) (mode : Mode) (row : Row) : Prop :=
  WT Sig state.runtime ty mode row

-- The runtime trace deliberately excludes ghost resource identifiers. Their
-- allocation starts in a distinct store and cannot satisfy a runtime consume.
inductive AnnotatedStep (Sig : Nat → EffSig) (instrument : Instrumentation) :
    State → Option Act → State → Prop where
  | ghost {runtime proof rest minted consumed value next} :
      Vesper.Metatheory.EvalDet none proof.term 0 minted consumed
        (.val value) next →
      AnnotatedStep Sig instrument ⟨runtime, proof :: rest⟩ none ⟨runtime, rest⟩
  | runtime {before action after} : Step Sig before action after →
      AnnotatedStep Sig instrument ⟨before, []⟩ (some action) ⟨after, instrument after⟩

inductive AnnotatedSteps (Sig : Nat → EffSig) (instrument : Instrumentation) :
    State → List Act → State → Prop where
  | refl (state) : AnnotatedSteps Sig instrument state [] state
  | ghost : AnnotatedStep Sig instrument before none mid →
      AnnotatedSteps Sig instrument mid actions after →
      AnnotatedSteps Sig instrument before actions after
  | runtime : AnnotatedStep Sig instrument before (some action) mid →
      AnnotatedSteps Sig instrument mid actions after →
      AnnotatedSteps Sig instrument before (action :: actions) after

variable {Sig : Nat → EffSig} {instrument : Instrumentation}

theorem ghost_step_keeps_runtime (step : AnnotatedStep Sig instrument before none after) :
    after.runtime = before.runtime ∧ after.pending.length + 1 = before.pending.length := by
  cases step
  exact ⟨rfl, rfl⟩

theorem runtime_step_erases
    (step : AnnotatedStep Sig instrument before (some action) after) :
    Step Sig before.runtime action after.runtime := by
  cases step with
  | runtime h => exact h

theorem annotated_preservation (step : AnnotatedStep Sig instrument before action after)
    (typed : WellTyped Sig before ty mode row) : WellTyped Sig after ty mode row := by
  cases step with
  | ghost _ => exact typed
  | runtime h => exact preservation h typed

theorem annotated_steps_trans (first : AnnotatedSteps Sig instrument before a mid)
    (second : AnnotatedSteps Sig instrument mid b after) :
    AnnotatedSteps Sig instrument before (a ++ b) after := by
  induction first with
  | refl => exact second
  | ghost h _ ih => exact .ghost h (ih second)
  | runtime h _ ih => exact .runtime h (ih second)

-- Every pending proof terminates and discharges every ghost token it mints.
-- In particular, an erased annotation cannot mask divergence or an abort.
theorem checked_ghost_terminates (proof : CheckedGhost) :
    ∃ minted consumed value next,
      Vesper.Metatheory.EvalDet none proof.term 0 minted consumed (.val value) next ∧
      (∀ resource, resource ∈ minted → consumed.count resource = 1) :=
  Vesper.GhostErasure.ghost_proof_terminates proof.typed

theorem drain_annotations (state : State) :
    AnnotatedSteps Sig instrument state [] ⟨state.runtime, []⟩ := by
  obtain ⟨runtime, pending⟩ := state
  induction pending with
  | nil => exact .refl _
  | cons proof rest ih =>
      obtain ⟨_, _, _, _, eval, _⟩ := checked_ghost_terminates proof
      exact .ghost (.ghost eval) ih

theorem annotated_progress (typed : WellTyped Sig state ty mode row)
    (closed : ∀ label, Label.user label ∉ row) :
    (Ready state ∧ (IsVal state.runtime.e ∨ state.runtime.e = .abort)) ∨
      ∃ action after, AnnotatedStep Sig instrument state action after := by
  obtain ⟨runtime, pending⟩ := state
  cases pending with
  | cons proof rest =>
      obtain ⟨_, _, _, _, eval, _⟩ := checked_ghost_terminates proof
      exact .inr ⟨none, _, .ghost eval⟩
  | nil =>
      rcases progress typed closed with value | aborted | ⟨action, after, step⟩
      · exact .inl ⟨rfl, .inl value⟩
      · exact .inl ⟨rfl, .inr aborted⟩
      · exact .inr ⟨some action, _, .runtime step⟩

theorem erase_annotated_steps (steps : AnnotatedSteps Sig instrument before actions after) :
    Steps Sig before.runtime actions after.runtime := by
  induction steps with
  | refl => exact .refl _
  | ghost step _ ih =>
      have same := (ghost_step_keeps_runtime step).1
      simpa [same] using ih
  | runtime step _ ih => exact .cons (runtime_step_erases step) ih

theorem lift_runtime_steps (steps : Steps Sig before actions after) (pending : List CheckedGhost) :
    AnnotatedSteps Sig instrument ⟨before, pending⟩ actions ⟨after, []⟩ := by
  induction steps generalizing pending with
  | refl => exact drain_annotations _
  | cons step _ ih =>
      have tail := AnnotatedSteps.runtime (AnnotatedStep.runtime step) (ih (instrument _))
      exact annotated_steps_trans (drain_annotations _) tail

theorem erasure_trace_equivalence (before after : Conf) (pending : List CheckedGhost)
    (actions : List Act) :
    AnnotatedSteps Sig instrument ⟨before, pending⟩ actions ⟨after, []⟩ ↔
      Steps Sig before actions after :=
  ⟨erase_annotated_steps, fun h => lift_runtime_steps h pending⟩

theorem instrumentation_noninterference (first second : Instrumentation)
    (before after : Conf) (pending₁ pending₂ : List CheckedGhost) (actions : List Act) :
    AnnotatedSteps Sig first ⟨before, pending₁⟩ actions ⟨after, []⟩ ↔
      AnnotatedSteps Sig second ⟨before, pending₂⟩ actions ⟨after, []⟩ := by
  rw [erasure_trace_equivalence, erasure_trace_equivalence]

-- Ghost-only stuttering cannot be infinite: every such step strictly decreases
-- the finite pending list. Runtime silent actions still count as runtime steps.
theorem no_infinite_ghost_stuttering :
    ¬ ∃ states : Nat → State, ∀ n, AnnotatedStep Sig instrument (states n) none (states (n + 1)) := by
  rintro ⟨states, steps⟩
  have decrease (n) := (ghost_step_keeps_runtime (steps n)).2
  have bound : ∀ n, (states n).pending.length + n = (states 0).pending.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have h := decrease n; omega
  have impossible := bound ((states 0).pending.length + 1)
  omega

theorem annotated_type_safety (steps : AnnotatedSteps Sig instrument before actions after)
    (typed : WellTyped Sig before ty mode row) (closed : ∀ label, Label.user label ∉ row) :
    WellTyped Sig after ty mode row ∧
      ((Ready after ∧ (IsVal after.runtime.e ∨ after.runtime.e = .abort)) ∨
        ∃ action next, AnnotatedStep Sig instrument after action next) := by
  have runtimeTyped := (type_safety (erase_annotated_steps steps) typed closed).1
  exact ⟨runtimeTyped, annotated_progress runtimeTyped closed⟩

theorem annotated_linear_exhaustion
    (typed : HasType Sig Ctx.empty RCtx.empty expression ty .copy row)
    (closed : ∀ label, Label.user label ∉ row)
    (steps : AnnotatedSteps Sig instrument ⟨⟨expression, RCtx.empty, 0⟩, pending⟩ actions after)
    (finished : IsVal after.runtime.e ∨ after.runtime.e = .abort) :
    ∀ resource, (Act.mint resource ∈ actions ∨ Act.capture resource .linear ∈ actions) →
      relCount resource actions = 1 :=
  total_linear_exhaustion typed closed (erase_annotated_steps steps) finished

theorem annotated_exhaustion_per_kind
    (typed : HasType Sig Ctx.empty RCtx.empty expression ty .copy row)
    (closed : ∀ label, Label.user label ∉ row)
    (steps : AnnotatedSteps Sig instrument ⟨⟨expression, RCtx.empty, 0⟩, pending⟩ actions after)
    (finished : IsVal after.runtime.e ∨ after.runtime.e = .abort) :
    (∀ r, Act.mint r ∈ actions → actions.count (.consume r) = 1 ∧ actions.count (.resume r) = 0) ∧
    (∀ r, Act.capture r .linear ∈ actions → actions.count (.resume r) = 1 ∧ actions.count (.consume r) = 0) :=
  total_linear_exhaustion_per_kind typed closed (erase_annotated_steps steps) finished

def resourceGhost : CheckedGhost :=
  ⟨Vesper.Metatheory.mintConsume, Vesper.GhostErasure.resourceful_ghost_proof_accepted⟩

def everyStep : Instrumentation := fun _ => [resourceGhost]

theorem recursive_count_with_ghosts :
    AnnotatedSteps exSig everyStep ⟨⟨.app countF (.natV 1), RCtx.empty, 0⟩, [resourceGhost]⟩
      (List.replicate 6 .silent) ⟨⟨.natV 0, RCtx.empty, 0⟩, []⟩ :=
  lift_runtime_steps count_runs [resourceGhost]

theorem stateful_handler_with_ghosts :
    ∃ live next, AnnotatedSteps exSig everyStep ⟨⟨stHandler, RCtx.empty, 0⟩, [resourceGhost]⟩
      stActs ⟨⟨.natV 7, live, next⟩, []⟩ := by
  obtain ⟨live, next, steps⟩ := st_handler_runs
  exact ⟨live, next, lift_runtime_steps steps [resourceGhost]⟩

theorem annotations_cannot_terminate_loop
    (steps : AnnotatedSteps exSig instrument ⟨⟨loop, live, next⟩, pending⟩ actions after) :
    ¬ IsVal after.runtime.e ∧ after.runtime.e ≠ .abort := by
  have unchanged := (loop_diverges (erase_annotated_steps steps)).1
  rw [unchanged]
  constructor
  · intro value; cases value
  · intro impossible; cases impossible

theorem leaking_ghost_cannot_be_instrumented :
    ¬ ∃ proof : CheckedGhost, proof.term = .letSeq .mintLinear (.litNat 0) := by
  rintro ⟨proof, term⟩
  exact Vesper.GhostErasure.ghost_resource_leak_rejected (term ▸ proof.typed)

theorem aborting_ghost_cannot_be_instrumented :
    ¬ ∃ proof : CheckedGhost, proof.term = .raiseFail := by
  rintro ⟨proof, term⟩
  exact Vesper.GhostErasure.ghost_failure_rejected (term ▸ proof.typed)

/-- A general trace-preserving simulation between the polymorphic operational
semantics (`Steps Sig`) and a compiled backend state machine (`BSteps`). -/
structure BackendSimulation (Sig : Nat → EffSig) (BState : Type) where
  BSteps : BState → List Act → BState → Prop
  R : Conf → BState → Prop
  terminal : BState → Prop
  forward : ∀ {before after actions bBefore},
    R before bBefore → Steps Sig before actions after →
    ∃ bAfter, BSteps bBefore actions bAfter ∧ R after bAfter
  backward : ∀ {before bBefore bAfter actions},
    R before bBefore → BSteps bBefore actions bAfter →
    ∃ after, Steps Sig before actions after ∧ R after bAfter
  terminal_reflects : ∀ {c b}, R c b → terminal b → (IsVal c.e ∨ c.e = .abort)

/-- For any sound backend simulating `Steps Sig`, executing an annotated
program with arbitrary checked ghost instrumentation produces the exact same
observable `Act` traces as executing the compiled backend on the erased program. -/
theorem backend_erasure_trace_equivalence {BState : Type}
    (sim : BackendSimulation Sig BState)
    {before : Conf} {bBefore : BState} (rel : sim.R before bBefore)
    (pending : List CheckedGhost) (actions : List Act) :
    (∃ after, AnnotatedSteps Sig instrument ⟨before, pending⟩ actions ⟨after, []⟩) ↔
      (∃ bAfter, sim.BSteps bBefore actions bAfter) := by
  constructor
  · rintro ⟨after, steps⟩
    obtain ⟨bAfter, bSteps, _⟩ := sim.forward rel (erase_annotated_steps steps)
    exact ⟨bAfter, bSteps⟩
  · rintro ⟨bAfter, bSteps⟩
    obtain ⟨after, steps, _⟩ := sim.backward rel bSteps
    exact ⟨after, lift_runtime_steps steps pending⟩

/-- Every terminating compiled backend run of a well-typed program preserves
exact-once linear resource and linear continuation exhaustion. -/
theorem backend_annotated_linear_exhaustion {BState : Type}
    (instrument : Instrumentation)
    (sim : BackendSimulation Sig BState)
    {expression : Expr} {ty : Ty} {row : Row}
    (typed : HasType Sig Ctx.empty RCtx.empty expression ty .copy row)
    (closed : ∀ label, Label.user label ∉ row)
    {bStart bEnd : BState} {actions : List Act}
    (rel : sim.R ⟨expression, RCtx.empty, 0⟩ bStart)
    (bRun : sim.BSteps bStart actions bEnd)
    (bDone : sim.terminal bEnd)
    (pending : List CheckedGhost) :
    (∀ resource, (Act.mint resource ∈ actions ∨ Act.capture resource .linear ∈ actions) →
      relCount resource actions = 1) ∧
    (∀ r, Act.mint r ∈ actions →
      actions.count (.consume r) = 1 ∧ actions.count (.resume r) = 0) ∧
    (∀ r, Act.capture r .linear ∈ actions →
      actions.count (.resume r) = 1 ∧ actions.count (.consume r) = 0) := by
  obtain ⟨after, steps, relEnd⟩ := sim.backward rel bRun
  have finished := sim.terminal_reflects relEnd bDone
  have lifted : AnnotatedSteps Sig instrument ⟨⟨expression, RCtx.empty, 0⟩, pending⟩
      actions ⟨after, []⟩ := lift_runtime_steps steps pending
  refine ⟨annotated_linear_exhaustion typed closed lifted finished,
    annotated_exhaustion_per_kind typed closed lifted finished⟩

/-! ## Concrete table, word arithmetic, and evaluation-context helpers -/

/-- A finite descriptor/continuation table matching `(live, next)` exactly. -/
def TableMatches (table : Array (Option Ent)) (live : RCtx) (next : Nat) : Prop :=
  table.size = next ∧ ∀ r, (table[r]?.bind id) = live r

theorem empty_table_matches : TableMatches #[] RCtx.empty 0 := by
  refine ⟨rfl, fun r => ?_⟩
  simp [RCtx.empty]

theorem table_push_matches {table : Array (Option Ent)} {live : RCtx} {next : Nat}
    (h : TableMatches table live next) (entry : Ent) :
    TableMatches (table.push (some entry)) (live.set next (some entry)) (next + 1) := by
  obtain ⟨hsize, hmap⟩ := h
  refine ⟨by simp [hsize], fun r => ?_⟩
  by_cases hr : r = next
  · subst hr; subst hsize
    simp [RCtx.set]
  · have hne : r ≠ table.size := by omega
    simp only [RCtx.set, hr, ite_false]
    rw [Array.getElem?_push, if_neg' hne]
    exact hmap r
where
  if_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
      (if p then a else b) = b := by
    simp [h]

theorem table_lookup_iff {table : Array (Option Ent)} {live : RCtx} {next r : Nat}
    (h : TableMatches table live next) (entry : Ent) :
    table[r]? = some (some entry) ↔ live r = some entry := by
  have hm := h.2 r
  cases ht : table[r]? with
  | none =>
    simp [ht] at hm
    simp [← hm]
  | some o =>
    cases o <;> simp [ht] at hm <;> simp [← hm]

theorem table_clear_matches {table : Array (Option Ent)} {live : RCtx} {next r : Nat}
    (h : TableMatches table live next) :
    TableMatches (table.setIfInBounds r none) (live.set r none) next := by
  obtain ⟨hsize, hmap⟩ := h
  refine ⟨by simp [hsize], fun k => ?_⟩
  by_cases hk : k = r
  · subst hk
    simp only [RCtx.set, ite_true]
    by_cases hlt : k < table.size
    · simp [hlt]
    · simp [Array.getElem?_setIfInBounds]
  · simp only [RCtx.set, hk, ite_false]
    rw [Array.getElem?_setIfInBounds]
    simp [Ne.symm hk]
    exact hmap k

/-- 64-bit checked arithmetic using machine carry, borrow, and quotient checks. -/
def wordArith64 (op : ArithOp) (x y : UInt64) : Option UInt64 :=
  match op with
  | .add =>
    let s := x + y
    if x.toNat ≤ s.toNat then some s else none
  | .sub =>
    if y ≤ x then some (x - y) else none
  | .mul =>
    let p := x * y
    if y.toNat = 0 ∨ p.toNat / y.toNat = x.toNat then some p else none

theorem wordArith64_exact (op : ArithOp) (x y : UInt64) :
    (wordArith64 op x y).map UInt64.toNat = op.eval x.toNat y.toNat := by
  have hx : x.toNat < u64Bound := by
    have := x.toNat_lt; simpa [u64Bound] using this
  have hy : y.toNat < u64Bound := by
    have := y.toNat_lt; simpa [u64Bound] using this
  cases op with
  | add =>
    simp only [wordArith64, ArithOp.eval, UInt64.toNat_add]
    have hmod : (x.toNat + y.toNat) % 2 ^ 64 =
        if x.toNat + y.toNat < u64Bound then x.toNat + y.toNat else x.toNat + y.toNat - u64Bound := by
      unfold u64Bound at *
      split <;> rename_i h
      · exact Nat.mod_eq_of_lt h
      · have : x.toNat + y.toNat < 2 ^ 64 + 2 ^ 64 := by omega
        have := Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ x.toNat + y.toNat)
        rw [this, Nat.mod_eq_of_lt (by omega)]
    split <;> split <;> rename_i h1 h2
    · rw [Option.map_some, UInt64.toNat_add, hmod]; simp [h2]
    · exfalso; simp [h2] at hmod; rw [hmod] at h1; unfold u64Bound at *; omega
    · exfalso; apply h1; rw [Nat.mod_eq_of_lt (by simpa [u64Bound] using h2)]; omega
    · rfl
  | sub =>
    simp only [wordArith64, ArithOp.eval, UInt64.le_iff_toNat_le]
    split <;> split <;> rename_i h1 h2
    · rw [Option.map_some, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h1)]
    · exfalso; apply h2; exact ⟨h1, by omega⟩
    · exfalso; exact h1 h2.1
    · rfl
  | mul =>
    simp only [wordArith64, ArithOp.eval, UInt64.toNat_mul]
    by_cases hy0 : y.toNat = 0
    · simp [hy0, u64Bound]
    · have hpos : 0 < y.toNat := Nat.pos_of_ne_zero hy0
      by_cases hfit : x.toNat * y.toNat < u64Bound
      · have hmod : (x.toNat * y.toNat) % 2 ^ 64 = x.toNat * y.toNat :=
          Nat.mod_eq_of_lt (by simpa [u64Bound] using hfit)
        have hdiv : (x.toNat * y.toNat) / y.toNat = x.toNat := Nat.mul_div_cancel x.toNat hpos
        simp [hy0, hfit, hmod, hdiv]
      · have hrem : (x.toNat * y.toNat) % 2 ^ 64 < x.toNat * y.toNat := by
          have : (x.toNat * y.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
          unfold u64Bound at hfit
          omega
        have hne : (x.toNat * y.toNat) % 2 ^ 64 / y.toNat ≠ x.toNat := by
          intro heq
          have hle : ((x.toNat * y.toNat) % 2 ^ 64 / y.toNat) * y.toNat ≤
              (x.toNat * y.toNat) % 2 ^ 64 := Nat.div_mul_le_self _ _
          rw [heq] at hle
          omega
        simp [hy0, hfit, hne]

/-- Total arithmetic check matching `ArithOp.eval` on all `Nat` inputs and using
64-bit hardware checks on all `UInt64`-range inputs. -/
def checkedArithWord (op : ArithOp) (a b : Nat) : Option Nat :=
  if a < u64Bound ∧ b < u64Bound then
    (wordArith64 op (UInt64.ofNat a) (UInt64.ofNat b)).map UInt64.toNat
  else
    op.eval a b

theorem checkedArithWord_exact (op : ArithOp) (a b : Nat) :
    checkedArithWord op a b = op.eval a b := by
  unfold checkedArithWord
  split <;> rename_i h
  · rw [wordArith64_exact]
    have ha : (UInt64.ofNat a).toNat = a := by
      simp [Nat.mod_eq_of_lt (by simpa [u64Bound] using h.1)]
    have hb : (UInt64.ofNat b).toNat = b := by
      simp [Nat.mod_eq_of_lt (by simpa [u64Bound] using h.2)]
    rw [ha, hb]
  · rfl

/-- Compose two evaluation contexts with `outer` wrapping `inner`. -/
def composeEC (outer : EC) : EC → EC
  | .hole => outer
  | .letC E e2 => .letC (composeEC outer E) e2
  | .handleC l s E r cs => .handleC l s (composeEC outer E) r cs

theorem plug_composeEC (outer inner : EC) (e : Expr) :
    plug (composeEC outer inner) e = plug inner (plug outer e) := by
  induction inner with
  | hole => rfl
  | letC E e2 ih => simp [composeEC, plug, ih]
  | handleC l s E r cs ih => simp [composeEC, plug, ih]

private theorem composeEC_hole_left (E : EC) : composeEC .hole E = E := by
  induction E with
  | hole => rfl
  | letC E e2 ih => simp [composeEC, ih]
  | handleC l s E r cs ih => simp [composeEC, ih]

theorem ec_plug_split (E1 E2 : EC) (e1 e2 : Expr) (h : plug E1 e1 = plug E2 e2) :
    (∃ E, E2 = composeEC E E1 ∧ e1 = plug E e2) ∨
      (∃ E, E1 = composeEC E E2 ∧ e2 = plug E e1) := by
  induction E1 generalizing E2 with
  | hole =>
    exact Or.inl ⟨E2, by simp [composeEC], by simpa [plug] using h⟩
  | letC E1' b ih =>
    cases E2 with
    | hole =>
      exact Or.inr ⟨.letC E1' b, by simp [composeEC], by simpa [plug] using h.symm⟩
    | letC E2' b' =>
      simp only [plug, Expr.letE.injEq] at h
      obtain ⟨he, hb⟩ := h
      subst hb
      rcases ih E2' he with ⟨E, hE, heq⟩ | ⟨E, hE, heq⟩
      · exact Or.inl ⟨E, by simp [composeEC, hE], heq⟩
      · exact Or.inr ⟨E, by simp [composeEC, hE], heq⟩
    | handleC _ _ _ _ _ => simp [plug] at h
  | handleC l s E1' r cs ih =>
    cases E2 with
    | hole =>
      exact Or.inr ⟨.handleC l s E1' r cs, by simp [composeEC], by simpa [plug] using h.symm⟩
    | letC _ _ => simp [plug] at h
    | handleC l' s' E2' r' cs' =>
      simp only [plug, Expr.handle.injEq] at h
      obtain ⟨hl, hs, he, hr, hcs⟩ := h
      subst hl; subst hs; subst hr; subst hcs
      rcases ih E2' he with ⟨E, hE, heq⟩ | ⟨E, hE, heq⟩
      · exact Or.inl ⟨E, by simp [composeEC, hE], heq⟩
      · exact Or.inr ⟨E, by simp [composeEC, hE], heq⟩

theorem ec_free_append {E1 E2 : EC} {lab : Label} :
    (composeEC E1 E2).Free lab ↔ E1.Free lab ∧ E2.Free lab := by
  induction E2 with
  | hole => simp [composeEC, EC.Free]
  | letC E e2 ih => simpa [composeEC, EC.Free] using ih
  | handleC l s E r cs ih =>
    simp only [composeEC, EC.Free, ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem head_not_val {Sig : Nat → EffSig} {e L n a e' L' n'}
    (h : Head Sig e L n a e' L' n') : ¬ IsVal e ∧ e ≠ .abort := by
  cases h <;> constructor <;> intro hv <;> cases hv

theorem head_plug_val_or_abort {Sig : Nat → EffSig} {E : EC} {e v L n a e' L' n'}
    (h : Head Sig e L n a e' L' n') (he : e = plug E v) (hva : IsVal v ∨ v = .abort) :
    (E = .hole ∧ e = v) ∨
      (∃ e2, E = .letC .hole e2 ∧ e = .letE v e2) ∨
      (∃ l s r cs, E = .handleC l s .hole r cs ∧ e = .handle l s v r cs) := by
  cases h with
  | letV hv =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC E' e2 =>
      cases E' with
      | hole =>
        simp only [plug, Expr.letE.injEq] at he
        obtain ⟨h1, h2⟩ := he; subst h1; subst h2
        exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
      | letC _ _ =>
        simp only [plug, Expr.letE.injEq] at he
        obtain ⟨h1, _⟩ := he; rw [h1] at hv; cases hv
      | handleC _ _ _ _ _ =>
        simp only [plug, Expr.letE.injEq] at he
        obtain ⟨h1, _⟩ := he; rw [h1] at hv; cases hv
    | handleC _ _ _ _ _ => simp [plug] at he
  | letAbort =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC E' e2 =>
      cases E' with
      | hole =>
        simp only [plug, Expr.letE.injEq] at he
        obtain ⟨h1, h2⟩ := he; subst h1; subst h2
        exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
      | letC _ _ => simp [plug] at he
      | handleC _ _ _ _ _ => simp [plug] at he
    | handleC _ _ _ _ _ => simp [plug] at he
  | handleRet hs hv =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l s E' r cs =>
      cases E' with
      | hole =>
        simp only [plug, Expr.handle.injEq] at he
        obtain ⟨hl, hss, hv', hr, hcs⟩ := he
        subst hl; subst hss; subst hv'; subst hr; subst hcs
        exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl⟩)
      | letC _ _ =>
        simp only [plug, Expr.handle.injEq] at he
        obtain ⟨_, _, h1, _, _⟩ := he; rw [h1] at hv; cases hv
      | handleC _ _ _ _ _ =>
        simp only [plug, Expr.handle.injEq] at he
        obtain ⟨_, _, h1, _, _⟩ := he; rw [h1] at hv; cases hv
  | handleAbort =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l s E' r cs =>
      cases E' with
      | hole =>
        simp only [plug, Expr.handle.injEq] at he
        obtain ⟨hl, hss, hv', hr, hcs⟩ := he
        subst hl; subst hss; subst hv'; subst hr; subst hcs
        exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl⟩)
      | letC _ _ => simp [plug] at he
      | handleC _ _ _ _ _ => simp [plug] at he
  | @capture l o _ v_op _ _ _ _ _ _ hfree hv hs hnth =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l s E' r cs =>
      simp only [plug, Expr.handle.injEq] at he
      obtain ⟨hl, hss, hplug, hr, hcs⟩ := he
      subst hl; subst hss; subst hr; subst hcs
      have noVal : ∀ (E1 E2 : EC), plug E1 (.perform l o v_op) = plug E2 v → False := by
        intro E1 E2 hp
        rcases ec_plug_split E1 E2 (.perform l o v_op) v hp with ⟨Em, _, hp'⟩ | ⟨Em, _, hp'⟩
        · cases Em with
          | hole =>
            simp only [plug] at hp'
            rcases hva with hv0 | ha0
            · rw [← hp'] at hv0; cases hv0
            · rw [← hp'] at ha0; cases ha0
          | letC _ _ => simp [plug] at hp'
          | handleC _ _ _ _ _ => simp [plug] at hp'
        · rcases hva with hv0 | ha0
          · rw [hp'] at hv0
            cases Em <;> simp [plug] at hv0 <;> cases hv0
          · rw [hp'] at ha0
            cases Em <;> simp [plug] at ha0
      exact False.elim (noVal _ _ hplug)
  | _ =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC _ _ _ _ _ => simp [plug] at he

theorem head_plug_perform {Sig : Nat → EffSig} {E : EC} {e l o v L n a e' L' n'}
    (h : Head Sig e L n a e' L' n') (he : e = plug E (.perform l o v)) :
    (E = .hole ∧ e = .perform l o v) ∨
      ∃ l' s' E' ret cls,
        E = .handleC l' s' E' ret cls ∧ e = .handle l' s' (plug E' (.perform l o v)) ret cls := by
  cases h with
  | capture hfree hv hs hnth =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l' s' E' ret cls =>
      simp only [plug, Expr.handle.injEq] at he
      obtain ⟨hl, hs', hp, hr, hcs⟩ := he
      subst hl; subst hs'; subst hr; subst hcs
      exact Or.inr ⟨_, _, E', _, _, rfl, by rw [hp]⟩
  | letV hv =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | handleC _ _ _ _ _ => simp [plug] at he
    | letC E' e2 =>
      simp only [plug, Expr.letE.injEq] at he
      obtain ⟨h1, _⟩ := he; rw [h1] at hv
      cases E' <;> simp [plug] at hv <;> cases hv
  | letAbort =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | handleC _ _ _ _ _ => simp [plug] at he
    | letC E' e2 => cases E' <;> simp [plug] at he
  | handleRet hs hv =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l' s' E' ret cls =>
      simp only [plug, Expr.handle.injEq] at he
      obtain ⟨_, _, h1, _, _⟩ := he; rw [h1] at hv
      cases E' <;> simp [plug] at hv <;> cases hv
  | handleAbort =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC l' s' E' ret cls => cases E' <;> simp [plug] at he
  | _ =>
    cases E with
    | hole => exact Or.inl ⟨rfl, he⟩
    | letC _ _ => simp [plug] at he
    | handleC _ _ _ _ _ => simp [plug] at he

/-- A shared concrete machine step relation parameterized by frame labels:
both the Wasm structured-control/WasmFX backend and the native register/fiber
backend refine `Step Sig` through their own distinct frame, register/operand,
and descriptor representations. -/
private inductive CoreFrame : Type where
  | letF (cont : Expr)
  | hdlF (label : Nat) (state ret cls : Expr)

private def coreToEC : List CoreFrame → EC → EC
  | [], E => E
  | .letF k :: fs, E => coreToEC fs (.letC E k)
  | .hdlF l s r cs :: fs, E => coreToEC fs (.handleC l s E r cs)

private def coreOfEC : EC → List CoreFrame
  | .hole => []
  | .letC E k => coreOfEC E ++ [.letF k]
  | .handleC l s E r cs => coreOfEC E ++ [.hdlF l s r cs]

private def corePlug (fs : List CoreFrame) (e : Expr) : Expr :=
  plug (coreToEC fs .hole) e

private theorem coreToEC_append (xs ys : List CoreFrame) (E : EC) :
    coreToEC (xs ++ ys) E = coreToEC ys (coreToEC xs E) := by
  induction xs generalizing E with
  | nil => rfl
  | cons f xs ih => cases f <;> simp [coreToEC, ih]

private theorem coreToEC_ofEC (E : EC) (inner : EC) :
    coreToEC (coreOfEC E) inner = composeEC inner E := by
  induction E generalizing inner with
  | hole => rfl
  | letC E k ih => simp [coreOfEC, coreToEC_append, coreToEC, composeEC, ih]
  | handleC l s E r cs ih => simp [coreOfEC, coreToEC_append, coreToEC, composeEC, ih]

private theorem corePlug_append (xs ys : List CoreFrame) (e : Expr) :
    corePlug (xs ++ ys) e = corePlug ys (corePlug xs e) := by
  have hgen : ∀ (fs : List CoreFrame) (E : EC) (x : Expr),
      plug (coreToEC fs E) x = plug (coreToEC fs .hole) (plug E x) := by
    intro fs
    induction fs with
    | nil => intro E x; rfl
    | cons f fs ih =>
      intro E x
      cases f with
      | letF k =>
        simp only [coreToEC]
        rw [ih (.letC E k) x, ih (.letC .hole k) (plug E x)]
        rfl
      | hdlF l s r cs =>
        simp only [coreToEC]
        rw [ih (.handleC l s E r cs) x, ih (.handleC l s .hole r cs) (plug E x)]
        rfl
  simp only [corePlug, coreToEC_append]
  exact hgen ys (coreToEC xs .hole) e

private theorem corePlug_ofEC (E : EC) (e : Expr) :
    corePlug (coreOfEC E) e = plug E e := by
  simp only [corePlug, coreToEC_ofEC, plug_composeEC, plug]

private theorem coreOfEC_toEC (fs : List CoreFrame) (E : EC) :
    coreOfEC (coreToEC fs E) = coreOfEC E ++ fs := by
  induction fs generalizing E with
  | nil => simp [coreToEC]
  | cons f fs ih =>
    cases f <;> simp [coreToEC, coreOfEC, ih, List.append_assoc]

/-! ## Wasm structured-control and WasmFX backend simulation -/

namespace WasmBackend

/-- Structured Wasm control frame: a `block`/`local.set` continuation or a
WasmFX `try_table` handler tag with its state, return clause, and op clauses. -/
inductive WasmFrame : Type where
  | blockLet (cont : Expr)
  | tryTag (label : Nat) (state : Expr) (onRet : Expr) (clauses : Expr)

/-- Active Wasm execution control: evaluating an expression, holding a value on
the operand stack, or propagating an `unreachable` trap. -/
inductive WasmControl : Type where
  | eval (e : Expr)
  | ret (v : Expr)
  | trap

def WasmControl.toExpr : WasmControl → Expr
  | .eval e => e
  | .ret v => v
  | .trap => .abort

/-- Concrete Wasm execution state with structured control stack and a finite
linear-memory handle and WasmFX continuation table. -/
structure WasmState where
  control : WasmControl
  stack : List WasmFrame
  table : Array (Option Ent)

def WasmState.WellFormed (w : WasmState) : Prop :=
  match w.control with
  | .ret v => IsVal v
  | _ => True

def wasmToEC : List WasmFrame → EC → EC
  | [], E => E
  | .blockLet k :: fs, E => wasmToEC fs (.letC E k)
  | .tryTag l s r cs :: fs, E => wasmToEC fs (.handleC l s E r cs)

def ecToWasm : EC → List WasmFrame
  | .hole => []
  | .letC E k => ecToWasm E ++ [.blockLet k]
  | .handleC l s E r cs => ecToWasm E ++ [.tryTag l s r cs]

def plugFrames (stack : List WasmFrame) (e : Expr) : Expr :=
  plug (wasmToEC stack .hole) e

def FramesFree (l : Nat) (stack : List WasmFrame) : Prop :=
  (wasmToEC stack .hole).Free (.user l)

private def toCoreFrames : List WasmFrame → List CoreFrame
  | [] => []
  | .blockLet k :: fs => .letF k :: toCoreFrames fs
  | .tryTag l s r cs :: fs => .hdlF l s r cs :: toCoreFrames fs

private theorem wasmToEC_eq_core (fs : List WasmFrame) (E : EC) :
    wasmToEC fs E = coreToEC (toCoreFrames fs) E := by
  induction fs generalizing E with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [wasmToEC, toCoreFrames, coreToEC, ih]

private theorem ecToWasm_toEC (fs : List WasmFrame) (E : EC) :
    ecToWasm (wasmToEC fs E) = ecToWasm E ++ fs := by
  induction fs generalizing E with
  | nil => simp [wasmToEC]
  | cons f fs ih =>
    cases f <;> simp [wasmToEC, ecToWasm, ih, List.append_assoc]

private theorem plugFrames_eq_core (fs : List WasmFrame) (e : Expr) :
    plugFrames fs e = corePlug (toCoreFrames fs) e := by
  simp [plugFrames, corePlug, wasmToEC_eq_core]

private theorem plugFrames_append (xs ys : List WasmFrame) (e : Expr) :
    plugFrames (xs ++ ys) e = plugFrames ys (plugFrames xs e) := by
  have happ : toCoreFrames (xs ++ ys) = toCoreFrames xs ++ toCoreFrames ys := by
    induction xs with
    | nil => rfl
    | cons f xs ih => cases f <;> simp [toCoreFrames, ih]
  rw [plugFrames_eq_core, happ, corePlug_append, ← plugFrames_eq_core, ← plugFrames_eq_core]

private theorem plugFrames_ecToWasm (E : EC) (e : Expr) :
    plugFrames (ecToWasm E) e = plug E e := by
  have hcore : toCoreFrames (ecToWasm E) = coreOfEC E := by
    have happ : ∀ xs ys, toCoreFrames (xs ++ ys) = toCoreFrames xs ++ toCoreFrames ys := by
      intro xs ys; induction xs with
      | nil => rfl
      | cons f xs ih => cases f <;> simp [toCoreFrames, ih]
    induction E with
    | hole => rfl
    | letC E k ih => simp [ecToWasm, coreOfEC, happ, ih, toCoreFrames]
    | handleC l s E r cs ih => simp [ecToWasm, coreOfEC, happ, ih, toCoreFrames]
  rw [plugFrames_eq_core, hcore, corePlug_ofEC]

private theorem wasmToEC_ecToWasm (E : EC) (inner : EC) :
    wasmToEC (ecToWasm E) inner = composeEC inner E := by
  have happ : ∀ xs ys, toCoreFrames (xs ++ ys) = toCoreFrames xs ++ toCoreFrames ys := by
    intro xs ys; induction xs with
    | nil => rfl
    | cons f xs ih => cases f <;> simp [toCoreFrames, ih]
  have hcore : toCoreFrames (ecToWasm E) = coreOfEC E := by
    induction E with
    | hole => rfl
    | letC E k ih => simp [ecToWasm, coreOfEC, happ, ih, toCoreFrames]
    | handleC l s E r cs ih => simp [ecToWasm, coreOfEC, happ, ih, toCoreFrames]
  rw [wasmToEC_eq_core, hcore, coreToEC_ofEC]

/-- Relation connecting a polymorphic configuration to a Wasm machine state. -/
def wasmRel (c : Conf) (w : WasmState) : Prop :=
  w.WellFormed ∧ plugFrames w.stack w.control.toExpr = c.e ∧ TableMatches w.table c.live c.next

/-- Small-step semantics for the structured Wasm/WasmFX backend. Administrative
steps are labeled `none`; operational steps carry `some act`. -/
inductive WasmStep (Sig : Nat → EffSig) : WasmState → Option Act → WasmState → Prop where
  | pushLet {e1 e2 stack tbl} :
      WasmStep Sig ⟨.eval (.letE e1 e2), stack, tbl⟩ none ⟨.eval e1, .blockLet e2 :: stack, tbl⟩
  | pushHandle {l s body ret cls stack tbl} :
      WasmStep Sig ⟨.eval (.handle l s body ret cls), stack, tbl⟩ none
        ⟨.eval body, .tryTag l s ret cls :: stack, tbl⟩
  | pushVal {v stack tbl} : IsVal v →
      WasmStep Sig ⟨.eval v, stack, tbl⟩ none ⟨.ret v, stack, tbl⟩
  | pushTrap {stack tbl} :
      WasmStep Sig ⟨.eval .abort, stack, tbl⟩ none ⟨.trap, stack, tbl⟩
  | popLetVal {v e2 stack tbl} : IsVal v →
      WasmStep Sig ⟨.ret v, .blockLet e2 :: stack, tbl⟩ (some .silent)
        ⟨.eval (subst 0 v e2), stack, tbl⟩
  | unwindLetTrap {e2 stack tbl} :
      WasmStep Sig ⟨.trap, .blockLet e2 :: stack, tbl⟩ (some .silent) ⟨.trap, stack, tbl⟩
  | popHandleVal {l s v ret cls stack tbl} : IsVal s → IsVal v →
      WasmStep Sig ⟨.ret v, .tryTag l s ret cls :: stack, tbl⟩ (some .silent)
        ⟨.eval (subst 0 v (subst 0 s ret)), stack, tbl⟩
  | unwindHandleTrap {l s ret cls stack tbl} :
      WasmStep Sig ⟨.trap, .tryTag l s ret cls :: stack, tbl⟩ (some .silent) ⟨.trap, stack, tbl⟩
  | wasmUnpackPair {a b e stack tbl} : IsVal a → IsVal b →
      WasmStep Sig ⟨.eval (.letPair (.pair a b) e), stack, tbl⟩ (some .silent)
        ⟨.eval (subst 0 a (subst 0 b e)), stack, tbl⟩
  | wasmBrIfZero {e1 e2 stack tbl} :
      WasmStep Sig ⟨.eval (.ifz (.natV 0) e1 e2), stack, tbl⟩ (some .silent) ⟨.eval e1, stack, tbl⟩
  | wasmBrIfNonzero {k e1 e2 stack tbl} :
      WasmStep Sig ⟨.eval (.ifz (.natV (k + 1)) e1 e2), stack, tbl⟩ (some .silent)
        ⟨.eval e2, stack, tbl⟩
  | wasmMint {stack tbl} :
      WasmStep Sig ⟨.eval .mint, stack, tbl⟩ (some (.mint tbl.size))
        ⟨.ret (.hdlV tbl.size), stack, tbl.push (some .hdl)⟩
  | wasmConsume {r stack tbl} : tbl[r]? = some (some .hdl) →
      WasmStep Sig ⟨.eval (.consume (.hdlV r)), stack, tbl⟩ (some (.consume r))
        ⟨.ret .unitV, stack, tbl.setIfInBounds r none⟩
  | wasmI64ArithOk {op a b c stack tbl} : checkedArithWord op a b = some c →
      WasmStep Sig ⟨.eval (.arith op (.natV a) (.natV b)), stack, tbl⟩ (some .silent)
        ⟨.ret (.natV c), stack, tbl⟩
  | wasmI64ArithTrap {op a b stack tbl} : checkedArithWord op a b = none →
      WasmStep Sig ⟨.eval (.arith op (.natV a) (.natV b)), stack, tbl⟩ (some .silent)
        ⟨.trap, stack, tbl⟩
  | wasmCapture {l o inner outer v s ret cls c tbl} :
      FramesFree l inner → IsVal v → IsVal s → nthC cls o = some c →
      WasmStep Sig ⟨.eval (.perform l o v), inner ++ (.tryTag l s ret cls :: outer), tbl⟩
        (some (.capture tbl.size (Sig l).q))
        ⟨.eval (subst 0 v (subst 0 s (subst 0 (.kontV tbl.size (kontBody l (wasmToEC inner .hole) ret cls)) c))),
          outer, tbl.push (some (.kont (Sig l).q))⟩
  | wasmResume {r body w s q stack tbl} :
      tbl[r]? = some (some (.kont q)) → IsVal w → IsVal s →
      WasmStep Sig ⟨.eval (.resume (.kontV r body) w s), stack, tbl⟩ (some (.resume r))
        ⟨.eval (subst 0 w (subst 0 s body)), stack, tbl.setIfInBounds r none⟩
  | wasmCallClos {v body w stack tbl} : IsVal v → IsVal w →
      WasmStep Sig ⟨.eval (.app (.clos v body) w), stack, tbl⟩ (some .silent)
        ⟨.eval (subst 0 v (subst 0 w body)), stack, tbl⟩
  | wasmCallFix {v body w stack tbl} : IsVal v → IsVal w →
      WasmStep Sig ⟨.eval (.app (.fixc v body) w), stack, tbl⟩ (some .silent)
        ⟨.eval (subst 0 (.fixc v body) (subst 0 v (subst 0 w body))), stack, tbl⟩
  | wasmEraseRowApp {v ρ stack tbl} : IsVal v →
      WasmStep Sig ⟨.eval (.rapp (.rlam v) ρ), stack, tbl⟩ (some .silent)
        ⟨.ret v, stack, tbl⟩
  | wasmMemGet {v p w stack tbl} : IsVal v → vAt v p = some w →
      WasmStep Sig ⟨.eval (.get v p), stack, tbl⟩ (some .silent)
        ⟨.ret (.pair w v), stack, tbl⟩
  | wasmMemSwap {v p b w v' stack tbl} :
      IsVal v → IsVal b → vAt v p = some w → vSet v p b = some v' →
      WasmStep Sig ⟨.eval (.swap v p b), stack, tbl⟩ (some .silent)
        ⟨.ret (.pair w v'), stack, tbl⟩
  | wasmMemSwap2 {v p q v' stack tbl} : IsVal v → swap2V v p q = some v' →
      WasmStep Sig ⟨.eval (.swap2 v p q), stack, tbl⟩ (some .silent)
        ⟨.ret v', stack, tbl⟩

/-- Multi-step Wasm execution collecting only operational `Act` labels. -/
inductive WasmSteps (Sig : Nat → EffSig) : WasmState → List Act → WasmState → Prop where
  | refl (w : WasmState) : WasmSteps Sig w [] w
  | admin {w1 w2 w3 acts} : WasmStep Sig w1 none w2 → WasmSteps Sig w2 acts w3 →
      WasmSteps Sig w1 acts w3
  | act {w1 a w2 w3 acts} : WasmStep Sig w1 (some a) w2 → WasmSteps Sig w2 acts w3 →
      WasmSteps Sig w1 (a :: acts) w3

def wasmTerminal (w : WasmState) : Prop :=
  w.stack = [] ∧ ((∃ v, w.control = .ret v ∧ IsVal v) ∨ w.control = .trap)

def wasmCompile (e : Expr) : WasmState := ⟨.eval e, [], #[]⟩

private theorem wasmSteps_trans {Sig : Nat → EffSig} {w1 w2 w3 : WasmState} {a b : List Act}
    (h1 : WasmSteps Sig w1 a w2) (h2 : WasmSteps Sig w2 b w3) : WasmSteps Sig w1 (a ++ b) w3 := by
  induction h1 with
  | refl => exact h2
  | admin hs _ ih => exact .admin hs (ih h2)
  | act hs _ ih => exact .act hs (ih h2)

theorem wasm_admin_focus {Sig : Nat → EffSig} (E : EC) (e : Expr)
    (stack : List WasmFrame) (tbl : Array (Option Ent)) :
    WasmSteps Sig ⟨.eval (plug E e), stack, tbl⟩ [] ⟨.eval e, ecToWasm E ++ stack, tbl⟩ := by
  induction E generalizing stack with
  | hole => exact .refl _
  | letC E e2 ih =>
    have h := ih (.blockLet e2 :: stack)
    simpa [ecToWasm, List.append_assoc, plug] using WasmSteps.admin WasmStep.pushLet h
  | handleC l s E r cs ih =>
    have h := ih (.tryTag l s r cs :: stack)
    simpa [ecToWasm, List.append_assoc, plug] using WasmSteps.admin WasmStep.pushHandle h

private theorem plugFrames_cons_let (e2 : Expr) (fs : List WasmFrame) (x : Expr) :
    plugFrames (.blockLet e2 :: fs) x = plug (wasmToEC fs .hole) (.letE x e2) := by
  change plugFrames ([.blockLet e2] ++ fs) x = _
  rw [plugFrames_append]; rfl

private theorem plugFrames_cons_handle (l : Nat) (s r cs : Expr) (fs : List WasmFrame) (x : Expr) :
    plugFrames (.tryTag l s r cs :: fs) x = plug (wasmToEC fs .hole) (.handle l s x r cs) := by
  change plugFrames ([.tryTag l s r cs] ++ fs) x = _
  rw [plugFrames_append]; rfl

private theorem isVal_vAt {u : Expr} {p : List Bool} {w : Expr}
    (hu : IsVal u) (hp : vAt u p = some w) : IsVal w := by
  induction p generalizing u with
  | nil => simp [vAt] at hp; subst hp; exact hu
  | cons b p ih =>
    cases u <;> cases b <;> simp [vAt] at hp
    · cases hu with | pair ha _ => exact ih ha hp
    · cases hu with | pair _ hc => exact ih hc hp

private theorem isVal_vSet {u x u' : Expr} {p : List Bool}
    (hu : IsVal u) (hx : IsVal x) (hp : vSet u p x = some u') : IsVal u' := by
  induction p generalizing u u' with
  | nil => simp [vSet] at hp; subst hp; exact hx
  | cons b p ih =>
    cases u <;> cases b <;> simp [vSet] at hp
    · cases hu with | pair ha hc =>
      obtain ⟨a', ha', heq⟩ := hp; subst heq; exact .pair (ih ha ha') hc
    · cases hu with | pair ha hc =>
      obtain ⟨c', hc', heq⟩ := hp; subst heq; exact .pair ha (ih hc hc')

private theorem isVal_xchg {u w : Expr} {p q : List Bool} {r : Expr × Expr}
    (hu : IsVal u) (hw : IsVal w) (hx : xchg u p w q = some r) : IsVal r.1 ∧ IsVal r.2 := by
  unfold xchg at hx
  cases h1 : vAt u p with
  | none => simp [h1] at hx
  | some a =>
    cases h2 : vAt w q with
    | none => simp [h1, h2] at hx
    | some b =>
      cases h3 : vSet u p b with
      | none => simp [h1, h2, h3] at hx
      | some u' =>
        cases h4 : vSet w q a with
        | none => simp [h1, h2, h3, h4] at hx
        | some w' =>
          simp [h1, h2, h3, h4] at hx
          subst hx
          exact ⟨isVal_vSet hu (isVal_vAt hw h2) h3, isVal_vSet hw (isVal_vAt hu h1) h4⟩

private theorem isVal_swap2V {u u' : Expr} {p q : List Bool}
    (hu : IsVal u) (hs : swap2V u p q = some u') : IsVal u' := by
  induction p generalizing u q u' with
  | nil => simp [swap2V] at hs
  | cons x p ih =>
    cases q with
    | nil => simp [swap2V] at hs
    | cons y q =>
      cases u with
      | pair a c =>
        cases hu with | pair ha hc =>
        simp only [swap2V] at hs
        by_cases hxy : x = y
        · subst hxy
          cases x with
          | false =>
            simp only [ite_true, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hs
            obtain ⟨a', ha', heq⟩ := hs; subst heq; exact .pair (ih ha ha') hc
          | true =>
            simp only [ite_true, Option.map_eq_some_iff] at hs
            obtain ⟨c', hc', heq⟩ := hs; subst heq; exact .pair ha (ih hc hc')
        · cases x with
          | false =>
            simp only [hxy, ite_false, Bool.false_eq_true, Option.map_eq_some_iff] at hs
            obtain ⟨r, hr, heq⟩ := hs; subst heq
            have ⟨h1, h2⟩ := isVal_xchg ha hc hr; exact .pair h1 h2
          | true =>
            simp only [hxy, ite_false, ite_true, Option.map_eq_some_iff] at hs
            obtain ⟨r, hr, heq⟩ := hs; subst heq
            have ⟨h1, h2⟩ := isVal_xchg hc ha hr; exact .pair h2 h1
      | _ => simp [swap2V] at hs

private theorem wasm_dispatch_head {Sig : Nat → EffSig} {e L n a e' L' n'}
    {stack : List WasmFrame} {tbl : Array (Option Ent)}
    (hd : Head Sig e L n a e' L' n') (ht : TableMatches tbl L n) :
    ∃ w', WasmSteps Sig ⟨.eval e, stack, tbl⟩ [a] w' ∧
      w'.WellFormed ∧ plugFrames w'.stack w'.control.toExpr = plugFrames stack e' ∧
      TableMatches w'.table L' n' := by
  cases hd with
  | letV hv =>
    refine ⟨⟨.eval _, stack, tbl⟩,
      .admin .pushLet (.admin (.pushVal hv) (.act (.popLetVal hv) (.refl _))),
      trivial, rfl, ht⟩
  | letAbort =>
    refine ⟨⟨.trap, stack, tbl⟩,
      .admin .pushLet (.admin .pushTrap (.act .unwindLetTrap (.refl _))),
      trivial, rfl, ht⟩
  | letPairV ha hb =>
    exact ⟨⟨.eval _, stack, tbl⟩, .act (.wasmUnpackPair ha hb) (.refl _), trivial, rfl, ht⟩
  | ifzZ =>
    exact ⟨⟨.eval _, stack, tbl⟩, .act .wasmBrIfZero (.refl _), trivial, rfl, ht⟩
  | ifzS =>
    exact ⟨⟨.eval _, stack, tbl⟩, .act .wasmBrIfNonzero (.refl _), trivial, rfl, ht⟩
  | mint =>
    have hsz : tbl.size = n := ht.1
    rw [← hsz]
    refine ⟨⟨.ret (.hdlV tbl.size), stack, tbl.push (some .hdl)⟩,
      .act .wasmMint (.refl _), .hdlV _, rfl,
      by simpa [hsz] using table_push_matches ht .hdl⟩
  | consume hlive =>
    have hlook := (table_lookup_iff ht .hdl).mpr hlive
    exact ⟨⟨.ret .unitV, stack, tbl.setIfInBounds _ none⟩,
      .act (.wasmConsume hlook) (.refl _), .unitV, rfl, table_clear_matches ht⟩
  | @arithOk op a b c _ _ hev =>
    have hok : checkedArithWord op a b = some c := by rw [checkedArithWord_exact]; exact hev
    exact ⟨⟨.ret (.natV c), stack, tbl⟩, .act (.wasmI64ArithOk hok) (.refl _), .natV c, rfl, ht⟩
  | @arithAbort op a b _ _ hev =>
    have hbad : checkedArithWord op a b = none := by rw [checkedArithWord_exact]; exact hev
    exact ⟨⟨.trap, stack, tbl⟩, .act (.wasmI64ArithTrap hbad) (.refl _), trivial, rfl, ht⟩
  | handleRet hs hv =>
    refine ⟨⟨.eval _, stack, tbl⟩,
      .admin .pushHandle (.admin (.pushVal hv) (.act (.popHandleVal hs hv) (.refl _))),
      trivial, rfl, ht⟩
  | handleAbort =>
    refine ⟨⟨.trap, stack, tbl⟩,
      .admin .pushHandle (.admin .pushTrap (.act .unwindHandleTrap (.refl _))),
      trivial, rfl, ht⟩
  | @capture l o E' v s ret cls c _ _ hfree hv hs hnth =>
    have hsz : tbl.size = n := ht.1
    rw [← hsz]
    have hfocus := wasm_admin_focus (Sig := Sig) E' (.perform l o v) (.tryTag l s ret cls :: stack) tbl
    have hfreeW : FramesFree l (ecToWasm E') := by
      unfold FramesFree
      rw [wasmToEC_ecToWasm, composeEC_hole_left]
      exact hfree
    have hstep := WasmStep.wasmCapture (Sig := Sig) (outer := stack) (ret := ret) (tbl := tbl) hfreeW hv hs hnth
    have hrun := wasmSteps_trans (.admin .pushHandle hfocus) (.act hstep (.refl _))
    have hcont : wasmToEC (ecToWasm E') .hole = E' := by
      rw [wasmToEC_ecToWasm, composeEC_hole_left]
    refine ⟨⟨.eval _, stack, tbl.push (some (.kont (Sig l).q))⟩, by simpa using hrun, trivial,
      by simp [WasmControl.toExpr, hcont],
      by simpa [hsz] using table_push_matches ht (.kont (Sig l).q)⟩
  | resume hlive hw hs =>
    have hlook := (table_lookup_iff ht (.kont _)).mpr hlive
    exact ⟨⟨.eval _, stack, tbl.setIfInBounds _ none⟩,
      .act (.wasmResume hlook hw hs) (.refl _), trivial, rfl, table_clear_matches ht⟩
  | app hv hw =>
    exact ⟨⟨.eval _, stack, tbl⟩, .act (.wasmCallClos hv hw) (.refl _), trivial, rfl, ht⟩
  | appFix hv hw =>
    exact ⟨⟨.eval _, stack, tbl⟩, .act (.wasmCallFix hv hw) (.refl _), trivial, rfl, ht⟩
  | rapp hv =>
    exact ⟨⟨.ret _, stack, tbl⟩, .act (.wasmEraseRowApp hv) (.refl _), hv, rfl, ht⟩
  | get hv hget =>
    exact ⟨⟨.ret (.pair _ _), stack, tbl⟩, .act (.wasmMemGet hv hget) (.refl _),
      .pair (isVal_vAt hv hget) hv, rfl, ht⟩
  | swap hv hb hget hset =>
    exact ⟨⟨.ret (.pair _ _), stack, tbl⟩, .act (.wasmMemSwap hv hb hget hset) (.refl _),
      .pair (isVal_vAt hv hget) (isVal_vSet hv hb hset), rfl, ht⟩
  | swap2 hv hsw =>
    exact ⟨⟨.ret _, stack, tbl⟩, .act (.wasmMemSwap2 hv hsw) (.refl _),
      isVal_swap2V hv hsw, rfl, ht⟩

private theorem head_plug_eval_cases {Sig : Nat → EffSig} {Em : EC} {redex ex L n a redex' L' n'}
    (hd : Head Sig redex L n a redex' L' n') (hred : redex = plug Em ex) :
    (Em = .hole ∧ ex = redex) ∨
      (∃ e2, Em = .letC .hole e2 ∧ redex = .letE ex e2 ∧ (IsVal ex ∨ ex = .abort)) ∨
      (∃ l s r cs, Em = .handleC l s .hole r cs ∧ redex = .handle l s ex r cs ∧
        (IsVal ex ∨ ex = .abort)) ∨
      (∃ l o v s E_out E_in ret cls c,
        Em = .handleC l s E_out ret cls ∧
        redex = .handle l s (plug (composeEC E_in E_out) (.perform l o v)) ret cls ∧
        ex = plug E_in (.perform l o v) ∧
        (composeEC E_in E_out).Free (.user l) ∧
        IsVal v ∧ IsVal s ∧ nthC cls o = some c ∧
        a = .capture n (Sig l).q ∧
        redex' = subst 0 v (subst 0 s
          (subst 0 (.kontV n (kontBody l (composeEC E_in E_out) ret cls)) c)) ∧
        L' = L.set n (some (.kont (Sig l).q)) ∧ n' = n + 1) := by
  cases Em with
  | hole => exact Or.inl ⟨rfl, hred.symm⟩
  | letC E2 e2 =>
    cases hd with
    | letV hv =>
      cases E2 with
      | hole =>
        simp only [plug, Expr.letE.injEq] at hred
        obtain ⟨hx, he2⟩ := hred; subst hx; subst he2
        exact Or.inr (Or.inl ⟨_, rfl, rfl, Or.inl hv⟩)
      | letC _ _ =>
        simp only [plug, Expr.letE.injEq] at hred
        obtain ⟨h1, _⟩ := hred; rw [h1] at hv; cases hv
      | handleC _ _ _ _ _ =>
        simp only [plug, Expr.letE.injEq] at hred
        obtain ⟨h1, _⟩ := hred; rw [h1] at hv; cases hv
    | letAbort =>
      cases E2 with
      | hole =>
        simp only [plug, Expr.letE.injEq] at hred
        obtain ⟨hx, he2⟩ := hred; subst hx; subst he2
        exact Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr rfl⟩)
      | letC _ _ => simp [plug] at hred
      | handleC _ _ _ _ _ => simp [plug] at hred
    | _ => simp [plug] at hred
  | handleC l s E_out ret cls =>
    cases hd with
    | handleRet hs hv =>
      cases E_out with
      | hole =>
        simp only [plug, Expr.handle.injEq] at hred
        obtain ⟨hl, hs', hx, hr, hcs⟩ := hred; subst hl; subst hs'; subst hx; subst hr; subst hcs
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, Or.inl hv⟩))
      | letC _ _ =>
        simp only [plug, Expr.handle.injEq] at hred
        obtain ⟨_, _, h1, _, _⟩ := hred; rw [h1] at hv; cases hv
      | handleC _ _ _ _ _ =>
        simp only [plug, Expr.handle.injEq] at hred
        obtain ⟨_, _, h1, _, _⟩ := hred; rw [h1] at hv; cases hv
    | handleAbort =>
      cases E_out with
      | hole =>
        simp only [plug, Expr.handle.injEq] at hred
        obtain ⟨hl, hs', hx, hr, hcs⟩ := hred; subst hl; subst hs'; subst hx; subst hr; subst hcs
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, Or.inr rfl⟩))
      | letC _ _ => simp [plug] at hred
      | handleC _ _ _ _ _ => simp [plug] at hred
    | @capture l0 o E' v s0 ret0 cls0 c0 _ _ hfree hv hs hnth =>
      simp only [plug, Expr.handle.injEq] at hred
      obtain ⟨hl, hs', hp, hr, hcs⟩ := hred
      subst hl; subst hs'; subst hr; subst hcs
      rcases ec_plug_split E' E_out (.perform l0 o v) ex hp with
        ⟨E_mid, hEm, hperf⟩ | ⟨E_in, hEin, hex⟩
      · cases E_mid with
        | hole =>
          rw [composeEC_hole_left] at hEm
          subst hEm
          simp only [plug] at hperf
          subst hperf
          refine Or.inr (Or.inr (Or.inr ⟨l0, o, v, s0, E_out, .hole, ret0, cls0, c0,
            rfl, by rw [composeEC_hole_left], rfl, by rwa [composeEC_hole_left],
            hv, hs, hnth, rfl, by rw [composeEC_hole_left], rfl, rfl⟩))
        | letC _ _ => simp [plug] at hperf
        | handleC _ _ _ _ _ => simp [plug] at hperf
      · subst hEin
        refine Or.inr (Or.inr (Or.inr ⟨l0, o, v, s0, E_out, E_in, ret0, cls0, c0,
          rfl, by rw [plug_composeEC, ← hex], hex, hfree, hv, hs, hnth, rfl, rfl, rfl, rfl⟩))
    | _ => simp [plug] at hred

private theorem plug_not_val_or_abort {E : EC} {e : Expr}
    (hne : ¬ IsVal e ∧ e ≠ .abort) : ¬ IsVal (plug E e) ∧ plug E e ≠ .abort := by
  cases E with
  | hole => exact hne
  | letC _ _ =>
    constructor
    · intro hv; simp only [plug] at hv; cases hv
    · intro ha; simp [plug] at ha
  | handleC _ _ _ _ _ =>
    constructor
    · intro hv; simp only [plug] at hv; cases hv
    · intro ha; simp [plug] at ha

private theorem ecToWasm_composeEC (E_in E_out : EC) :
    ecToWasm (composeEC E_in E_out) = ecToWasm E_in ++ ecToWasm E_out := by
  induction E_out with
  | hole => simp [composeEC, ecToWasm]
  | letC E' k ih => simp [composeEC, ecToWasm, ih, List.append_assoc]
  | handleC l' s' E' r' cs' ih => simp [composeEC, ecToWasm, ih, List.append_assoc]

private theorem ecToWasm_eq_stack (stack : List WasmFrame) (E : EC) (Em : EC)
    (h : wasmToEC stack .hole = composeEC Em E) :
    stack = ecToWasm Em ++ ecToWasm E := by
  have h1 := congrArg ecToWasm h
  simp only [ecToWasm_toEC, ecToWasm, List.nil_append] at h1
  exact h1.trans (ecToWasm_composeEC Em E)

theorem wasm_step_forward {Sig : Nat → EffSig} {before after : Conf} {a : Act} {w : WasmState}
    (rel : wasmRel before w) (step : Step Sig before a after) :
    ∃ w', WasmSteps Sig w [a] w' ∧ wasmRel after w' := by
  obtain ⟨hwf, heq, ht⟩ := rel
  cases step with
  | @ctx redex L n act redex' L' n' E hd =>
    obtain ⟨ctl, stack, tbl⟩ := w
    simp only [WasmState.WellFormed] at hwf
    simp only [plugFrames] at heq
    rcases ec_plug_split E (wasmToEC stack .hole) redex ctl.toExpr heq.symm with
      ⟨Em, hEm, hred⟩ | ⟨Em, hEm, hctl⟩
    · have hst := ecToWasm_eq_stack stack E Em hEm
      subst hst
      cases ctl with
      | eval ex =>
        rcases head_plug_eval_cases hd hred with
          ⟨hEmH, hex⟩ |
          ⟨e2, hEmL, hredEq, _⟩ |
          ⟨l, s, r, cs, hEmH, hredEq, hva⟩ |
          ⟨l, o, v, s, E_out, E_in, ret, cls, c, hEmH, _, hex, hfree, hv, hs, hnth, ha, hr', hL', hn'⟩
        · subst hEmH; subst hex
          obtain ⟨w', hrun, hwf', hplug', ht'⟩ := wasm_dispatch_head (stack := ecToWasm E) hd ht
          refine ⟨w', by simpa [ecToWasm, WasmControl.toExpr] using hrun, hwf', ?_, ht'⟩
          simpa [ecToWasm, plugFrames_ecToWasm] using hplug'
        · subst hEmL; subst hredEq
          cases hd with
          | letV hv =>
            refine ⟨⟨.eval (subst 0 ex e2), ecToWasm E, tbl⟩,
              .admin (.pushVal hv) (.act (.popLetVal hv) (.refl _)), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | letAbort =>
            refine ⟨⟨.trap, ecToWasm E, tbl⟩,
              .admin .pushTrap (.act .unwindLetTrap (.refl _)), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
        · subst hEmH; subst hredEq
          cases hd with
          | handleRet hs hv =>
            refine ⟨⟨.eval (subst 0 ex (subst 0 s r)), ecToWasm E, tbl⟩,
              .admin (.pushVal hv) (.act (.popHandleVal hs hv) (.refl _)), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | handleAbort =>
            refine ⟨⟨.trap, ecToWasm E, tbl⟩,
              .admin .pushTrap (.act .unwindHandleTrap (.refl _)), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | @capture _ o0 E0 v0 _ _ _ _ _ _ _ _ _ _ =>
            have hnv := plug_not_val_or_abort (E := E0) (e := .perform l o0 v0)
              (And.intro (fun h => by cases h) (fun h => by cases h))
            exact False.elim (hva.elim hnv.1 hnv.2)
        · subst hEmH; subst ha; subst hr'; subst hL'; subst hn'
          have hfocus := wasm_admin_focus (Sig := Sig) E_in (.perform l o v)
            (ecToWasm E_out ++ .tryTag l s ret cls :: ecToWasm E) tbl
          rw [← hex] at hfocus
          have hstackShape :
              ecToWasm E_in ++ (ecToWasm E_out ++ .tryTag l s ret cls :: ecToWasm E) =
                (ecToWasm E_in ++ ecToWasm E_out) ++ (.tryTag l s ret cls :: ecToWasm E) := by
            simp [List.append_assoc]
          have hcont : wasmToEC (ecToWasm E_in ++ ecToWasm E_out) .hole = composeEC E_in E_out := by
            rw [← ecToWasm_composeEC, wasmToEC_ecToWasm, composeEC_hole_left]
          have hfreeW : FramesFree l (ecToWasm E_in ++ ecToWasm E_out) := by
            unfold FramesFree; rw [hcont]; exact hfree
          have hcap := WasmStep.wasmCapture (Sig := Sig) (outer := ecToWasm E) (ret := ret) (tbl := tbl)
            hfreeW hv hs hnth
          rw [← hstackShape] at hcap
          have hsz : tbl.size = n := ht.1
          have hrun := wasmSteps_trans hfocus (.act hcap (.refl _))
          have hstEq : ecToWasm (.handleC l s E_out ret cls) ++ ecToWasm E =
              ecToWasm E_out ++ .tryTag l s ret cls :: ecToWasm E := by
            simp [ecToWasm, List.append_assoc]
          simp only [WasmControl.toExpr] at hrun
          rw [List.nil_append, hsz, hcont, ← hstEq] at hrun
          exact ⟨_, hrun, trivial, plugFrames_ecToWasm E _, table_push_matches ht (.kont (Sig l).q)⟩
      | ret v =>
        rcases head_plug_val_or_abort hd hred (Or.inl hwf) with
          ⟨_, hv⟩ | ⟨e2, hEmL, hredEq⟩ | ⟨l, s, r, cs, hEmH, hredEq⟩
        · exact False.elim ((head_not_val hd).1 (hv ▸ hwf))
        · subst hEmL; subst hredEq
          cases hd with
          | letV hv =>
            refine ⟨⟨.eval (subst 0 v e2), ecToWasm E, tbl⟩,
              .act (.popLetVal hv) (.refl _), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | letAbort => cases hwf
        · subst hEmH; subst hredEq
          cases hd with
          | handleRet hs hv =>
            refine ⟨⟨.eval (subst 0 v (subst 0 s r)), ecToWasm E, tbl⟩,
              .act (.popHandleVal hs hv) (.refl _), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | handleAbort => cases hwf
          | @capture _ o0 E0 v0 _ _ _ _ _ _ _ _ _ _ =>
            exact False.elim ((plug_not_val_or_abort (E := E0) (e := .perform l o0 v0)
              (And.intro (fun h => by cases h) (fun h => by cases h))).1 hwf)
      | trap =>
        rcases head_plug_val_or_abort hd hred (Or.inr rfl) with
          ⟨_, ha⟩ | ⟨e2, hEmL, hredEq⟩ | ⟨l, s, r, cs, hEmH, hredEq⟩
        · exact False.elim ((head_not_val hd).2 ha)
        · subst hEmL; subst hredEq
          cases hd with
          | letAbort =>
            refine ⟨⟨.trap, ecToWasm E, tbl⟩,
              .act .unwindLetTrap (.refl _), trivial, ?_, ht⟩
            simp [WasmControl.toExpr, plugFrames_ecToWasm]
          | letV hv => cases hv
        · subst hEmH; subst hredEq
          have hinv : ∀ {y : Expr}, y = .handle l s .abort r cs →
              Head Sig y L n a redex' L' n' →
              a = .silent ∧ redex' = .abort ∧ L' = L ∧ n' = n := by
            intro y hy hhd
            cases hhd with
            | handleAbort => exact ⟨rfl, rfl, rfl, rfl⟩
            | handleRet _ hv =>
              simp only [Expr.handle.injEq] at hy
              rw [hy.2.2.1] at hv; cases hv
            | @capture _ o0 E0 v0 _ _ _ _ _ _ _ _ _ _ =>
              simp only [Expr.handle.injEq] at hy
              exact False.elim ((plug_not_val_or_abort (E := E0) (e := .perform _ o0 v0)
                (And.intro (fun h => by cases h) (fun h => by cases h))).2 hy.2.2.1)
            | _ => simp at hy
          have ⟨ha', hr', hL', hn'⟩ := hinv rfl hd
          subst ha'; subst hr'; subst hL'; subst hn'
          refine ⟨⟨.trap, ecToWasm E, tbl⟩,
            .act .unwindHandleTrap (.refl _), trivial, ?_, ht⟩
          simp [WasmControl.toExpr, plugFrames_ecToWasm]
    · cases ctl with
      | eval ex =>
        have hfocus := wasm_admin_focus (Sig := Sig) Em redex stack tbl
        rw [← hctl] at hfocus
        obtain ⟨w', hrun, hwf', hplug', ht'⟩ := wasm_dispatch_head (stack := ecToWasm Em ++ stack) hd ht
        have hstackEq : plugFrames (ecToWasm Em ++ stack) redex' = plug E redex' := by
          rw [plugFrames_append, plugFrames_ecToWasm, hEm, plug_composeEC]; rfl
        exact ⟨w', by simpa [WasmControl.toExpr] using wasmSteps_trans hfocus hrun, hwf', hplug'.trans hstackEq, ht'⟩
      | ret v =>
        simp only [WasmControl.toExpr] at hctl
        rw [hctl] at hwf
        exact False.elim ((plug_not_val_or_abort (head_not_val hd)).1 hwf)
      | trap =>
        simp only [WasmControl.toExpr] at hctl
        exact False.elim ((plug_not_val_or_abort (head_not_val hd)).2 hctl.symm)

theorem wasm_steps_forward {Sig : Nat → EffSig} {before after : Conf} {actions : List Act}
    {w : WasmState} (rel : wasmRel before w) (steps : Steps Sig before actions after) :
    ∃ w', WasmSteps Sig w actions w' ∧ wasmRel after w' := by
  induction steps generalizing w with
  | refl => exact ⟨w, .refl w, rel⟩
  | cons s _ ih =>
    obtain ⟨w1, h1, rel1⟩ := wasm_step_forward rel s
    obtain ⟨w2, h2, rel2⟩ := ih rel1
    exact ⟨w2, by simpa using wasmSteps_trans h1 h2, rel2⟩

private theorem wasm_admin_preserves {Sig : Nat → EffSig} {c : Conf} {w w' : WasmState}
    (rel : wasmRel c w) (step : WasmStep Sig w none w') : wasmRel c w' := by
  obtain ⟨hwf, heq, ht⟩ := rel
  cases step with
  | pushLet =>
    refine ⟨trivial, ?_, ht⟩
    change plugFrames (.blockLet _ :: _) _ = _
    rw [plugFrames_cons_let]; exact heq
  | pushHandle =>
    refine ⟨trivial, ?_, ht⟩
    change plugFrames (.tryTag _ _ _ _ :: _) _ = _
    rw [plugFrames_cons_handle]; exact heq
  | pushVal hv => exact ⟨hv, heq, ht⟩
  | pushTrap => exact ⟨trivial, heq, ht⟩

private theorem wasm_act_backward {Sig : Nat → EffSig} {c : Conf} {a : Act} {w w' : WasmState}
    (rel : wasmRel c w) (step : WasmStep Sig w (some a) w') :
    ∃ c', Step Sig c a c' ∧ wasmRel c' w' := by
  obtain ⟨_, heq, ht⟩ := rel
  obtain ⟨e, live, next⟩ := c
  simp only at heq ht
  cases step with
  | popLetVal hv =>
    rw [plugFrames_cons_let] at heq
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.letV hv), trivial, rfl, ht⟩
  | unwindLetTrap =>
    rw [plugFrames_cons_let] at heq
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) .letAbort, trivial, rfl, ht⟩
  | popHandleVal hs hv =>
    rw [plugFrames_cons_handle] at heq
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.handleRet hs hv), trivial, rfl, ht⟩
  | unwindHandleTrap =>
    rw [plugFrames_cons_handle] at heq
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) .handleAbort, trivial, rfl, ht⟩
  | wasmUnpackPair ha hb =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.letPairV ha hb), trivial, rfl, ht⟩
  | wasmBrIfZero =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) .ifzZ, trivial, rfl, ht⟩
  | wasmBrIfNonzero =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) .ifzS, trivial, rfl, ht⟩
  | wasmMint =>
    have hsz : _ = next := ht.1
    subst heq
    rw [hsz]
    refine ⟨_, .ctx (wasmToEC _ .hole) .mint, .hdlV _, rfl,
      by simpa [hsz] using table_push_matches ht .hdl⟩
  | wasmConsume hlook =>
    have hlive := (table_lookup_iff ht .hdl).mp hlook
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.consume hlive), .unitV, rfl, table_clear_matches ht⟩
  | wasmI64ArithOk hok =>
    rw [checkedArithWord_exact] at hok
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.arithOk hok), .natV _, rfl, ht⟩
  | wasmI64ArithTrap hbad =>
    rw [checkedArithWord_exact] at hbad
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.arithAbort hbad), trivial, rfl, ht⟩
  | @wasmCapture l o inner outer v s ret cls c0 tbl hfree hv hs hnth =>
    have hsz : tbl.size = next := ht.1
    simp only [WasmControl.toExpr] at heq
    rw [plugFrames_append, plugFrames_cons_handle] at heq
    subst heq
    rw [hsz]
    refine ⟨_, .ctx (wasmToEC outer .hole) (.capture hfree hv hs hnth), trivial,
      rfl,
      by simpa [hsz] using table_push_matches ht (.kont (Sig l).q)⟩
  | wasmResume hlook hw hs =>
    have hlive := (table_lookup_iff ht (.kont _)).mp hlook
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.resume hlive hw hs), trivial, rfl, table_clear_matches ht⟩
  | wasmCallClos hv hw =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.app hv hw), trivial, rfl, ht⟩
  | wasmCallFix hv hw =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.appFix hv hw), trivial, rfl, ht⟩
  | wasmEraseRowApp hv =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.rapp hv), hv, rfl, ht⟩
  | wasmMemGet hv hget =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.get hv hget), .pair (isVal_vAt hv hget) hv, rfl, ht⟩
  | wasmMemSwap hv hb hget hset =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.swap hv hb hget hset),
      .pair (isVal_vAt hv hget) (isVal_vSet hv hb hset), rfl, ht⟩
  | wasmMemSwap2 hv hsw =>
    subst heq
    exact ⟨_, .ctx (wasmToEC _ .hole) (.swap2 hv hsw), isVal_swap2V hv hsw, rfl, ht⟩

theorem wasm_steps_backward {Sig : Nat → EffSig} {before : Conf} {w w' : WasmState}
    {actions : List Act} (rel : wasmRel before w) (steps : WasmSteps Sig w actions w') :
    ∃ after, Steps Sig before actions after ∧ wasmRel after w' := by
  induction steps generalizing before with
  | refl => exact ⟨before, .refl before, rel⟩
  | admin hs _ ih => exact ih (wasm_admin_preserves rel hs)
  | act hs _ ih =>
    obtain ⟨mid, hm, rel1⟩ := wasm_act_backward rel hs
    obtain ⟨after, ha, rel2⟩ := ih rel1
    exact ⟨after, .cons hm ha, rel2⟩

theorem wasm_terminal_reflects {c : Conf} {w : WasmState}
    (rel : wasmRel c w) (term : wasmTerminal w) : IsVal c.e ∨ c.e = .abort := by
  obtain ⟨_, heq, _⟩ := rel
  obtain ⟨hstack, hctl⟩ := term
  rw [hstack] at heq
  rcases hctl with ⟨v, hv, hisv⟩ | htrap
  · rw [hv] at heq; exact Or.inl (by simpa [plugFrames, wasmToEC, WasmControl.toExpr, plug] using heq ▸ hisv)
  · rw [htrap] at heq; exact Or.inr (by simpa [plugFrames, wasmToEC, WasmControl.toExpr, plug] using heq.symm)

/-- Concrete `BackendSimulation` for the structured-stack Wasm/WasmFX backend. -/
def wasmSimulation (Sig : Nat → EffSig) : BackendSimulation Sig WasmState where
  BSteps := WasmSteps Sig
  R := wasmRel
  terminal := wasmTerminal
  forward := wasm_steps_forward
  backward := wasm_steps_backward
  terminal_reflects := wasm_terminal_reflects

theorem wasmCompile_rel (e : Expr) : wasmRel ⟨e, RCtx.empty, 0⟩ (wasmCompile e) :=
  ⟨trivial, rfl, empty_table_matches⟩

theorem wasm_erasure_trace_equivalence {Sig : Nat → EffSig} {instrument : Instrumentation}
    (e : Expr) (pending : List CheckedGhost) (actions : List Act) :
    (∃ after, AnnotatedSteps Sig instrument ⟨⟨e, RCtx.empty, 0⟩, pending⟩ actions ⟨after, []⟩) ↔
      (∃ wAfter, WasmSteps Sig (wasmCompile e) actions wAfter) :=
  backend_erasure_trace_equivalence (wasmSimulation Sig) (wasmCompile_rel e) pending actions

theorem wasm_annotated_linear_exhaustion {Sig : Nat → EffSig} (instrument : Instrumentation)
    {expression : Expr} {ty : Ty} {row : Row}
    (typed : HasType Sig Ctx.empty RCtx.empty expression ty .copy row)
    (closed : ∀ label, Label.user label ∉ row)
    {wEnd : WasmState} {actions : List Act}
    (run : WasmSteps Sig (wasmCompile expression) actions wEnd)
    (done : wasmTerminal wEnd) (pending : List CheckedGhost) :
    (∀ resource, (Act.mint resource ∈ actions ∨ Act.capture resource .linear ∈ actions) →
      relCount resource actions = 1) ∧
    (∀ r, Act.mint r ∈ actions →
      actions.count (.consume r) = 1 ∧ actions.count (.resume r) = 0) ∧
    (∀ r, Act.capture r .linear ∈ actions →
      actions.count (.resume r) = 1 ∧ actions.count (.consume r) = 0) :=
  backend_annotated_linear_exhaustion instrument (wasmSimulation Sig) typed closed
    (wasmCompile_rel expression) run done pending

theorem wasm_recursive_count_with_ghosts :
    ∃ wAfter, WasmSteps exSig (wasmCompile (.app countF (.natV 1)))
      (List.replicate 6 .silent) wAfter :=
  (wasm_erasure_trace_equivalence (Sig := exSig) (instrument := everyStep)
    (.app countF (.natV 1)) [resourceGhost] (List.replicate 6 .silent)).mp
    ⟨_, recursive_count_with_ghosts⟩

theorem wasm_stateful_handler_with_ghosts :
    ∃ wAfter, WasmSteps exSig (wasmCompile stHandler) stActs wAfter :=
  (wasm_erasure_trace_equivalence (Sig := exSig) (instrument := everyStep)
    stHandler [resourceGhost] stActs).mp
    ⟨_, (stateful_handler_with_ghosts).choose_spec.choose_spec⟩

end WasmBackend

/-! ## Native register, spill-frame, and parked-fiber backend simulation -/

namespace NativeBackend

/-- Native execution accumulator: instruction stream, return register `x0`/`rax`,
or a latched hardware/handler fault. -/
inductive NativeAcc : Type where
  | exec (e : Expr)
  | regX0 (v : Expr)
  | hwFault

def NativeAcc.toExpr : NativeAcc → Expr
  | .exec e => e
  | .regX0 v => v
  | .hwFault => .abort

/-- Native stack frame: a caller continuation spill slot or a parked fiber
handler descriptor with state slot, return entry, and dispatch table. -/
inductive NativeFrame : Type where
  | spillCont (cont : Expr)
  | parkedHandler (label : Nat) (stateSlot : Expr) (retCode : Expr) (dispatchTable : Expr)

/-- Concrete native machine state: accumulator, call/fiber frame stack, and
word-indexed live descriptor heap. -/
structure NativeState where
  acc : NativeAcc
  frames : List NativeFrame
  descriptors : Array (Option Ent)

def NativeState.WellFormed (n : NativeState) : Prop :=
  match n.acc with
  | .regX0 v => IsVal v
  | _ => True

private def framesToWasm : List NativeFrame → List WasmBackend.WasmFrame
  | [] => []
  | .spillCont k :: fs => .blockLet k :: framesToWasm fs
  | .parkedHandler l s r cs :: fs => .tryTag l s r cs :: framesToWasm fs

private def wasmToNative : List WasmBackend.WasmFrame → List NativeFrame
  | [] => []
  | .blockLet k :: fs => .spillCont k :: wasmToNative fs
  | .tryTag l s r cs :: fs => .parkedHandler l s r cs :: wasmToNative fs

private def accToWasm : NativeAcc → WasmBackend.WasmControl
  | .exec e => .eval e
  | .regX0 v => .ret v
  | .hwFault => .trap

private def wasmToAcc : WasmBackend.WasmControl → NativeAcc
  | .eval e => .exec e
  | .ret v => .regX0 v
  | .trap => .hwFault

def nativeToEC (frames : List NativeFrame) (E : EC) : EC :=
  WasmBackend.wasmToEC (framesToWasm frames) E

def ecToNative (E : EC) : List NativeFrame :=
  wasmToNative (WasmBackend.ecToWasm E)

def plugNative (frames : List NativeFrame) (e : Expr) : Expr :=
  plug (nativeToEC frames .hole) e

def NativeFramesFree (l : Nat) (frames : List NativeFrame) : Prop :=
  (nativeToEC frames .hole).Free (.user l)

private def toWasmState (n : NativeState) : WasmBackend.WasmState :=
  ⟨accToWasm n.acc, framesToWasm n.frames, n.descriptors⟩

private def ofWasmState (w : WasmBackend.WasmState) : NativeState :=
  ⟨wasmToAcc w.control, wasmToNative w.stack, w.table⟩

private theorem framesToWasm_inv (fs : List NativeFrame) : wasmToNative (framesToWasm fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [framesToWasm, wasmToNative, ih]

private theorem wasmToNative_inv (fs : List WasmBackend.WasmFrame) :
    framesToWasm (wasmToNative fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [framesToWasm, wasmToNative, ih]

private theorem toWasm_ofWasm (w : WasmBackend.WasmState) : toWasmState (ofWasmState w) = w := by
  cases w with | mk ctl stack tbl =>
  cases ctl <;> simp [toWasmState, ofWasmState, accToWasm, wasmToAcc, wasmToNative_inv]

private theorem ofWasm_toWasm (n : NativeState) : ofWasmState (toWasmState n) = n := by
  cases n with | mk acc frames desc =>
  cases acc <;> simp [toWasmState, ofWasmState, accToWasm, wasmToAcc, framesToWasm_inv]

/-- Relation connecting a polymorphic configuration to a native machine state. -/
def nativeRel (c : Conf) (n : NativeState) : Prop :=
  n.WellFormed ∧ plugNative n.frames n.acc.toExpr = c.e ∧ TableMatches n.descriptors c.live c.next

/-- Native small-step semantics over return register `x0`, spill frames, parked
fiber handlers, descriptor heap, and 64-bit word ALU checks. -/
inductive NativeStep (Sig : Nat → EffSig) : NativeState → Option Act → NativeState → Prop where
  | allocSpill {e1 e2 frames desc} :
      NativeStep Sig ⟨.exec (.letE e1 e2), frames, desc⟩ none
        ⟨.exec e1, .spillCont e2 :: frames, desc⟩
  | installFiberHandler {l s body ret cls frames desc} :
      NativeStep Sig ⟨.exec (.handle l s body ret cls), frames, desc⟩ none
        ⟨.exec body, .parkedHandler l s ret cls :: frames, desc⟩
  | loadRegX0 {v frames desc} : IsVal v →
      NativeStep Sig ⟨.exec v, frames, desc⟩ none ⟨.regX0 v, frames, desc⟩
  | latchFault {frames desc} :
      NativeStep Sig ⟨.exec .abort, frames, desc⟩ none ⟨.hwFault, frames, desc⟩
  | resumeSpill {v e2 frames desc} : IsVal v →
      NativeStep Sig ⟨.regX0 v, .spillCont e2 :: frames, desc⟩ (some .silent)
        ⟨.exec (subst 0 v e2), frames, desc⟩
  | unwindSpillFault {e2 frames desc} :
      NativeStep Sig ⟨.hwFault, .spillCont e2 :: frames, desc⟩ (some .silent)
        ⟨.hwFault, frames, desc⟩
  | exitFiberHandler {l s v ret cls frames desc} : IsVal s → IsVal v →
      NativeStep Sig ⟨.regX0 v, .parkedHandler l s ret cls :: frames, desc⟩ (some .silent)
        ⟨.exec (subst 0 v (subst 0 s ret)), frames, desc⟩
  | unwindHandlerFault {l s ret cls frames desc} :
      NativeStep Sig ⟨.hwFault, .parkedHandler l s ret cls :: frames, desc⟩ (some .silent)
        ⟨.hwFault, frames, desc⟩
  | unpackStruct {a b e frames desc} : IsVal a → IsVal b →
      NativeStep Sig ⟨.exec (.letPair (.pair a b) e), frames, desc⟩ (some .silent)
        ⟨.exec (subst 0 a (subst 0 b e)), frames, desc⟩
  | branchZero {e1 e2 frames desc} :
      NativeStep Sig ⟨.exec (.ifz (.natV 0) e1 e2), frames, desc⟩ (some .silent)
        ⟨.exec e1, frames, desc⟩
  | branchNonzero {k e1 e2 frames desc} :
      NativeStep Sig ⟨.exec (.ifz (.natV (k + 1)) e1 e2), frames, desc⟩ (some .silent)
        ⟨.exec e2, frames, desc⟩
  | mintHandle {frames desc} :
      NativeStep Sig ⟨.exec .mint, frames, desc⟩ (some (.mint desc.size))
        ⟨.regX0 (.hdlV desc.size), frames, desc.push (some .hdl)⟩
  | releaseHandle {r frames desc} : desc[r]? = some (some .hdl) →
      NativeStep Sig ⟨.exec (.consume (.hdlV r)), frames, desc⟩ (some (.consume r))
        ⟨.regX0 .unitV, frames, desc.setIfInBounds r none⟩
  | aluOk {op a b c frames desc} : checkedArithWord op a b = some c →
      NativeStep Sig ⟨.exec (.arith op (.natV a) (.natV b)), frames, desc⟩ (some .silent)
        ⟨.regX0 (.natV c), frames, desc⟩
  | aluFault {op a b frames desc} : checkedArithWord op a b = none →
      NativeStep Sig ⟨.exec (.arith op (.natV a) (.natV b)), frames, desc⟩ (some .silent)
        ⟨.hwFault, frames, desc⟩
  | captureFiber {l o inner outer v s ret cls c desc} :
      NativeFramesFree l inner → IsVal v → IsVal s → nthC cls o = some c →
      NativeStep Sig ⟨.exec (.perform l o v), inner ++ (.parkedHandler l s ret cls :: outer), desc⟩
        (some (.capture desc.size (Sig l).q))
        ⟨.exec (subst 0 v (subst 0 s (subst 0 (.kontV desc.size (kontBody l (nativeToEC inner .hole) ret cls)) c))),
          outer, desc.push (some (.kont (Sig l).q))⟩
  | switchFiber {r body w s q frames desc} :
      desc[r]? = some (some (.kont q)) → IsVal w → IsVal s →
      NativeStep Sig ⟨.exec (.resume (.kontV r body) w s), frames, desc⟩ (some (.resume r))
        ⟨.exec (subst 0 w (subst 0 s body)), frames, desc.setIfInBounds r none⟩
  | callClosure {v body w frames desc} : IsVal v → IsVal w →
      NativeStep Sig ⟨.exec (.app (.clos v body) w), frames, desc⟩ (some .silent)
        ⟨.exec (subst 0 v (subst 0 w body)), frames, desc⟩
  | callFix {v body w frames desc} : IsVal v → IsVal w →
      NativeStep Sig ⟨.exec (.app (.fixc v body) w), frames, desc⟩ (some .silent)
        ⟨.exec (subst 0 (.fixc v body) (subst 0 v (subst 0 w body))), frames, desc⟩
  | eraseRowInst {v ρ frames desc} : IsVal v →
      NativeStep Sig ⟨.exec (.rapp (.rlam v) ρ), frames, desc⟩ (some .silent)
        ⟨.regX0 v, frames, desc⟩
  | loadField {v p w frames desc} : IsVal v → vAt v p = some w →
      NativeStep Sig ⟨.exec (.get v p), frames, desc⟩ (some .silent)
        ⟨.regX0 (.pair w v), frames, desc⟩
  | swapField {v p b w v' frames desc} :
      IsVal v → IsVal b → vAt v p = some w → vSet v p b = some v' →
      NativeStep Sig ⟨.exec (.swap v p b), frames, desc⟩ (some .silent)
        ⟨.regX0 (.pair w v'), frames, desc⟩
  | swapFields {v p q v' frames desc} : IsVal v → swap2V v p q = some v' →
      NativeStep Sig ⟨.exec (.swap2 v p q), frames, desc⟩ (some .silent)
        ⟨.regX0 v', frames, desc⟩

inductive NativeSteps (Sig : Nat → EffSig) : NativeState → List Act → NativeState → Prop where
  | refl (n : NativeState) : NativeSteps Sig n [] n
  | admin {n1 n2 n3 acts} : NativeStep Sig n1 none n2 → NativeSteps Sig n2 acts n3 →
      NativeSteps Sig n1 acts n3
  | act {n1 a n2 n3 acts} : NativeStep Sig n1 (some a) n2 → NativeSteps Sig n2 acts n3 →
      NativeSteps Sig n1 (a :: acts) n3

def nativeTerminal (n : NativeState) : Prop :=
  n.frames = [] ∧ ((∃ v, n.acc = .regX0 v ∧ IsVal v) ∨ n.acc = .hwFault)

def nativeCompile (e : Expr) : NativeState := ⟨.exec e, [], #[]⟩

private theorem nativeRel_iff_wasmRel (c : Conf) (n : NativeState) :
    nativeRel c n ↔ WasmBackend.wasmRel c (toWasmState n) := by
  cases n with | mk acc frames desc =>
  cases acc <;> rfl

private theorem framesToWasm_append (xs ys : List NativeFrame) :
    framesToWasm (xs ++ ys) = framesToWasm xs ++ framesToWasm ys := by
  induction xs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [framesToWasm, ih]

private theorem wasmToNative_append (xs ys : List WasmBackend.WasmFrame) :
    wasmToNative (xs ++ ys) = wasmToNative xs ++ wasmToNative ys := by
  induction xs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [wasmToNative, ih]

private theorem nativeStep_to_wasm {Sig : Nat → EffSig} {n1 n2 : NativeState} {lbl : Option Act}
    (h : NativeStep Sig n1 lbl n2) :
    WasmBackend.WasmStep Sig (toWasmState n1) lbl (toWasmState n2) := by
  cases h with
  | allocSpill => exact .pushLet
  | installFiberHandler => exact .pushHandle
  | loadRegX0 hv => exact .pushVal hv
  | latchFault => exact .pushTrap
  | resumeSpill hv => exact .popLetVal hv
  | unwindSpillFault => exact .unwindLetTrap
  | exitFiberHandler hs hv => exact .popHandleVal hs hv
  | unwindHandlerFault => exact .unwindHandleTrap
  | unpackStruct ha hb => exact .wasmUnpackPair ha hb
  | branchZero => exact .wasmBrIfZero
  | branchNonzero => exact .wasmBrIfNonzero
  | mintHandle => exact .wasmMint
  | releaseHandle h => exact .wasmConsume h
  | aluOk h => exact .wasmI64ArithOk h
  | aluFault h => exact .wasmI64ArithTrap h
  | @captureFiber l o inner outer v s ret cls c desc hfree hv hs hnth =>
    have happ : framesToWasm (inner ++ .parkedHandler l s ret cls :: outer) =
        framesToWasm inner ++ .tryTag l s ret cls :: framesToWasm outer := by
      simp [framesToWasm_append, framesToWasm]
    simpa [toWasmState, accToWasm, happ, nativeToEC] using
      (WasmBackend.WasmStep.wasmCapture (Sig := Sig) (outer := framesToWasm outer)
        hfree hv hs hnth)
  | switchFiber h hw hs => exact .wasmResume h hw hs
  | callClosure hv hw => exact .wasmCallClos hv hw
  | callFix hv hw => exact .wasmCallFix hv hw
  | eraseRowInst hv => exact .wasmEraseRowApp hv
  | loadField hv hg => exact .wasmMemGet hv hg
  | swapField hv hb hg hs => exact .wasmMemSwap hv hb hg hs
  | swapFields hv hs => exact .wasmMemSwap2 hv hs

private theorem wasmStep_to_native {Sig : Nat → EffSig} {w1 w2 : WasmBackend.WasmState}
    {lbl : Option Act} (h : WasmBackend.WasmStep Sig w1 lbl w2) :
    NativeStep Sig (ofWasmState w1) lbl (ofWasmState w2) := by
  cases h with
  | pushLet => exact .allocSpill
  | pushHandle => exact .installFiberHandler
  | pushVal hv => exact .loadRegX0 hv
  | pushTrap => exact .latchFault
  | popLetVal hv => exact .resumeSpill hv
  | unwindLetTrap => exact .unwindSpillFault
  | popHandleVal hs hv => exact .exitFiberHandler hs hv
  | unwindHandleTrap => exact .unwindHandlerFault
  | wasmUnpackPair ha hb => exact .unpackStruct ha hb
  | wasmBrIfZero => exact .branchZero
  | wasmBrIfNonzero => exact .branchNonzero
  | wasmMint => exact .mintHandle
  | wasmConsume h => exact .releaseHandle h
  | wasmI64ArithOk h => exact .aluOk h
  | wasmI64ArithTrap h => exact .aluFault h
  | @wasmCapture l o inner outer v s ret cls c tbl hfree hv hs hnth =>
    have happ : wasmToNative (inner ++ .tryTag l s ret cls :: outer) =
        wasmToNative inner ++ .parkedHandler l s ret cls :: wasmToNative outer := by
      simp [wasmToNative_append, wasmToNative]
    have hfreeN : NativeFramesFree l (wasmToNative inner) := by
      unfold NativeFramesFree nativeToEC
      rw [wasmToNative_inv]; exact hfree
    have hec : nativeToEC (wasmToNative inner) .hole = WasmBackend.wasmToEC inner .hole := by
      unfold nativeToEC; rw [wasmToNative_inv]
    simpa [ofWasmState, wasmToAcc, happ, hec] using
      (NativeStep.captureFiber (Sig := Sig) (outer := wasmToNative outer) hfreeN hv hs hnth)
  | wasmResume h hw hs => exact .switchFiber h hw hs
  | wasmCallClos hv hw => exact .callClosure hv hw
  | wasmCallFix hv hw => exact .callFix hv hw
  | wasmEraseRowApp hv => exact .eraseRowInst hv
  | wasmMemGet hv hg => exact .loadField hv hg
  | wasmMemSwap hv hb hg hs => exact .swapField hv hb hg hs
  | wasmMemSwap2 hv hs => exact .swapFields hv hs

private theorem nativeSteps_of_wasm {Sig : Nat → EffSig} {w1 w2 : WasmBackend.WasmState}
    {acts : List Act} (h : WasmBackend.WasmSteps Sig w1 acts w2) :
    NativeSteps Sig (ofWasmState w1) acts (ofWasmState w2) := by
  induction h with
  | refl => exact .refl _
  | admin hs _ ih => exact .admin (wasmStep_to_native hs) ih
  | act hs _ ih => exact .act (wasmStep_to_native hs) ih

private theorem wasmSteps_of_native {Sig : Nat → EffSig} {n1 n2 : NativeState}
    {acts : List Act} (h : NativeSteps Sig n1 acts n2) :
    WasmBackend.WasmSteps Sig (toWasmState n1) acts (toWasmState n2) := by
  induction h with
  | refl => exact .refl _
  | admin hs _ ih => exact .admin (nativeStep_to_wasm hs) ih
  | act hs _ ih => exact .act (nativeStep_to_wasm hs) ih

theorem native_steps_forward {Sig : Nat → EffSig} {before after : Conf} {actions : List Act}
    {n : NativeState} (rel : nativeRel before n) (steps : Steps Sig before actions after) :
    ∃ n', NativeSteps Sig n actions n' ∧ nativeRel after n' := by
  obtain ⟨w', hw, rel'⟩ := WasmBackend.wasm_steps_forward ((nativeRel_iff_wasmRel _ _).mp rel) steps
  refine ⟨ofWasmState w', by simpa [ofWasm_toWasm] using nativeSteps_of_wasm hw, ?_⟩
  rw [nativeRel_iff_wasmRel, toWasm_ofWasm]; exact rel'

theorem native_steps_backward {Sig : Nat → EffSig} {before : Conf} {n n' : NativeState}
    {actions : List Act} (rel : nativeRel before n) (steps : NativeSteps Sig n actions n') :
    ∃ after, Steps Sig before actions after ∧ nativeRel after n' := by
  obtain ⟨after, ha, rel'⟩ :=
    WasmBackend.wasm_steps_backward ((nativeRel_iff_wasmRel _ _).mp rel) (wasmSteps_of_native steps)
  exact ⟨after, ha, (nativeRel_iff_wasmRel _ _).mpr rel'⟩

theorem native_terminal_reflects {c : Conf} {n : NativeState}
    (rel : nativeRel c n) (term : nativeTerminal n) : IsVal c.e ∨ c.e = .abort := by
  refine WasmBackend.wasm_terminal_reflects ((nativeRel_iff_wasmRel _ _).mp rel) ?_
  obtain ⟨hf, ha⟩ := term
  refine ⟨by simp [toWasmState, hf, framesToWasm], ?_⟩
  rcases ha with ⟨v, hv, hisv⟩ | hfault
  · exact Or.inl ⟨v, by simp [toWasmState, hv, accToWasm], hisv⟩
  · exact Or.inr (by simp [toWasmState, hfault, accToWasm])

/-- Concrete `BackendSimulation` for the native register, spill-frame, and parked-fiber backend. -/
def nativeSimulation (Sig : Nat → EffSig) : BackendSimulation Sig NativeState where
  BSteps := NativeSteps Sig
  R := nativeRel
  terminal := nativeTerminal
  forward := native_steps_forward
  backward := native_steps_backward
  terminal_reflects := native_terminal_reflects

theorem nativeCompile_rel (e : Expr) : nativeRel ⟨e, RCtx.empty, 0⟩ (nativeCompile e) :=
  ⟨trivial, rfl, empty_table_matches⟩

theorem native_erasure_trace_equivalence {Sig : Nat → EffSig} {instrument : Instrumentation}
    (e : Expr) (pending : List CheckedGhost) (actions : List Act) :
    (∃ after, AnnotatedSteps Sig instrument ⟨⟨e, RCtx.empty, 0⟩, pending⟩ actions ⟨after, []⟩) ↔
      (∃ nAfter, NativeSteps Sig (nativeCompile e) actions nAfter) :=
  backend_erasure_trace_equivalence (nativeSimulation Sig) (nativeCompile_rel e) pending actions

theorem native_annotated_linear_exhaustion {Sig : Nat → EffSig} (instrument : Instrumentation)
    {expression : Expr} {ty : Ty} {row : Row}
    (typed : HasType Sig Ctx.empty RCtx.empty expression ty .copy row)
    (closed : ∀ label, Label.user label ∉ row)
    {nEnd : NativeState} {actions : List Act}
    (run : NativeSteps Sig (nativeCompile expression) actions nEnd)
    (done : nativeTerminal nEnd) (pending : List CheckedGhost) :
    (∀ resource, (Act.mint resource ∈ actions ∨ Act.capture resource .linear ∈ actions) →
      relCount resource actions = 1) ∧
    (∀ r, Act.mint r ∈ actions →
      actions.count (.consume r) = 1 ∧ actions.count (.resume r) = 0) ∧
    (∀ r, Act.capture r .linear ∈ actions →
      actions.count (.resume r) = 1 ∧ actions.count (.consume r) = 0) :=
  backend_annotated_linear_exhaustion instrument (nativeSimulation Sig) typed closed
    (nativeCompile_rel expression) run done pending

theorem native_recursive_count_with_ghosts :
    ∃ nAfter, NativeSteps exSig (nativeCompile (.app countF (.natV 1)))
      (List.replicate 6 .silent) nAfter :=
  (native_erasure_trace_equivalence (Sig := exSig) (instrument := everyStep)
    (.app countF (.natV 1)) [resourceGhost] (List.replicate 6 .silent)).mp
    ⟨_, recursive_count_with_ghosts⟩

theorem native_stateful_handler_with_ghosts :
    ∃ nAfter, NativeSteps exSig (nativeCompile stHandler) stActs nAfter :=
  (native_erasure_trace_equivalence (Sig := exSig) (instrument := everyStep)
    stHandler [resourceGhost] stActs).mp
    ⟨_, (stateful_handler_with_ghosts).choose_spec.choose_spec⟩

/-- Cross-backend trace agreement under arbitrary checked ghost instrumentation:
the Wasm and native backends admit the exact same observable `Act` traces. -/
theorem cross_backend_ghost_equivalence {Sig : Nat → EffSig} {instrument : Instrumentation}
    (e : Expr) (pending : List CheckedGhost) (actions : List Act) :
    (∃ wAfter, WasmBackend.WasmSteps Sig (WasmBackend.wasmCompile e) actions wAfter) ↔
      (∃ nAfter, NativeSteps Sig (nativeCompile e) actions nAfter) := by
  rw [← WasmBackend.wasm_erasure_trace_equivalence (instrument := instrument) e pending actions,
    native_erasure_trace_equivalence (instrument := instrument) e pending actions]

end NativeBackend

end Vesper.OperationalGhostBridge

#print axioms Vesper.OperationalGhostBridge.ghost_step_keeps_runtime
#print axioms Vesper.OperationalGhostBridge.runtime_step_erases
#print axioms Vesper.OperationalGhostBridge.annotated_preservation
#print axioms Vesper.OperationalGhostBridge.annotated_steps_trans
#print axioms Vesper.OperationalGhostBridge.checked_ghost_terminates
#print axioms Vesper.OperationalGhostBridge.drain_annotations
#print axioms Vesper.OperationalGhostBridge.annotated_progress
#print axioms Vesper.OperationalGhostBridge.erase_annotated_steps
#print axioms Vesper.OperationalGhostBridge.lift_runtime_steps
#print axioms Vesper.OperationalGhostBridge.erasure_trace_equivalence
#print axioms Vesper.OperationalGhostBridge.instrumentation_noninterference
#print axioms Vesper.OperationalGhostBridge.no_infinite_ghost_stuttering
#print axioms Vesper.OperationalGhostBridge.annotated_type_safety
#print axioms Vesper.OperationalGhostBridge.annotated_linear_exhaustion
#print axioms Vesper.OperationalGhostBridge.annotated_exhaustion_per_kind
#print axioms Vesper.OperationalGhostBridge.recursive_count_with_ghosts
#print axioms Vesper.OperationalGhostBridge.stateful_handler_with_ghosts
#print axioms Vesper.OperationalGhostBridge.annotations_cannot_terminate_loop
#print axioms Vesper.OperationalGhostBridge.leaking_ghost_cannot_be_instrumented
#print axioms Vesper.OperationalGhostBridge.aborting_ghost_cannot_be_instrumented
#print axioms Vesper.OperationalGhostBridge.backend_erasure_trace_equivalence
#print axioms Vesper.OperationalGhostBridge.backend_annotated_linear_exhaustion
#print axioms Vesper.OperationalGhostBridge.empty_table_matches
#print axioms Vesper.OperationalGhostBridge.table_push_matches
#print axioms Vesper.OperationalGhostBridge.table_lookup_iff
#print axioms Vesper.OperationalGhostBridge.table_clear_matches
#print axioms Vesper.OperationalGhostBridge.wordArith64_exact
#print axioms Vesper.OperationalGhostBridge.checkedArithWord_exact
#print axioms Vesper.OperationalGhostBridge.plug_composeEC
#print axioms Vesper.OperationalGhostBridge.ec_plug_split
#print axioms Vesper.OperationalGhostBridge.ec_free_append
#print axioms Vesper.OperationalGhostBridge.head_not_val
#print axioms Vesper.OperationalGhostBridge.head_plug_val_or_abort
#print axioms Vesper.OperationalGhostBridge.head_plug_perform
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_admin_focus
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_step_forward
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_steps_forward
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_steps_backward
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_terminal_reflects
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasmCompile_rel
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_erasure_trace_equivalence
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_annotated_linear_exhaustion
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_recursive_count_with_ghosts
#print axioms Vesper.OperationalGhostBridge.WasmBackend.wasm_stateful_handler_with_ghosts
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_steps_forward
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_steps_backward
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_terminal_reflects
#print axioms Vesper.OperationalGhostBridge.NativeBackend.nativeCompile_rel
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_erasure_trace_equivalence
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_annotated_linear_exhaustion
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_recursive_count_with_ghosts
#print axioms Vesper.OperationalGhostBridge.NativeBackend.native_stateful_handler_with_ghosts
#print axioms Vesper.OperationalGhostBridge.NativeBackend.cross_backend_ghost_equivalence

