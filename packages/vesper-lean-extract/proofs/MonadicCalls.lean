import DecisionExtracted
import EffectPlaces
import ExtractorSoundness
import ExtractorInput
import FuelWrapperEquiv

/- The CPS instance and liftAction come from the generated prelude. -/
namespace Vesper.DecisionCorrespondence.Monadic

open Vesper.ExtractorSoundness (invokeEmitted invokeInput invocation_checked)
open Vesper.ExtractorSoundness.FuelWrapper (Monotone runFuel
  runFuel_agrees_with_fixpoint runFuel_mono)
open Vesper.Generator
attribute [local instance high] Vesper.instMonadHandlerCPS

/-! The two evaluators agree on whole computations, including effects
before a failed invocation and the state a cancellation handler receives.
A successful proof companion must supply a result at the chosen budget.
A CFG call, in contrast, is compared at the same budget on both sides
and may fail. -/

structure Invocation where
  tree : Intake.J
  names : List String
  fuel : Nat
  name : String
  args : List OwnedIR.Value
  watch : String → String → Bool

/-- Malformed input and a valid call with no result have distinct exits. -/
def Invocation.compiled (q : Invocation) : Except String (Option OwnedIR.Result) :=
  match OwnedIR.decodeProgram OwnedIR.ticketPatternDepth q.names q.tree with
  | .error message => .error message
  | .ok program => .ok (invokeEmitted program q.fuel q.name q.args q.watch)

theorem input_exact (q : Invocation) :
    q.compiled = invokeInput q.tree q.names q.fuel q.name q.args q.watch := by
  unfold Invocation.compiled
  cases h : OwnedIR.decodeProgram OwnedIR.ticketPatternDepth q.names q.tree with
  | error message => rw [invokeInput, h]; rfl
  | ok program => exact (invocation_checked h _ _ _ _).symm

/-- A recursive call whose companion has enough fuel for this input.
The evidence concerns the companion only. Agreement with the runtime
wrapper follows from the unfolding equation. -/
structure Recursive (I A : Type) where
  step : (I → Option A) → I → Option A
  mono : Monotone step
  wrapper : I → Option A
  unfoldAt : ∀ x, wrapper x = step wrapper x
  input : I
  budget : Nat
  enough : ∃ value, runFuel step budget input = some value

theorem recursive_call (q : Recursive I A) (extra : Nat) :
    runFuel q.step (q.budget + extra) q.input = q.wrapper q.input := by
  obtain ⟨v, hv⟩ := q.enough
  have atMore := runFuel_mono q.mono (Nat.le_add_right q.budget extra) q.input v hv
  exact atMore.trans (runFuel_agrees_with_fixpoint q.mono q.unfoldAt q.budget q.input v hv).symm

/-- Each residual action may use the current frame, update it and either
resume with a reply or abandon its continuation. The next call can depend
on the complete result of a previous one, including mutable outputs. -/
inductive Code (S E : Type) (M : Type → Type) (A : Type) : Type 1 where
  | done (value : A)
  | stop (reason : E)
  | call (q : Invocation) (malformed : String → E) (fault : E)
      (thenDo : OwnedIR.Result → Code S E M A)
  | recur {I B : Type} (q : Recursive I B) (fault : E) (thenDo : B → Code S E M A)
  | action {B : Type} (perform : S → M (S × Except E B)) (thenDo : B → Code S E M A)

variable {S E A B O : Type} {M : Type → Type}

def sequence (p : Code S E M A) (next : A → Code S E M B) : Code S E M B :=
  match p with
  | .done a => next a
  | .stop e => .stop e
  | .call q bad e k => .call q bad e (fun r => sequence (k r) next)
  | .recur q e k => .recur q e (fun r => sequence (k r) next)
  | .action op k => .action op (fun r => sequence (k r) next)

variable [Monad M]

/-- The direct interpreter returns either answer together with the
last frame. No CPS operators or emitted blocks occur on this side. -/
def direct : Code S E M A → S → M (S × Except E A)
  | .done a, s => pure (s, .ok a)
  | .stop e, s => pure (s, .error e)
  | .call q bad e k, s =>
    match invokeInput q.tree q.names q.fuel q.name q.args q.watch with
    | .ok (some r) => direct (k r) s
    | .ok none => pure (s, .error e)
    | .error msg => pure (s, .error (bad msg))
  | .recur q e k, s =>
    match q.wrapper q.input with
    | some r => direct (k r) s
    | none => pure (s, .error e)
  | .action op k, s => do
    let (t, reply) ← op s
    match reply with
    | .ok r => direct (k r) t
    | .error e => pure (t, .error e)

noncomputable section

private def readFrame : Vesper.HandlerCPS S O M S := fun k s => k s s
private def writeFrame (t : S) : Vesper.HandlerCPS S O M Unit := fun k _ => k () t

/-- Target code uses the generated prelude for sequencing and lifting.
The recursive case may evaluate with any additional amount of fuel. -/
def lower (extra : Nat) (abort : E → S → M O) :
    Code S E M A → Vesper.HandlerCPS S O M A
  | .done a => pure a
  | .stop e => fun _ => abort e
  | .call q bad e k =>
    match q.compiled with
    | .ok (some r) => lower extra abort (k r)
    | .ok none => fun _ => abort e
    | .error msg => fun _ => abort (bad msg)
  | .recur q e k =>
    match runFuel q.step (q.budget + extra) q.input with
    | some r => lower extra abort (k r)
    | none => fun _ => abort e
  | .action op k => do
    let s ← readFrame
    let (t, reply) ← Vesper.liftAction (op s)
    writeFrame t
    match reply with
    | .ok r => lower extra abort (k r)
    | .error e => fun _ => abort e

private theorem lower_action (extra : Nat) (abort : E → S → M O)
    (op : S → M (S × Except E B)) (next : B → Code S E M A)
    (k : A → S → M O) (s : S) :
    lower extra abort (.action op next) k s =
      (op s >>= fun (t, reply) =>
        match reply with
        | .ok r => lower extra abort (next r) k t
        | .error e => abort e t) := by
  rw [lower]
  apply congrArg (fun f : S × Except E B → M O => op s >>= f)
  funext ⟨t, reply⟩
  cases reply <;> rfl

theorem lower_sequence (extra : Nat) (abort : E → S → M O)
    (p : Code S E M A) (next : A → Code S E M B) :
    lower extra abort (sequence p next) =
      (lower extra abort p >>= fun a => lower extra abort (next a)) := by
  induction p with
  | done a => rfl
  | stop e => rfl
  | call q bad e k ih =>
    simp only [sequence, lower]
    split <;> first | rfl | apply ih
  | recur q e k ih =>
    simp only [sequence, lower]
    split <;> first | rfl | apply ih
  | action op k ih =>
    funext cont s
    change _ = lower extra abort (.action op k) (fun a => lower extra abort (next a) cont) s
    rw [sequence, lower_action, lower_action]
    congr 1
    funext pair
    rcases pair with ⟨t, _ | r⟩
    · rfl
    · exact congrFun (congrFun (ih r) cont) t

variable [LawfulMonad M]

/-- A sequence of residual effects can be lifted together or separately.
The equality checks the actual lift and bind against both model laws. -/
theorem lifted_sequence (first : M A) (next : A → M B) :
    (Vesper.liftAction (first >>= fun a => next a >>= fun b => pure b) :
      Vesper.HandlerCPS S O M B) =
      (Vesper.liftAction first >>= fun a => Vesper.liftAction (next a)) := by
  change EffectPlaces.liftCPS (S := S) (O := O) _ =
    (EffectPlaces.liftCPS first >>= fun a => EffectPlaces.liftCPS (next a))
  rw [EffectPlaces.liftCPS_bind]
  congr 1
  funext a
  rw [EffectPlaces.liftCPS_bind]
  have pureEq := fun b : B =>
    EffectPlaces.liftCPS_pure (S := S) (O := O) (m := M) b
  rw [funext pureEq]
  rfl

def finish (abort : E → S → M O) (k : A → S → M O) (r : S × Except E A) : M O :=
  match r.2 with
  | .ok a => k a r.1
  | .error e => abort e r.1

/-- Agreement for any response-dependent tree of calls and actions,
including all normal results, missing CFG results and cancellation. -/
theorem lower_direct (extra : Nat) (abort : E → S → M O)
    (p : Code S E M A) (k : A → S → M O) (s : S) :
    lower extra abort p k s = (direct p s >>= finish abort k) := by
  induction p generalizing s with
  | done => simp only [lower, direct, pure_bind]; rfl
  | stop => simp only [lower, direct, pure_bind]; rfl
  | call q bad e next ih =>
    simp only [lower, direct, input_exact]
    cases invokeInput q.tree q.names q.fuel q.name q.args q.watch with
    | error => rw [pure_bind]; rfl
    | ok result =>
      cases result with
      | none => rw [pure_bind]; rfl
      | some r => exact ih r s
  | recur q e next ih =>
    simp only [lower, direct, recursive_call]
    cases q.wrapper q.input with
    | none => rw [pure_bind]; rfl
    | some r => exact ih r s
  | action op next ih =>
    rw [lower_action, direct, bind_assoc]
    congr 1
    funext pair
    rcases pair with ⟨t, _ | r⟩
    · simp only [pure_bind]; rfl
    · exact ih r t

/-- The continuation that returns both the final state and the selected
exit recovers the entire direct computation, including all base effects. -/
theorem observe (extra : Nat) (p : Code S E M A) (s : S) :
    lower extra (fun e t => pure (t, Except.error e)) p
      (fun a t => pure (t, Except.ok a)) s = direct p s := by
  rw [lower_direct]
  have eq : finish (fun e t => pure (t, Except.error e))
      (fun a t => pure (t, Except.ok a)) =
      (pure : S × Except E A → M (S × Except E A)) := by
    funext ⟨t, r⟩
    cases r <;> rfl
  rw [eq, bind_pure]

/-- Direct equality is exactly equality in every pair of exit handlers.
The implementations may give their certified calls different extra fuel. -/
theorem clients_iff (first second : Nat) (p q : Code S E M A) (s : S) :
    (∀ (R : Type) (abort : E → S → M R) (k : A → S → M R),
      lower first abort p k s = lower second abort q k s) ↔
      direct p s = direct q s := by
  constructor
  · intro agree
    rw [← observe first p s, ← observe second q s]
    apply agree
  · intro h R abort k
    rw [lower_direct, lower_direct, h]

/-- A cancellation may itself perform residual effects before choosing
an error and frame. The prefix's effects remain visible even though
the client's entire suffix is skipped. -/
theorem interrupted (extra : Nat) (abort : E → S → M O)
    (p : Code S E M A) (next : A → Code S E M B) (k : B → S → M O)
    (s : S) (cancel : M (S × E))
    (stopped : direct p s = (cancel >>= fun r => pure (r.1, .error r.2))) :
    lower extra abort (sequence p next) k s = (cancel >>= fun r => abort r.2 r.1) := by
  rw [lower_sequence]
  change lower extra abort p (fun a => lower extra abort (next a) k) s = _
  rw [lower_direct, stopped, bind_assoc]
  congr 1
  funext r
  rw [pure_bind]
  rfl

/-- The direct observation of a stopped prefix determines the result of
the whole emitted program, independently of every subsequent action. -/
theorem discarded_suffix (extra : Nat) (abort : E → S → M O)
    (p : Code S E M A) (next : A → Code S E M B) (k : B → S → M O)
    (s t : S) (e : E) (stopped : direct p s = pure (t, .error e)) :
    lower extra abort (sequence p next) k s = abort e t := by
  rw [interrupted extra abort p next k s (pure (t, e)) (by rw [pure_bind]; exact stopped),
    pure_bind]

end
end Vesper.DecisionCorrespondence.Monadic
