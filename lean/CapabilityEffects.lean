/-
Capability effects (design §23.2): a model of the ConstTime taint rules of
`packages/vesper-check-effects/src/walker.ves` and a non-interference theorem
about the model.

The model is a small first-order expression language with the constructs the
checker's taint rules distinguish:

* `bin`: a total, constant-time operation (the wrapping and bitwise
  intrinsics, and the built-in secret operations built from them);
* `sel`: a constant-time select (`ct_select`): every operand is evaluated;
* `branch`: a branch, whose decision is observable;
* `obs`: a variable-latency operation (division, remainder, indexing), whose
  operand is observable;
* `call body a b`: a direct call to a function with two parameters. The
  callee is checked with parameter labels taken from its callers
  (interprocedural secret-parameter inference);
* `perf` and `handle r body`: performing an effect operation returns the
  value the handler resumes with (`r`), tracked by taint;
* `decl`: an explicit declassification gate.

Observations are a trace of natural numbers: branch decisions and the
operands of variable-latency operations. The main theorem says that a
well-labelled, declassify-free expression produces the same trace for any two
environments that agree on public variables (constant time), and the same
value when its result is public.

This is a theorem about this model only. It is not a theorem about the
checker, the evaluator, the native backend or the machine code, and no check
compares the model with the checker.
-/
namespace CapabilityEffects

inductive Expr where
  | lit : Nat → Expr
  | var : Nat → Expr
  | bin : Expr → Expr → Expr
  | sel : Expr → Expr → Expr → Expr
  | branch : Expr → Expr → Expr → Expr
  | obs : Expr → Expr
  | call : Expr → Expr → Expr → Expr
  | perf : Expr
  | handle : Expr → Expr → Expr
  | decl : Expr → Expr
  deriving Repr

open Expr

/-- The callee's environment: parameters 0 and 1. -/
def env2 {α : Type} (x y d : α) : Nat → α :=
  fun i => if i = 0 then x else if i = 1 then y else d

/-- Big-step evaluation: the value and the observation trace. `op` is any
total binary operation; `k` is the value the innermost handler resumes
with. -/
def eval (op : Nat → Nat → Nat) : (Nat → Nat) → Nat → Expr → Nat × List Nat
  | _, _, lit n => (n, [])
  | ρ, _, var x => (ρ x, [])
  | ρ, k, bin a b =>
      (op (eval op ρ k a).1 (eval op ρ k b).1, (eval op ρ k a).2 ++ (eval op ρ k b).2)
  | ρ, k, sel m a b =>
      (if (eval op ρ k m).1 ≠ 0 then (eval op ρ k a).1 else (eval op ρ k b).1,
        (eval op ρ k m).2 ++ (eval op ρ k a).2 ++ (eval op ρ k b).2)
  | ρ, k, branch c a b =>
      if (eval op ρ k c).1 ≠ 0 then
        ((eval op ρ k a).1, (eval op ρ k c).2 ++ [1] ++ (eval op ρ k a).2)
      else
        ((eval op ρ k b).1, (eval op ρ k c).2 ++ [0] ++ (eval op ρ k b).2)
  | ρ, k, obs a => ((eval op ρ k a).1, (eval op ρ k a).2 ++ [(eval op ρ k a).1])
  | ρ, k, call body a b =>
      ((eval op (env2 (eval op ρ k a).1 (eval op ρ k b).1 0) k body).1,
        (eval op ρ k a).2 ++ (eval op ρ k b).2
          ++ (eval op (env2 (eval op ρ k a).1 (eval op ρ k b).1 0) k body).2)
  | _, k, perf => (k, [])
  | ρ, k, handle r body =>
      ((eval op ρ (eval op ρ k r).1 body).1, (eval op ρ k r).2 ++ (eval op ρ (eval op ρ k r).1 body).2)
  | ρ, k, decl a => eval op ρ k a

/-- Taint: whether the value is secret-derived, given the labels `Γ` of the
variables and the label `κ` of the resumed value (`true` is secret). A call's
result is the callee body's taint under the labels of the arguments; a
perform's is the resumed value's; a gate's result is public. -/
def taint : (Nat → Bool) → Bool → Expr → Bool
  | _, _, lit _ => false
  | Γ, _, var x => Γ x
  | Γ, κ, bin a b => taint Γ κ a || taint Γ κ b
  | Γ, κ, sel m a b => taint Γ κ m || taint Γ κ a || taint Γ κ b
  | Γ, κ, branch c a b => taint Γ κ c || taint Γ κ a || taint Γ κ b
  | Γ, κ, obs a => taint Γ κ a
  | Γ, κ, call body a b => taint (env2 (taint Γ κ a) (taint Γ κ b) false) κ body
  | _, κ, perf => κ
  | Γ, κ, handle r body => taint Γ (taint Γ κ r) body
  | _, _, decl _ => false

/-- The ConstTime rules: no branch on a secret (E0702), no variable-latency
operation on a secret (E0703, E0704); a callee is checked under its callers'
labels and a handled body under the resumed value's label. -/
def ok : (Nat → Bool) → Bool → Expr → Prop
  | _, _, lit _ => True
  | _, _, var _ => True
  | Γ, κ, bin a b => ok Γ κ a ∧ ok Γ κ b
  | Γ, κ, sel m a b => ok Γ κ m ∧ ok Γ κ a ∧ ok Γ κ b
  | Γ, κ, branch c a b => taint Γ κ c = false ∧ ok Γ κ c ∧ ok Γ κ a ∧ ok Γ κ b
  | Γ, κ, obs a => taint Γ κ a = false ∧ ok Γ κ a
  | Γ, κ, call body a b =>
      ok Γ κ a ∧ ok Γ κ b ∧ ok (env2 (taint Γ κ a) (taint Γ κ b) false) κ body
  | _, _, perf => True
  | Γ, κ, handle r body => ok Γ κ r ∧ ok Γ (taint Γ κ r) body
  | Γ, κ, decl a => ok Γ κ a

/-- No declassification gate anywhere. -/
def noDecl : Expr → Prop
  | lit _ => True
  | var _ => True
  | bin a b => noDecl a ∧ noDecl b
  | sel m a b => noDecl m ∧ noDecl a ∧ noDecl b
  | branch c a b => noDecl c ∧ noDecl a ∧ noDecl b
  | obs a => noDecl a
  | call body a b => noDecl body ∧ noDecl a ∧ noDecl b
  | perf => True
  | handle r body => noDecl r ∧ noDecl body
  | decl _ => False

/-- Environments that agree on every public variable. -/
def LowEq (Γ : Nat → Bool) (ρ₁ ρ₂ : Nat → Nat) : Prop :=
  ∀ x, Γ x = false → ρ₁ x = ρ₂ x

theorem lowEq_env2 {Γa Γb : Bool} {x₁ x₂ y₁ y₂ : Nat}
    (hx : Γa = false → x₁ = x₂) (hy : Γb = false → y₁ = y₂) :
    LowEq (env2 Γa Γb false) (env2 x₁ y₁ 0) (env2 x₂ y₂ 0) := by
  intro i hi
  unfold env2 at hi ⊢
  by_cases h0 : i = 0
  · simp [h0] at hi ⊢; exact hx hi
  · by_cases h1 : i = 1
    · simp [h1] at hi ⊢; exact hy hi
    · simp [h0, h1]

/-- Non-interference for the model (constant time and public results): two
runs of a well-labelled, declassify-free expression whose inputs agree on the
public variables, and on the resumed value when it is public, observe the
same trace, and compute the same value when the result is public. -/
theorem noninterference (op : Nat → Nat → Nat) :
    ∀ (e : Expr) (Γ : Nat → Bool) (κ : Bool) (ρ₁ ρ₂ : Nat → Nat) (k₁ k₂ : Nat),
      ok Γ κ e → noDecl e → LowEq Γ ρ₁ ρ₂ → (κ = false → k₁ = k₂) →
      (eval op ρ₁ k₁ e).2 = (eval op ρ₂ k₂ e).2 ∧
        (taint Γ κ e = false → (eval op ρ₁ k₁ e).1 = (eval op ρ₂ k₂ e).1) := by
  intro e
  induction e with
  | lit n =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ _ _ _ _
      simp [eval]
  | var x =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ _ _ hρ _
      refine ⟨by simp [eval], ?_⟩
      intro ht
      simp only [taint] at ht
      simp [eval, hρ x ht]
  | bin a b iha ihb =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have ha := iha Γ κ ρ₁ ρ₂ k₁ k₂ hok.1 hnd.1 hρ hk
      have hb := ihb Γ κ ρ₁ ρ₂ k₁ k₂ hok.2 hnd.2 hρ hk
      refine ⟨by simp [eval, ha.1, hb.1], ?_⟩
      intro ht
      simp only [taint, Bool.or_eq_false_iff] at ht
      simp [eval, ha.2 ht.1, hb.2 ht.2]
  | sel m a b ihm iha ihb =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have hm := ihm Γ κ ρ₁ ρ₂ k₁ k₂ hok.1 hnd.1 hρ hk
      have ha := iha Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.1 hnd.2.1 hρ hk
      have hb := ihb Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.2 hnd.2.2 hρ hk
      refine ⟨by simp [eval, hm.1, ha.1, hb.1], ?_⟩
      intro ht
      simp only [taint, Bool.or_eq_false_iff] at ht
      simp [eval, hm.2 ht.1.1, ha.2 ht.1.2, hb.2 ht.2]
  | branch c a b ihc iha ihb =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have hc := ihc Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.1 hnd.1 hρ hk
      have ha := iha Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.2.1 hnd.2.1 hρ hk
      have hb := ihb Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.2.2 hnd.2.2 hρ hk
      -- The condition is public, so both runs take the same branch.
      have hcv := hc.2 hok.1
      by_cases h : (eval op ρ₁ k₁ c).1 ≠ 0
      · have h' : (eval op ρ₂ k₂ c).1 ≠ 0 := hcv ▸ h
        refine ⟨by simp [eval, h, h', hc.1, ha.1], ?_⟩
        intro ht
        simp only [taint, Bool.or_eq_false_iff] at ht
        simp [eval, h, h', ha.2 ht.1.2]
      · have h' : ¬ (eval op ρ₂ k₂ c).1 ≠ 0 := hcv ▸ h
        refine ⟨by simp [eval, h, h', hc.1, hb.1], ?_⟩
        intro ht
        simp only [taint, Bool.or_eq_false_iff] at ht
        simp [eval, h, h', hb.2 ht.2]
  | obs a iha =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have ha := iha Γ κ ρ₁ ρ₂ k₁ k₂ hok.2 hnd hρ hk
      -- The observed operand is public, so it is the same in both runs.
      have hv := ha.2 hok.1
      refine ⟨by simp [eval, ha.1, hv], ?_⟩
      intro _
      simp [eval, hv]
  | call body a b ihbody iha ihb =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have ha := iha Γ κ ρ₁ ρ₂ k₁ k₂ hok.1 hnd.2.1 hρ hk
      have hb := ihb Γ κ ρ₁ ρ₂ k₁ k₂ hok.2.1 hnd.2.2 hρ hk
      -- The callee's environments agree on the parameters its callers
      -- pass public values to.
      have henv := lowEq_env2 (Γa := taint Γ κ a) (Γb := taint Γ κ b)
        (x₁ := (eval op ρ₁ k₁ a).1) (x₂ := (eval op ρ₂ k₂ a).1)
        (y₁ := (eval op ρ₁ k₁ b).1) (y₂ := (eval op ρ₂ k₂ b).1) ha.2 hb.2
      have hbody := ihbody _ κ _ _ k₁ k₂ hok.2.2 hnd.1 henv hk
      refine ⟨by simp [eval, ha.1, hb.1, hbody.1], ?_⟩
      intro ht
      simp only [taint] at ht
      simp [eval, hbody.2 ht]
  | perf =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ _ _ _ hk
      refine ⟨by simp [eval], ?_⟩
      intro ht
      simp only [taint] at ht
      simp [eval, hk ht]
  | handle r body ihr ihbody =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ hok hnd hρ hk
      simp only [ok] at hok
      simp only [noDecl] at hnd
      have hr := ihr Γ κ ρ₁ ρ₂ k₁ k₂ hok.1 hnd.1 hρ hk
      -- The handled body resumes with the handler's value, under its label.
      have hbody := ihbody Γ (taint Γ κ r) ρ₁ ρ₂ _ _ hok.2 hnd.2 hρ hr.2
      refine ⟨by simp [eval, hr.1, hbody.1], ?_⟩
      intro ht
      simp only [taint] at ht
      simp [eval, hbody.2 ht]
  | decl a _ =>
      intro Γ κ ρ₁ ρ₂ k₁ k₂ _ hnd _ _
      simp [noDecl] at hnd

/-! ## Labels only ever grow: checking under more secrets is stricter

The checker infers one label set per function (the union over its call
sites) and checks the body once under it. Monotonicity makes that sound for
every call site: a body checked under the union is also well labelled under
each call site's own labels. -/

/-- Pointwise order on labels. -/
def LabelLe (Γ Γ' : Nat → Bool) : Prop := ∀ x, Γ x = true → Γ' x = true

theorem labelLe_env2 {a a' b b' : Bool} (ha : a = true → a' = true)
    (hb : b = true → b' = true) : LabelLe (env2 a b false) (env2 a' b' false) := by
  intro i hi
  unfold env2 at hi ⊢
  by_cases h0 : i = 0
  · simp [h0] at hi ⊢; exact ha hi
  · by_cases h1 : i = 1
    · simp [h1] at hi ⊢; exact hb hi
    · simp [h0, h1] at hi

theorem taint_mono :
    ∀ (e : Expr) (Γ Γ' : Nat → Bool) (κ κ' : Bool),
      LabelLe Γ Γ' → (κ = true → κ' = true) → taint Γ κ e = true → taint Γ' κ' e = true := by
  intro e
  induction e with
  | lit n => intro Γ Γ' κ κ' _ _ h; simp [taint] at h
  | var x => intro Γ Γ' κ κ' hΓ _ h; simp only [taint] at h ⊢; exact hΓ x h
  | bin a b iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [taint, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (iha Γ Γ' κ κ' hΓ hκ h)
      · exact Or.inr (ihb Γ Γ' κ κ' hΓ hκ h)
  | sel m a b ihm iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [taint, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (ihm Γ Γ' κ κ' hΓ hκ h))
      · exact Or.inl (Or.inr (iha Γ Γ' κ κ' hΓ hκ h))
      · exact Or.inr (ihb Γ Γ' κ κ' hΓ hκ h)
  | branch c a b ihc iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [taint, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (ihc Γ Γ' κ κ' hΓ hκ h))
      · exact Or.inl (Or.inr (iha Γ Γ' κ κ' hΓ hκ h))
      · exact Or.inr (ihb Γ Γ' κ κ' hΓ hκ h)
  | obs a iha => intro Γ Γ' κ κ' hΓ hκ h; simp only [taint] at h ⊢; exact iha Γ Γ' κ κ' hΓ hκ h
  | call body a b ihbody iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [taint] at h ⊢
      exact ihbody _ _ κ κ'
        (labelLe_env2 (iha Γ Γ' κ κ' hΓ hκ) (ihb Γ Γ' κ κ' hΓ hκ)) hκ h
  | perf => intro Γ Γ' κ κ' _ hκ h; simp only [taint] at h ⊢; exact hκ h
  | handle r body ihr ihbody =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [taint] at h ⊢
      exact ihbody Γ Γ' _ _ hΓ (ihr Γ Γ' κ κ' hΓ hκ) h
  | decl a _ => intro Γ Γ' κ κ' _ _ h; simp [taint] at h

theorem taint_mono_false {e : Expr} {Γ Γ' : Nat → Bool} {κ κ' : Bool}
    (hΓ : LabelLe Γ Γ') (hκ : κ = true → κ' = true) (h : taint Γ' κ' e = false) :
    taint Γ κ e = false := by
  cases hv : taint Γ κ e
  · rfl
  · have := taint_mono e Γ Γ' κ κ' hΓ hκ hv
    rw [this] at h
    exact absurd h (by decide)

theorem ok_mono :
    ∀ (e : Expr) (Γ Γ' : Nat → Bool) (κ κ' : Bool),
      LabelLe Γ Γ' → (κ = true → κ' = true) → ok Γ' κ' e → ok Γ κ e := by
  intro e
  induction e with
  | lit n => intro _ _ _ _ _ _ _; simp [ok]
  | var x => intro _ _ _ _ _ _ _; simp [ok]
  | bin a b iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨iha Γ Γ' κ κ' hΓ hκ h.1, ihb Γ Γ' κ κ' hΓ hκ h.2⟩
  | sel m a b ihm iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨ihm Γ Γ' κ κ' hΓ hκ h.1, iha Γ Γ' κ κ' hΓ hκ h.2.1, ihb Γ Γ' κ κ' hΓ hκ h.2.2⟩
  | branch c a b ihc iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨taint_mono_false hΓ hκ h.1, ihc Γ Γ' κ κ' hΓ hκ h.2.1,
        iha Γ Γ' κ κ' hΓ hκ h.2.2.1, ihb Γ Γ' κ κ' hΓ hκ h.2.2.2⟩
  | obs a iha =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨taint_mono_false hΓ hκ h.1, iha Γ Γ' κ κ' hΓ hκ h.2⟩
  | call body a b ihbody iha ihb =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨iha Γ Γ' κ κ' hΓ hκ h.1, ihb Γ Γ' κ κ' hΓ hκ h.2.1,
        ihbody _ _ κ κ'
          (labelLe_env2 (taint_mono a Γ Γ' κ κ' hΓ hκ) (taint_mono b Γ Γ' κ κ' hΓ hκ)) hκ
          h.2.2⟩
  | perf => intro _ _ _ _ _ _ _; simp [ok]
  | handle r body ihr ihbody =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact ⟨ihr Γ Γ' κ κ' hΓ hκ h.1, ihbody Γ Γ' _ _ hΓ (taint_mono r Γ Γ' κ κ' hΓ hκ) h.2⟩
  | decl a iha =>
      intro Γ Γ' κ κ' hΓ hκ h
      simp only [ok] at h ⊢
      exact iha Γ Γ' κ κ' hΓ hκ h

/-- Summary soundness: a callee body checked once under summary labels
`sa`, `sb` that cover this call site's argument labels is well labelled at
this call site, so `noninterference` applies to the call. -/
theorem call_ok_of_summary {Γ : Nat → Bool} {κ : Bool} {body a b : Expr} {sa sb : Bool}
    (ha : ok Γ κ a) (hb : ok Γ κ b)
    (hsa : taint Γ κ a = true → sa = true) (hsb : taint Γ κ b = true → sb = true)
    (hbody : ok (env2 sa sb false) κ body) :
    ok Γ κ (call body a b) := by
  simp only [ok]
  exact ⟨ha, hb, ok_mono body _ _ κ κ (labelLe_env2 hsa hsb) id hbody⟩

/-- A secret branch is rejected: the rules are not vacuous. -/
example : ¬ ok (fun _ => true) false (branch (var 0) (lit 1) (lit 2)) := by
  simp [ok, taint]

/-- A branch on a value resumed from a secret is rejected. -/
example : ¬ ok (fun _ => true) false (handle (var 0) (branch perf (lit 1) (lit 2))) := by
  simp [ok, taint]

/-- A callee that branches on its parameter is rejected at a call that
passes it a secret. -/
example : ¬ ok (fun _ => true) false (call (branch (var 0) (lit 1) (lit 2)) (var 7) (lit 0)) := by
  simp [ok, taint, env2]

/-- Constant-time selects over secrets are accepted. -/
example : ok (fun _ => true) false (sel (var 0) (var 1) (var 2)) := by
  simp [ok]

/-! ## Effect Graph and Transitive Coverage for `.vsys` Bindings, Callbacks, and Host Imports -/

inductive BindingKind where
  | vesperFn
  | vsysFfi
  | reentrantCallback
  | wasiHostImport
  deriving DecidableEq, Repr

structure EffectNode where
  kind : BindingKind
  directMask : UInt64
  callees : List Nat
  callbacks : List Nat
  hostCeiling : UInt64

def hasEffectBit (mask : UInt64) (bit : UInt64) : Bool :=
  (mask &&& bit) != 0

private theorem hasEffectBit_or_left (x y bit : UInt64) (h : hasEffectBit x bit = true) :
    hasEffectBit (x ||| y) bit = true := by
  simp only [hasEffectBit, bne_iff_ne, ne_eq] at h ⊢
  intro hzero
  have hbit : ∀ (k : Nat) (hk : k < 64),
      ((x ||| y) &&& bit).toBitVec[k] = false := by
    intro k hk
    rw [hzero]
    simp
  have hx0 : ∀ (k : Nat) (hk : k < 64), (x &&& bit).toBitVec[k] = false := by
    intro k hk
    have hk0 := hbit k hk
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or] at hk0 ⊢
    cases hx : x.toBitVec[k] <;> cases hy : y.toBitVec[k] <;> cases hb : bit.toBitVec[k] <;>
      simp [hx, hy, hb] at hk0 ⊢
  apply h
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simpa [UInt64.toBitVec_zero] using hx0 k hk

private theorem foldl_or_preserves_bit (f : Nat → UInt64) (xs : List Nat) (init bit : UInt64)
    (h : hasEffectBit init bit = true) :
    hasEffectBit (xs.foldl (fun acc c => acc ||| f c) init) bit = true := by
  induction xs generalizing init with
  | nil => exact h
  | cons c rest ih =>
      exact ih (init ||| f c) (hasEffectBit_or_left init (f c) bit h)

private theorem foldl_or_includes_member (f : Nat → UInt64) (xs : List Nat) (init bit : UInt64)
    {target : Nat} (hMem : target ∈ xs) (hBit : hasEffectBit (f target) bit = true) :
    hasEffectBit (xs.foldl (fun acc c => acc ||| f c) init) bit = true := by
  induction xs generalizing init with
  | nil => cases hMem
  | cons c rest ih =>
      rcases List.mem_cons.mp hMem with rfl | hTail
      · have hComm : (init ||| f target) = (f target ||| init) := by
          apply UInt64.eq_of_toBitVec_eq
          simp [BitVec.or_comm]
        apply foldl_or_preserves_bit f rest (init ||| f target) bit
        rw [hComm]
        exact hasEffectBit_or_left (f target) init bit hBit
      · exact ih (init ||| f c) hTail

/-- One-step effect-graph transfer across direct `.vsys` FFI / WASI host effects,
downstream callees, and re-entrant callback edges. -/
def effectStep (graph : Nat → EffectNode) (summary : Nat → UInt64) (v : Nat) : UInt64 :=
  let n := graph v
  let withCallees := n.callees.foldl (fun acc c => acc ||| summary c) n.directMask
  n.callbacks.foldl (fun acc cb => acc ||| summary cb) withCallees

def withinHostCeiling (mask ceiling : UInt64) : Prop :=
  ∀ bit : UInt64, hasEffectBit mask bit = true → hasEffectBit ceiling bit = true

theorem effectGraph_direct_covered (graph : Nat → EffectNode) (summary : Nat → UInt64)
    (v : Nat) (bit : UInt64) (h : hasEffectBit (graph v).directMask bit = true) :
    hasEffectBit (effectStep graph summary v) bit = true := by
  unfold effectStep
  apply foldl_or_preserves_bit
  exact foldl_or_preserves_bit summary (graph v).callees (graph v).directMask bit h

theorem effectGraph_callee_covered (graph : Nat → EffectNode) (summary : Nat → UInt64)
    (v callee : Nat) (bit : UInt64)
    (hMem : callee ∈ (graph v).callees)
    (hBit : hasEffectBit (summary callee) bit = true) :
    hasEffectBit (effectStep graph summary v) bit = true := by
  unfold effectStep
  apply foldl_or_preserves_bit
  exact foldl_or_includes_member summary (graph v).callees (graph v).directMask bit hMem hBit

theorem effectGraph_callback_reentrant_covered (graph : Nat → EffectNode)
    (summary : Nat → UInt64) (v cb : Nat) (bit : UInt64)
    (hMem : cb ∈ (graph v).callbacks)
    (hBit : hasEffectBit (summary cb) bit = true) :
    hasEffectBit (effectStep graph summary v) bit = true := by
  unfold effectStep
  exact foldl_or_includes_member summary (graph v).callbacks _ bit hMem hBit

theorem host_import_ceiling_sound (graph : Nat → EffectNode) (summary : Nat → UInt64)
    (v : Nat) (hFixed : summary v = effectStep graph summary v)
    (hCeil : withinHostCeiling (summary v) (graph v).hostCeiling) :
    (∀ bit, hasEffectBit (graph v).directMask bit = true →
      hasEffectBit (graph v).hostCeiling bit = true) ∧
    (∀ c ∈ (graph v).callees, ∀ bit, hasEffectBit (summary c) bit = true →
      hasEffectBit (graph v).hostCeiling bit = true) ∧
    (∀ cb ∈ (graph v).callbacks, ∀ bit, hasEffectBit (summary cb) bit = true →
      hasEffectBit (graph v).hostCeiling bit = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro bit h
    apply hCeil
    rw [hFixed]
    exact effectGraph_direct_covered graph summary v bit h
  · intro c hc bit h
    apply hCeil
    rw [hFixed]
    exact effectGraph_callee_covered graph summary v c bit hc h
  · intro cb hcb bit h
    apply hCeil
    rw [hFixed]
    exact effectGraph_callback_reentrant_covered graph summary v cb bit hcb h

/-!
## Finite summaries of calls and callbacks

Start with no effects, then propagate the masks along both kinds of
edges. A bit is present after n rounds exactly when a path with at most
n vertices reaches a declaration of that effect. Erasing cycles gives
one bound for every bit, even for reentrant calls.
-/

abbrev EffectGraph := Nat → EffectNode

def DependsOn (g : EffectGraph) (v w : Nat) : Prop :=
  w ∈ (g v).callees ∨ w ∈ (g v).callbacks

def ClosedOn (g : EffectGraph) (nodes : List Nat) : Prop :=
  ∀ v ∈ nodes, ∀ w, DependsOn g v w → w ∈ nodes

inductive EffectPath (g : EffectGraph) : Nat → Nat → List Nat → Prop where
  | here (v : Nat) : EffectPath g v v [v]
  | step {v w t : Nat} {xs : List Nat} :
      DependsOn g v w → EffectPath g w t xs → EffectPath g v t (v :: xs)

def propagate (g : EffectGraph) : Nat → Nat → UInt64
  | 0 => fun _ => 0
  | n + 1 => effectStep g (propagate g n)

private theorem union_bits (x y bit : UInt64) :
    hasEffectBit (x ||| y) bit = true ↔
      hasEffectBit x bit = true ∨ hasEffectBit y bit = true := by
  simp only [hasEffectBit, bne_iff_ne, Ne, ← UInt64.toBitVec_inj,
    UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero,
    BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
  grind

private theorem fold_bits (f : Nat → UInt64) (xs : List Nat) (a bit : UInt64) :
    hasEffectBit (xs.foldl (fun acc v => acc ||| f v) a) bit = true ↔
      hasEffectBit a bit = true ∨ ∃ v ∈ xs, hasEffectBit (f v) bit = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, union_bits]
    simp only [List.mem_cons]
    grind

private theorem step_bits (g : EffectGraph) (f : Nat → UInt64) (v : Nat) (bit : UInt64) :
    hasEffectBit (effectStep g f v) bit = true ↔
      hasEffectBit (g v).directMask bit = true ∨
      ∃ w, DependsOn g v w ∧ hasEffectBit (f w) bit = true := by
  unfold effectStep
  simp only [fold_bits, DependsOn]
  grind

variable {g : EffectGraph} {v w t : Nat} {xs nodes : List Nat}

private theorem EffectPath.nonempty (p : EffectPath g v t xs) : xs ≠ [] := by
  cases p <;> simp

theorem propagation_paths (g : EffectGraph) (n v : Nat) (bit : UInt64) :
    hasEffectBit (propagate g n v) bit = true ↔
      ∃ t xs, EffectPath g v t xs ∧ xs.length ≤ n ∧
        hasEffectBit (g t).directMask bit = true := by
  induction n generalizing v with
  | zero =>
    simp only [propagate, hasEffectBit, UInt64.zero_and, bne_self_eq_false, Bool.false_eq_true,
      Nat.le_zero, List.length_eq_zero_iff]
    exact iff_of_false id fun ⟨_, _, p, empty, _⟩ => p.nonempty empty
  | succ n ih =>
    rw [propagate, step_bits]
    constructor
    · rintro (direct | ⟨w, edge, child⟩)
      · exact ⟨v, [v], .here v, by simp, direct⟩
      obtain ⟨t, xs, path, bound, direct⟩ := (ih w).mp child
      exact ⟨t, v :: xs, .step edge path, by simpa, direct⟩
    · rintro ⟨t, xs, path, bound, direct⟩
      cases path with
      | here => exact .inl direct
      | @step _ w _ ys edge tail =>
        exact .inr ⟨w, edge, (ih w).mpr ⟨t, ys, tail, by simpa using bound, direct⟩⟩

private theorem EffectPath.suffix (p : EffectPath g v t xs) (distinct : xs.Nodup)
    (mem : w ∈ xs) : ∃ ys, EffectPath g w t ys ∧ ys.Nodup := by
  induction p with
  | here v =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .here _, distinct⟩
  | step edge path ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, .step edge path, distinct⟩
    exact ih (List.nodup_cons.mp distinct).2 later

private theorem EffectPath.simple (p : EffectPath g v t xs) :
    ∃ ys, EffectPath g v t ys ∧ ys.Nodup := by
  induction p with
  | here v => exact ⟨_, .here v, by simp⟩
  | @step v w t xs edge path ih =>
    obtain ⟨ys, shorter, distinct⟩ := ih
    by_cases seen : v ∈ ys
    · exact shorter.suffix distinct seen
    exact ⟨_, .step edge shorter, List.nodup_cons.mpr ⟨seen, distinct⟩⟩

private theorem EffectPath.in_graph (p : EffectPath g v t xs)
    (closed : ClosedOn g nodes) (start : v ∈ nodes) : xs ⊆ nodes := by
  induction p with
  | here => simpa
  | step edge _ ih => exact List.cons_subset.mpr ⟨start, ih (closed _ start _ edge)⟩

theorem effect_summary_exact (closed : ClosedOn g nodes) (start : v ∈ nodes)
    {n : Nat} (enough : nodes.length ≤ n) (bit : UInt64) :
    hasEffectBit (propagate g n v) bit = true ↔
      ∃ t xs, EffectPath g v t xs ∧ hasEffectBit (g t).directMask bit = true := by
  rw [propagation_paths]
  constructor
  · rintro ⟨t, xs, p, _, bit⟩
    exact ⟨t, xs, p, bit⟩
  · rintro ⟨t, xs, p, found⟩
    obtain ⟨ys, simple, distinct⟩ := p.simple
    have bound := distinct.length_le_of_subset (simple.in_graph closed start)
    exact ⟨t, ys, simple, Nat.le_trans bound enough, found⟩

private theorem mask_ext (x y : UInt64)
    (same : ∀ b, hasEffectBit x b = true ↔ hasEffectBit y b = true) : x = y := by
  have left := same (~~~y)
  have right := same (~~~x)
  simp [hasEffectBit, ← UInt64.toBitVec_inj] at left right
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i bound
  have l := congrArg (fun word : BitVec 64 => word[i]) left
  have r := congrArg (fun word : BitVec 64 => word[i]) right
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at l r
  cases a : x.toBitVec[i] <;> cases b : y.toBitVec[i] <;> simp [a, b] at l r ⊢

theorem propagation_fixed (closed : ClosedOn g nodes) (start : v ∈ nodes) :
    propagate g nodes.length v = effectStep g (propagate g nodes.length) v := by
  apply mask_ext
  intro bit
  change _ ↔ hasEffectBit (propagate g (nodes.length + 1) v) bit = true
  rw [effect_summary_exact closed start (Nat.le_refl _),
      effect_summary_exact closed start (Nat.le_succ _)]

/-- The computed masks also fit inside any other fixed point on this graph. -/
theorem propagation_least (closed : ClosedOn g nodes) (start : v ∈ nodes)
    (summary : Nat → UInt64)
    (fixed : ∀ u ∈ nodes, summary u = effectStep g summary u) :
    withinHostCeiling (propagate g nodes.length v) (summary v) := by
  intro bit present
  obtain ⟨t, xs, path, found⟩ := (effect_summary_exact closed start (Nat.le_refl _) bit).mp present
  clear present
  induction path with
  | here v =>
    rw [fixed v start, step_bits]
    exact .inl found
  | @step v w t xs edge tail ih =>
    rw [fixed v start, step_bits]
    exact .inr ⟨w, edge, ih (closed v start w edge) found⟩

/-- A host need only compare against the summary at its entry point.
This is necessary and sufficient for every reachable declaration to
fit under that host's ceiling. -/
theorem host_ceiling_iff (closed : ClosedOn g nodes) (start : v ∈ nodes) :
    withinHostCeiling (propagate g nodes.length v) (g v).hostCeiling ↔
    ∀ t xs, EffectPath g v t xs → withinHostCeiling (g t).directMask (g v).hostCeiling := by
  constructor
  · intro ok t xs path bit set
    exact ok bit ((effect_summary_exact closed start (Nat.le_refl _) bit).mpr ⟨t, xs, path, set⟩)
  · intro ok bit set
    obtain ⟨t, xs, path, found⟩ := (effect_summary_exact closed start (Nat.le_refl _) bit).mp set
    exact ok t xs path bit found

/-- A refused summary has a concrete explanation in the graph. There
is a simple route to a direct effect missing at the entry point. -/
theorem rejected_effect_path (closed : ClosedOn g nodes) (start : v ∈ nodes)
    (refused : ¬withinHostCeiling (propagate g nodes.length v) (g v).hostCeiling) :
    ∃ t xs bit, EffectPath g v t xs ∧ xs.Nodup ∧ xs.length ≤ nodes.length ∧
      hasEffectBit (g t).directMask bit = true ∧ hasEffectBit (g v).hostCeiling bit = false := by
  apply Classical.byContradiction
  intro noPath
  apply refused
  rw [host_ceiling_iff closed start]
  intro t xs path bit set
  obtain ⟨ys, simple, distinct⟩ := path.simple
  cases allowed : hasEffectBit (g v).hostCeiling bit with
  | true => rfl
  | false => exact False.elim (noPath ⟨t, ys, bit, simple, distinct,
      distinct.length_le_of_subset (simple.in_graph closed start), set, allowed⟩)

end CapabilityEffects
