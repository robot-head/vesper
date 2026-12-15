import Std

/- The ground reduction used in source_proof.ves, interpreted under one
   valuation of the circuit wires. An argument tuple includes its sorts.
   The result domain may include multiple sorts, with the symbol selecting
   a signature. A fresh circuit result is constrained only on live paths. -/
namespace Vesper.GroundCalls

structure Call (Arg Result : Type) where
  symbol : Nat
  args : Arg
  result : Result
  reached : Bool

variable {A R : Type}

def Agrees (a b : Call A R) : Prop :=
  a.reached = true → b.reached = true → a.symbol = b.symbol →
    a.args = b.args → a.result = b.result

def Represents (calls : List (Call A R)) (f : Nat → A → R) : Prop :=
  ∀ c ∈ calls, c.reached = true → f c.symbol c.args = c.result

theorem congruence (calls : List (Call A R)) (f : Nat → A → R)
    (model : Represents calls f) : calls.Pairwise Agrees := by
  induction calls with
  | nil => exact .nil
  | cons c rest ih =>
    constructor
    · intro d hd hc hr same eq
      rw [← model c (by simp) hc, ← model d (by simp [hd]) hr, same, eq]
    · apply ih
      intro d hd
      exact model d (by simp [hd])

-- Build a total witness even when a branch is never reached. Only reachable
-- applications override the arbitrary default.
theorem extend (calls : List (Call A R)) (fallback : R)
    (consistent : calls.Pairwise Agrees) : ∃ f, Represents calls f := by
  classical
  induction calls with
  | nil => exact ⟨fun _ _ => fallback, by simp [Represents]⟩
  | cons c rest ih =>
    obtain ⟨agree, tail⟩ := List.pairwise_cons.mp consistent
    obtain ⟨f, hf⟩ := ih tail
    refine ⟨fun sym xs =>
      if c.reached = true ∧ c.symbol = sym ∧ c.args = xs then c.result else f sym xs, ?_⟩
    intro d hd live
    rcases List.mem_cons.mp hd with rfl | mem
    · simp [live]
    · dsimp only
      split
      · next h => exact agree d mem h.1 live h.2.1 h.2.2
      · exact hf d mem live

theorem reduction_exact (calls : List (Call A R)) (fallback : R) :
    calls.Pairwise Agrees ↔ ∃ f, Represents calls f :=
  ⟨extend calls fallback, fun ⟨f, h⟩ => congruence calls f h⟩

end Vesper.GroundCalls
