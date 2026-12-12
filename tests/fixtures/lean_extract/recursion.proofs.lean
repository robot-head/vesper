namespace VesperProofs.Recursion
open Vesper

theorem length_two :
    Vesper.length (.Cons 7 (.Cons 8 .Nil)) = 2 := by
  rfl

theorem drain_returns_zero (n : UInt64) : drain n = 0 := by
  induction n using drain.induct <;> rw [drain] <;> simp_all

theorem parity : is_even 10 = true ∧ is_odd 7 = true := by
  simp [is_even, is_odd]

theorem main_value : Vesper.main = 2 := by
  rfl

end VesperProofs.Recursion
