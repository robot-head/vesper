import Std

/- The overflow tests in vesper-sundance/src/terms.ves after interpreting
   each circuit word as a BitVec. Each successful test gives the exact
   mathematical result of the corresponding wrapping operation. -/
namespace Vesper.WordOverflow

variable {w : Nat} (x y : BitVec w)

theorem unsigned_add (safe : ¬ x + y < x) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_add] at safe
  apply BitVec.toNat_add_of_lt
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · exact h
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at safe
  omega

theorem unsigned_sub (safe : ¬ x < y) :
    (x - y).toNat = x.toNat - y.toNat := by
  exact BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow_eq] using safe)

theorem signed_add (safe : ¬ (x.msb = y.msb ∧ (x + y).msb ≠ x.msb)) :
    (x + y).toInt = x.toInt + y.toInt := by
  apply BitVec.toInt_add_of_not_saddOverflow
  rw [BitVec.saddOverflow_eq]
  simpa using safe

theorem signed_sub (safe : ¬ (x.msb ≠ y.msb ∧ (x - y).msb ≠ x.msb)) :
    (x - y).toInt = x.toInt - y.toInt := by
  apply BitVec.toInt_sub_of_not_ssubOverflow
  rw [BitVec.ssubOverflow_eq]
  cases hx : x.msb <;> cases hy : y.msb <;> cases hr : (x - y).msb <;>
    simp_all

theorem unsigned_product
    (safe : x.zeroExtend (w * 2) * y.zeroExtend (w * 2) = (x * y).zeroExtend (w * 2)) :
    (x * y).toNat = x.toNat * y.toNat := by
  have eq := congrArg BitVec.toNat safe
  simp only [BitVec.zeroExtend, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (show w ≤ w * 2 by omega)] at eq
  rw [Nat.mod_eq_of_lt BitVec.toNat_mul_toNat_lt] at eq
  exact eq.symm

theorem signed_product
    (safe : x.signExtend (w * 2) * y.signExtend (w * 2) = (x * y).signExtend (w * 2)) :
    (x * y).toInt = x.toInt * y.toInt := by
  apply BitVec.toInt_mul_of_not_smulOverflow
  rw [BitVec.smulOverflow_eq, safe]
  simp only [BitVec.slt, BitVec.toInt_signExtend_of_le (show w ≤ w * 2 by omega),
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have upper := @BitVec.toInt_lt w (x * y)
  have lower := BitVec.le_toInt (x * y)
  rintro ⟨pos, bad⟩
  rw [BitVec.toInt_intMax, BitVec.toInt_intMin_of_pos pos] at bad
  omega

-- Above the widening threshold the unsigned checker tests recovery by
-- division. The zero factor short-circuits the nonzero division circuit.
theorem unsigned_quotient (safe : x = 0 ∨ x * y / x = y) :
    (x * y).toNat = x.toNat * y.toNat := by
  by_cases zero : x = 0
  · simp [zero]
  have recovers := congrArg BitVec.toNat (safe.resolve_left zero)
  rw [BitVec.toNat_udiv] at recovers
  apply Nat.le_antisymm
  · rw [BitVec.toNat_mul]
    exact Nat.mod_le _ _
  · rw [← recovers, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

end Vesper.WordOverflow
