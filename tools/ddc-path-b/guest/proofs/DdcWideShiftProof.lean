import WideShiftExtract

namespace Vesper.DdcWideShiftProof
set_option linter.unusedSimpArgs false

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 128
abbrev bitWidth : UInt64 := 128
abbrev shlOp : UInt32 := 5
abbrev shrOp : UInt32 := 6
abbrev checkedMode : UInt32 := 2
abbrev overflowFault : UInt32 := 2
abbrev signBit : UInt64 := 9223372036854775808
abbrev wordMask : UInt64 := 18446744073709551615

def countRank (lo hi : UInt64) : Nat := lo.toNat + M*hi.toNat

theorem checked_count (lo hi : UInt64) :
    (hi ≠ 0 ∨ bitWidth ≤ lo) ↔ W ≤ countRank lo hi := by
  simp [countRank, M, W, bitWidth, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega

theorem normalized_low (lo : UInt64) :
    (lo &&& 127).toNat = lo.toNat % W := by
  rw [UInt64.toNat_and]
  change lo.toNat &&& (2^7-1) = lo.toNat % 2^7
  exact Nat.and_two_pow_sub_one_eq_mod lo.toNat 7

theorem normalized_rank (lo hi : UInt64) :
    (lo &&& 127).toNat = countRank lo hi % W := by
  rw [normalized_low]
  simp [countRank, M, W] <;> omega

theorem normalized_word (lo hi : UInt64) :
    lo &&& 127 = UInt64.ofNat (countRank lo hi % W) := by
  rw [← UInt64.toNat_inj, normalized_rank lo hi]
  have h := Nat.mod_lt (countRank lo hi) (by decide : 0 < W)
  simp [W] at *
  omega

theorem left_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide shlOp mode sign lo hi other_lo other_hi fault =
      if mode = checkedMode ∧ (other_hi ≠ 0 ∨ bitWidth ≤ other_lo) then
        (pair 0 0, overflowFault)
      else (shift (pair lo hi) (other_lo &&& 127) true sign, fault) := by
  simp [wide, shlOp, shrOp, checkedMode, overflowFault, W, bitWidth, Id.run, pure, pair]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> omega

theorem left_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide shlOp mode sign lo hi other_lo other_hi fault =
      if mode = checkedMode ∧ W ≤ countRank other_lo other_hi then
        (pair 0 0, overflowFault)
      else (shift (pair lo hi) (UInt64.ofNat (countRank other_lo other_hi % W)) true sign, fault) := by
  rw [left_dispatch]
  simp only [checked_count other_lo other_hi, normalized_word other_lo other_hi]

theorem right_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide shrOp mode sign lo hi other_lo other_hi fault =
      if mode = checkedMode ∧ (other_hi ≠ 0 ∨ bitWidth ≤ other_lo) then
        (pair 0 0, overflowFault)
      else (shift (pair lo hi) (other_lo &&& 127) false sign, fault) := by
  simp [wide, shlOp, shrOp, checkedMode, overflowFault, W, bitWidth, Id.run, pure, pair]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> omega

theorem right_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide shrOp mode sign lo hi other_lo other_hi fault =
      if mode = checkedMode ∧ W ≤ countRank other_lo other_hi then
        (pair 0 0, overflowFault)
      else (shift (pair lo hi) (UInt64.ofNat (countRank other_lo other_hi % W)) false sign, fault) := by
  rw [right_dispatch]
  simp only [checked_count other_lo other_hi, normalized_word other_lo other_hi]

theorem shift_zero (a : Pair) (left sign : Bool) :
    shift a 0 left sign = a := by
  simp [shift, Id.run, pure]

theorem shift_word_left (a : Pair) (sign : Bool) :
    shift a 64 true sign = pair 0 a.lo := by
  simp [shift, Id.run, pure, wrapping_shl_u64, pair]
  rw [show ({ toBitVec := (1#64).rotateLeft (UInt32.ofInt 0).toNat } : UInt64) = 1 by decide]
  simp

theorem shift_word_right_unsigned (a : Pair) :
    shift a 64 false false = pair a.hi 0 := by
  simp [shift, Id.run, pure, pair]

theorem sign_high (hi : UInt64) :
    ((hi &&& 9223372036854775808) != 0) = decide (9223372036854775808 ≤ hi) := by
  have bound := hi.toNat_lt
  have low : (hi.toNat &&& (2^63 : Nat)) % 2^63 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have high : (hi.toNat &&& (2^63 : Nat)) / 2^63 = hi.toNat / 2^63 &&& 1 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide)]
  have splitMask := Nat.mod_add_div (hi.toNat &&& (2^63 : Nat)) (2^63)
  simp only [show (2^63 : Nat) = 9223372036854775808 by decide] at *
  by_cases h : hi.toNat < 9223372036854775808
  · have z : hi.toNat / 9223372036854775808 = 0 := Nat.div_eq_of_lt h
    simp [z] at high
    have hz : hi.toNat &&& 9223372036854775808 = 0 := by omega
    have hz' : hi &&& (9223372036854775808 : UInt64) = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_and]
      exact hz
    have h' : ¬ (9223372036854775808 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]
      change ¬ 9223372036854775808 ≤ hi.toNat
      omega
    simp [hz', h']
  · have o : hi.toNat / 9223372036854775808 = 1 := by omega
    simp [o] at high
    have hn : hi.toNat &&& 9223372036854775808 ≠ 0 := by omega
    have hn' : hi &&& (9223372036854775808 : UInt64) ≠ 0 := by
      intro hc
      apply hn
      have he := congrArg UInt64.toNat hc
      simpa [UInt64.toNat_and] using he
    have h' : (9223372036854775808 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]
      change 9223372036854775808 ≤ hi.toNat
      omega
    simp [hn', h']

theorem shift_word_right_signed (a : Pair) :
    shift a 64 false true =
      pair a.hi (if (9223372036854775808 : UInt64) ≤ a.hi then wordMask else 0) := by
  simp [shift, Id.run, pure, pair, sign_high, wordMask]
  (repeat' split) <;> simp_all


-- Exact emitted count guard, word-boundary and finite shift controls.
example : (wide 5 2 false 1 0 0 1 7).1.lo = 0 ∧ (wide 5 2 false 1 0 0 1 7).1.hi = 0 ∧ (wide 5 2 false 1 0 0 1 7).2 = 2 := by decide
example : (wide 5 0 false 1 0 64 0 7).1.lo = 0 ∧ (wide 5 0 false 1 0 64 0 7).1.hi = 1 ∧ (wide 5 0 false 1 0 64 0 7).2 = 7 := by decide
example : (wide 6 0 true 0 9223372036854775808 64 0 7).1.lo = 9223372036854775808 ∧ (wide 6 0 true 0 9223372036854775808 64 0 7).1.hi = 18446744073709551615 ∧ (wide 6 0 true 0 9223372036854775808 64 0 7).2 = 7 := by decide
example : (wide 6 0 false 11 22 64 0 7).1.lo = 22 ∧ (wide 6 0 false 11 22 64 0 7).1.hi = 0 ∧ (wide 6 0 false 11 22 64 0 7).2 = 7 := by decide
example : (wide 5 2 false 1 0 128 0 7).1.lo = 0 ∧ (wide 5 2 false 1 0 128 0 7).1.hi = 0 ∧ (wide 5 2 false 1 0 128 0 7).2 = 2 := by decide
example : (wide 6 2 true 0 9223372036854775808 18446744073709551615 0 7).1.lo = 0 ∧ (wide 6 2 true 0 9223372036854775808 18446744073709551615 0 7).1.hi = 0 ∧ (wide 6 2 true 0 9223372036854775808 18446744073709551615 0 7).2 = 2 := by decide
example : (wide 5 0 false 1 0 129 0 7).1.lo = 2 ∧ (wide 5 0 false 1 0 129 0 7).1.hi = 0 ∧ (wide 5 0 false 1 0 129 0 7).2 = 7 := by decide
example : (wide 5 1 true 1 2 0 1 7).1.lo = 1 ∧ (wide 5 1 true 1 2 0 1 7).1.hi = 2 ∧ (wide 5 1 true 1 2 0 1 7).2 = 7 := by decide
example : (wide 6 2 false 0 1 63 0 7).1.lo = 2 ∧ (wide 6 2 false 0 1 63 0 7).1.hi = 0 ∧ (wide 6 2 false 0 1 63 0 7).2 = 7 := by decide
example : (wide 5 2 true 1 0 127 0 7).1.lo = 0 ∧ (wide 5 2 true 1 0 127 0 7).1.hi = 9223372036854775808 ∧ (wide 5 2 true 1 0 127 0 7).2 = 7 := by decide
example : (wide 6 1 true 0 9223372036854775808 127 0 7).1.lo = 18446744073709551615 ∧ (wide 6 1 true 0 9223372036854775808 127 0 7).1.hi = 18446744073709551615 ∧ (wide 6 1 true 0 9223372036854775808 127 0 7).2 = 7 := by decide
example : (wide 6 1 false 0 9223372036854775808 127 0 7).1.lo = 1 ∧ (wide 6 1 false 0 9223372036854775808 127 0 7).1.hi = 0 ∧ (wide 6 1 false 0 9223372036854775808 127 0 7).2 = 7 := by decide
example : (wide 6 2 true 11 22 0 0 7).1.lo = 11 ∧ (wide 6 2 true 11 22 0 0 7).1.hi = 22 ∧ (wide 6 2 true 11 22 0 0 7).2 = 7 := by decide
example : (wide 5 0 false 18446744073709551615 18446744073709551615 1 0 7).1.lo = 18446744073709551614 ∧ (wide 5 0 false 18446744073709551615 18446744073709551615 1 0 7).1.hi = 18446744073709551615 ∧ (wide 5 0 false 18446744073709551615 18446744073709551615 1 0 7).2 = 7 := by decide

#print axioms checked_count
#print axioms normalized_low
#print axioms normalized_rank
#print axioms normalized_word
#print axioms left_dispatch
#print axioms left_policy
#print axioms right_dispatch
#print axioms right_policy
#print axioms shift_zero
#print axioms shift_word_left
#print axioms shift_word_right_unsigned
#print axioms sign_high
#print axioms shift_word_right_signed
end Vesper.DdcWideShiftProof
