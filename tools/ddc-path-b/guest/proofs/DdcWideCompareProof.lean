import CompareExtract

namespace Vesper.DdcWideCompareProof
set_option linter.unusedSimpArgs false

def unsigned (lo hi : UInt64) : Nat :=
  hi.toNat * 2^64 + lo.toNat

def signed (lo hi : UInt64) : Int :=
  if hi.toNat < 2^63 then (unsigned lo hi : Int)
  else (unsigned lo hi : Int) - 2^128

def trinary (a b : Int) : Int32 :=
  if a < b then -1 else if b < a then 1 else 0

theorem less_exact (a b : Pair) :
    less a b = true ↔ unsigned a.lo a.hi < unsigned b.lo b.hi := by
  have al := a.lo.toNat_lt
  have bl := b.lo.toNat_lt
  simp [less, unsigned, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

theorem flip_nat (hi : UInt64) :
    (hi ^^^ 9223372036854775808).toNat =
      if hi.toNat < 2^63 then hi.toNat + 2^63 else hi.toNat - 2^63 := by
  rw [UInt64.toNat_xor]
  change hi.toNat ^^^ 2^63 =
    if hi.toNat < 2^63 then hi.toNat + 2^63 else hi.toNat - 2^63
  have bound := hi.toNat_lt
  have low : (hi.toNat ^^^ 2^63) % 2^63 = hi.toNat % 2^63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have high : (hi.toNat ^^^ 2^63) / 2^63 = hi.toNat / 2^63 ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
  have splitHi := Nat.mod_add_div hi.toNat (2^63)
  have splitFlip := Nat.mod_add_div (hi.toNat ^^^ 2^63) (2^63)
  simp only [show (2^63 : Nat) = 9223372036854775808 by decide] at *
  by_cases h : hi.toNat < 9223372036854775808
  · rw [ite_eq_left h]
    have z : hi.toNat / 9223372036854775808 = 0 := Nat.div_eq_of_lt h
    simp [z] at high
    omega
  · rw [ite_eq_right h]
    have o : hi.toNat / 9223372036854775808 = 1 := by omega
    simp [o] at high
    omega

theorem signed_key (lo hi : UInt64) :
    (unsigned lo (hi ^^^ 9223372036854775808) : Int) = signed lo hi + 2^127 := by
  unfold unsigned signed
  rw [flip_nat]
  split <;> simp_all [unsigned, Int.natCast_add, Int.natCast_mul, Int.natCast_sub] <;> omega

theorem unsigned_compare (lo hi other_lo other_hi : UInt64) :
    compare lo hi other_lo other_hi false =
      trinary (unsigned lo hi) (unsigned other_lo other_hi) := by
  simp [compare, trinary, Id.run, pure, less_exact, pair]


theorem signed_compare (lo hi other_lo other_hi : UInt64) :
    compare lo hi other_lo other_hi true =
      trinary (signed lo hi) (signed other_lo other_hi) := by
  have a := signed_key lo hi
  have b := signed_key other_lo other_hi
  simp [compare, trinary, Id.run, pure, less_exact, pair]
  (repeat' split) <;> simp_all [less_exact, pair, Id.run, pure] <;> omega

theorem unsigned_injective (lo hi other_lo other_hi : UInt64) :
    unsigned lo hi = unsigned other_lo other_hi ↔ lo = other_lo ∧ hi = other_hi := by
  have l := lo.toNat_lt
  have o := other_lo.toNat_lt
  simp [unsigned, ← UInt64.toNat_inj]
  omega

theorem signed_injective (lo hi other_lo other_hi : UInt64) :
    signed lo hi = signed other_lo other_hi ↔ lo = other_lo ∧ hi = other_hi := by
  have l := lo.toNat_lt
  have o := other_lo.toNat_lt
  have hh := hi.toNat_lt
  have oh := other_hi.toNat_lt
  simp [signed, unsigned, ← UInt64.toNat_inj]
  (repeat' split) <;> omega

theorem trinary_zero (a b : Int) : trinary a b = 0 ↔ a = b := by
  unfold trinary
  (repeat' split) <;> simp_all <;> omega

theorem compare_zero (lo hi other_lo other_hi : UInt64) (sgn : Bool) :
    compare lo hi other_lo other_hi sgn = 0 ↔ lo = other_lo ∧ hi = other_hi := by
  cases sgn
  · rw [unsigned_compare, trinary_zero, Int.natCast_inj, unsigned_injective]
  · rw [signed_compare, trinary_zero, signed_injective]

-- Actual emitted comparisons: high-priority, low tie, signed extrema and equality.
example : compare 18446744073709551615 0 0 1 false = -1 := by decide
example : compare 0 1 18446744073709551615 0 false = 1 := by decide
example : compare 1 7 2 7 false = -1 := by decide
example : compare 2 7 1 7 true = 1 := by decide
example : compare 0 9223372036854775808 18446744073709551615 9223372036854775807 true = -1 := by decide
example : compare 18446744073709551615 9223372036854775807 0 9223372036854775808 true = 1 := by decide
example : compare 18446744073709551615 18446744073709551615 0 0 true = -1 := by decide
example : compare 18446744073709551615 18446744073709551615 0 0 false = 1 := by decide
example : compare 0 9223372036854775808 0 9223372036854775808 true = 0 := by decide
example : compare 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 false = 0 := by decide

#print axioms unsigned_injective
#print axioms signed_injective
#print axioms trinary_zero
#print axioms compare_zero

#print axioms less_exact
#print axioms flip_nat
#print axioms signed_key
#print axioms unsigned_compare
#print axioms signed_compare
end Vesper.DdcWideCompareProof
