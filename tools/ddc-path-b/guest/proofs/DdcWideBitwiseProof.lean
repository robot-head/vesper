import WideBitwiseExtract

namespace Vesper.DdcWideBitwiseProof
set_option linter.unusedSimpArgs false

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456
abbrev andOp : UInt32 := 7
abbrev orOp : UInt32 := 8
abbrev xorOp : UInt32 := 9

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

theorem rank_mod (v : Pair) : rank v % M = v.lo.toNat := by
  have h := v.lo.toNat_lt
  simp [rank,M] at *

theorem rank_div (v : Pair) : rank v / M = v.hi.toNat := by
  have h := v.lo.toNat_lt
  simp [rank,M] at *
  omega

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank,M,W] at *
  omega

theorem and_rank (a b : Pair) :
    rank (pair (a.lo &&& b.lo) (a.hi &&& b.hi)) = rank a &&& rank b := by
  have low : (rank a &&& rank b) % M = a.lo.toNat &&& b.lo.toNat := by
    change (rank a &&& rank b) % 2^64 = _
    rw [Nat.and_mod_two_pow]
    change rank a % M &&& rank b % M = _
    rw [rank_mod, rank_mod]
  have high : (rank a &&& rank b) / M = a.hi.toNat &&& b.hi.toNat := by
    change (rank a &&& rank b) / 2^64 = _
    rw [Nat.and_div_two_pow]
    change rank a / M &&& rank b / M = _
    rw [rank_div, rank_div]
  have combine := Nat.mod_add_div (rank a &&& rank b) M
  change (a.lo &&& b.lo).toNat + M*(a.hi &&& b.hi).toNat = rank a &&& rank b
  rw [UInt64.toNat_and, UInt64.toNat_and, ← low, ← high]
  exact combine

theorem or_rank (a b : Pair) :
    rank (pair (a.lo ||| b.lo) (a.hi ||| b.hi)) = rank a ||| rank b := by
  have low : (rank a ||| rank b) % M = a.lo.toNat ||| b.lo.toNat := by
    change (rank a ||| rank b) % 2^64 = _
    rw [Nat.or_mod_two_pow]
    change rank a % M ||| rank b % M = _
    rw [rank_mod, rank_mod]
  have high : (rank a ||| rank b) / M = a.hi.toNat ||| b.hi.toNat := by
    change (rank a ||| rank b) / 2^64 = _
    rw [Nat.or_div_two_pow]
    change rank a / M ||| rank b / M = _
    rw [rank_div, rank_div]
  have combine := Nat.mod_add_div (rank a ||| rank b) M
  change (a.lo ||| b.lo).toNat + M*(a.hi ||| b.hi).toNat = rank a ||| rank b
  rw [UInt64.toNat_or, UInt64.toNat_or, ← low, ← high]
  exact combine

theorem xor_rank (a b : Pair) :
    rank (pair (a.lo ^^^ b.lo) (a.hi ^^^ b.hi)) = rank a ^^^ rank b := by
  have low : (rank a ^^^ rank b) % M = a.lo.toNat ^^^ b.lo.toNat := by
    change (rank a ^^^ rank b) % 2^64 = _
    rw [Nat.xor_mod_two_pow]
    change rank a % M ^^^ rank b % M = _
    rw [rank_mod, rank_mod]
  have high : (rank a ^^^ rank b) / M = a.hi.toNat ^^^ b.hi.toNat := by
    change (rank a ^^^ rank b) / 2^64 = _
    rw [Nat.xor_div_two_pow]
    change rank a / M ^^^ rank b / M = _
    rw [rank_div, rank_div]
  have combine := Nat.mod_add_div (rank a ^^^ rank b) M
  change (a.lo ^^^ b.lo).toNat + M*(a.hi ^^^ b.hi).toNat = rank a ^^^ rank b
  rw [UInt64.toNat_xor, UInt64.toNat_xor, ← low, ← high]
  exact combine

theorem and_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide andOp mode sign lo hi other_lo other_hi fault =
      (pair (lo &&& other_lo) (hi &&& other_hi), fault) := by
  simp [wide, andOp, orOp, xorOp, Id.run, pure, pair]

theorem and_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide andOp mode sign lo hi other_lo other_hi fault).1 =
      rank (pair lo hi) &&& rank (pair other_lo other_hi) ∧
    (wide andOp mode sign lo hi other_lo other_hi fault).2 = fault := by
  rw [and_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  exact and_rank (pair lo hi) (pair other_lo other_hi)

theorem or_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide orOp mode sign lo hi other_lo other_hi fault =
      (pair (lo ||| other_lo) (hi ||| other_hi), fault) := by
  simp [wide, andOp, orOp, xorOp, Id.run, pure, pair]

theorem or_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide orOp mode sign lo hi other_lo other_hi fault).1 =
      rank (pair lo hi) ||| rank (pair other_lo other_hi) ∧
    (wide orOp mode sign lo hi other_lo other_hi fault).2 = fault := by
  rw [or_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  exact or_rank (pair lo hi) (pair other_lo other_hi)

theorem xor_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide xorOp mode sign lo hi other_lo other_hi fault =
      (pair (lo ^^^ other_lo) (hi ^^^ other_hi), fault) := by
  simp [wide, andOp, orOp, xorOp, Id.run, pure, pair]

theorem xor_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide xorOp mode sign lo hi other_lo other_hi fault).1 =
      rank (pair lo hi) ^^^ rank (pair other_lo other_hi) ∧
    (wide xorOp mode sign lo hi other_lo other_hi fault).2 = fault := by
  rw [xor_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  exact xor_rank (pair lo hi) (pair other_lo other_hi)

-- Exact full caller controls for independent limb values and sign/mode selection.
example : (wide 7 0 false 5 8 3 4 7).1.lo = 1 ∧ (wide 7 0 false 5 8 3 4 7).1.hi = 0 ∧ (wide 7 0 false 5 8 3 4 7).2 = 7 := by decide
example : (wide 8 1 true 5 8 3 4 7).1.lo = 7 ∧ (wide 8 1 true 5 8 3 4 7).1.hi = 12 ∧ (wide 8 1 true 5 8 3 4 7).2 = 7 := by decide
example : (wide 9 2 true 5 8 3 4 7).1.lo = 6 ∧ (wide 9 2 true 5 8 3 4 7).1.hi = 12 ∧ (wide 9 2 true 5 8 3 4 7).2 = 7 := by decide
example : (wide 7 2 true 0 0 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 7 2 true 0 0 18446744073709551615 18446744073709551615 7).1.hi = 0 ∧ (wide 7 2 true 0 0 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 7 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.lo = 18446744073709551615 ∧ (wide 7 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.hi = 18446744073709551615 ∧ (wide 7 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 8 0 true 0 9223372036854775808 1 0 7).1.lo = 1 ∧ (wide 8 0 true 0 9223372036854775808 1 0 7).1.hi = 9223372036854775808 ∧ (wide 8 0 true 0 9223372036854775808 1 0 7).2 = 7 := by decide
example : (wide 9 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 9 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.hi = 0 ∧ (wide 9 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 9 1 true 0 9223372036854775808 0 9223372036854775808 7).1.lo = 0 ∧ (wide 9 1 true 0 9223372036854775808 0 9223372036854775808 7).1.hi = 0 ∧ (wide 9 1 true 0 9223372036854775808 0 9223372036854775808 7).2 = 7 := by decide

#print axioms rank_mod
#print axioms rank_div
#print axioms rank_bound
#print axioms and_rank
#print axioms or_rank
#print axioms xor_rank
#print axioms and_dispatch
#print axioms and_policy
#print axioms or_dispatch
#print axioms or_policy
#print axioms xor_dispatch
#print axioms xor_policy
end Vesper.DdcWideBitwiseProof
