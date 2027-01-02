import WideDivisionExtract

namespace Vesper.DdcWideDivisionProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456
abbrev divOp : UInt32 := 3
abbrev remOp : UInt32 := 4
abbrev overflowFault : UInt32 := 2
abbrev runtimeFault : UInt32 := 3
abbrev bitSign : UInt64 := 9223372036854775808
abbrev wordMask : UInt64 := 18446744073709551615

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank,M,W] at *
  omega


theorem neg_exact (a : Pair) :
    rank (neg a) = (W-rank a) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  simp [rank, neg, pair, carry, Id.run, pure, UInt64.toNat_add,
    UInt64.toNat_sub, UInt64.toNat_not]
  (repeat' split) <;> simp_all [← UInt64.toNat_inj, UInt64.size, M, W] <;> omega



abbrev H : Nat := 170141183460469231731687303715884105728

def negative (v : Pair) : Bool := (v.hi &&& 9223372036854775808) != 0

def signedRank (v : Pair) : Int :=
  if negative v then (rank v : Int) - (W : Int) else rank v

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

theorem sign_rank (v : Pair) : negative v = decide (H ≤ rank v) := by
  unfold negative
  rw [sign_high]
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp only [UInt64.le_iff_toNat_le]
  change decide (9223372036854775808 ≤ v.hi.toNat) = decide (H ≤ rank v)
  by_cases h : 9223372036854775808 ≤ v.hi.toNat
  · have h' : H ≤ rank v := by
      simp [rank, H, M]
      omega
    simp [h,h']
  · have h' : ¬ H ≤ rank v := by
      simp [rank, H, M]
      omega
    simp [h,h']

theorem signed_bound (v : Pair) : -(H : Int) ≤ signedRank v ∧ signedRank v < H := by
  have hv := rank_bound v
  simp [signedRank, sign_rank, H, W] at *
  split <;> omega


theorem signed_negative (v : Pair) : negative v = true ↔ signedRank v < 0 := by
  have hv := rank_bound v
  unfold signedRank
  cases h : negative v <;> simp [h,W] at * <;> omega




def hasSign (sign : Bool) (v : Pair) : Bool := sign && negative v

def magnitude (sign : Bool) (v : Pair) : Pair :=
  if hasSign sign v then neg v else v

theorem magnitude_zero (sign : Bool) (v : Pair) :
    rank (magnitude sign v) = 0 ↔ rank v = 0 := by
  have h := rank_bound v
  unfold magnitude
  split
  · rw [neg_exact]
    simp only [W] at *
    omega
  · rfl

theorem magnitude_rank (sign : Bool) (v : Pair) :
    rank (magnitude sign v) = if sign then (signedRank v).natAbs else rank v := by
  cases sign
  · simp [magnitude,hasSign]
  · cases h : negative v
    · simp [magnitude,hasSign,h,signedRank]
    · have hn := (signed_negative v).mp h
      have ha := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn)
      have hb := rank_bound v
      have hs := sign_rank v
      simp [h] at hs
      simp [magnitude,hasSign,h,signedRank,neg_exact,H,W] at *
      omega

theorem zero_rank (v : Pair) : zero v = true ↔ rank v = 0 := by
  have hz : zero v = (v.lo == 0 && v.hi == 0) := by
    simp [zero,Id.run,pure]
    (repeat' split) <;> simp_all
  rw [hz]
  simp [rank,M,← UInt64.toNat_inj]
  omega

theorem zero_magnitude (sign : Bool) (v : Pair) :
    zero (magnitude sign v) = true ↔ rank v = 0 := by
  rw [zero_rank,magnitude_zero]

theorem minimum_condition (lo hi : UInt64) :
    lo = 0 ∧ hi = bitSign ↔ signedRank (pair lo hi) = -(H : Int) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    decide
  · intro e
    have l := lo.toNat_lt
    have h := hi.toNat_lt
    unfold signedRank at e
    rw [sign_rank] at e
    simp [rank,pair,M,H,W,Id.run,pure] at e
    simp only [← UInt64.toNat_inj]
    change lo.toNat = 0 ∧ hi.toNat = 9223372036854775808
    split at e <;> omega

theorem minus_one_condition (lo hi : UInt64) :
    lo = wordMask ∧ hi = wordMask ↔ signedRank (pair lo hi) = -1 := by
  constructor
  · rintro ⟨rfl,rfl⟩
    decide
  · intro e
    have l := lo.toNat_lt
    have h := hi.toNat_lt
    unfold signedRank at e
    rw [sign_rank] at e
    simp [rank,pair,M,H,W,Id.run,pure] at e
    simp only [← UInt64.toNat_inj]
    change lo.toNat = 18446744073709551615 ∧ hi.toNat = 18446744073709551615
    split at e <;> omega

theorem quotient_overflow_guard (sign : Bool) (lo hi other_lo other_hi : UInt64) :
    (sign = true ∧ lo = 0 ∧ hi = bitSign ∧ other_lo = wordMask ∧ other_hi = wordMask) ↔
      (sign = true ∧ signedRank (pair lo hi) = -(H : Int) ∧ signedRank (pair other_lo other_hi) = -1) := by
  rw [← minimum_condition, ← minus_one_condition]
  simp only [and_assoc]

def quotientNeg (sign : Bool) (a b : Pair) : Bool := hasSign sign a != hasSign sign b

theorem sign_math (sign : Bool) (v : Pair) :
    hasSign sign v = true ↔ sign = true ∧ signedRank v < 0 := by
  simp [hasSign,signed_negative]

theorem quotient_sign_math (sign : Bool) (a b : Pair) :
    quotientNeg sign a b = true ↔ sign = true ∧
      ((signedRank a < 0 ∧ 0 ≤ signedRank b) ∨ (0 ≤ signedRank a ∧ signedRank b < 0)) := by
  have sa := signed_negative a
  have sb := signed_negative b
  cases sign <;> cases ha : negative a <;> cases hb : negative b <;>
    simp [quotientNeg,hasSign,ha,hb] at * <;> omega

def quotientPayload (sign : Bool) (a b : Pair) : Pair :=
  let q := divide (magnitude sign a) (magnitude sign b) true
  if quotientNeg sign a b then neg q else q

def remainderPayload (sign : Bool) (a b : Pair) : Pair :=
  let r := divide (magnitude sign a) (magnitude sign b) false
  if hasSign sign a then neg r else r

theorem quotient_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide divOp mode sign lo hi other_lo other_hi fault =
      if zero (magnitude sign (pair other_lo other_hi)) then (pair 0 0, runtimeFault)
      else if sign = true ∧ lo = 0 ∧ hi = bitSign ∧ other_lo = wordMask ∧ other_hi = wordMask then
        (pair 0 0, overflowFault)
      else (quotientPayload sign (pair lo hi) (pair other_lo other_hi), fault) := by
  cases sg : sign <;> by_cases ha : hi &&& 9223372036854775808 = 0 <;>
    by_cases hb : other_hi &&& 9223372036854775808 = 0 <;>
    simp [wide, divOp, runtimeFault, overflowFault, bitSign, wordMask, quotientPayload,
      quotientNeg, magnitude, hasSign, negative, pair, Id.run, pure, sg, ha, hb] <;>
    (repeat' split) <;> simp_all

theorem remainder_dispatch (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide remOp mode sign lo hi other_lo other_hi fault =
      if zero (magnitude sign (pair other_lo other_hi)) then (pair 0 0, runtimeFault)
      else (remainderPayload sign (pair lo hi) (pair other_lo other_hi), fault) := by
  simp [wide, remOp, runtimeFault, remainderPayload, magnitude, hasSign, negative, pair, Id.run, pure]
  (repeat' split) <;> simp_all

theorem quotient_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide divOp mode sign lo hi other_lo other_hi fault =
      if rank (pair other_lo other_hi) = 0 then (pair 0 0, runtimeFault)
      else if sign = true ∧ signedRank (pair lo hi) = -(H : Int) ∧ signedRank (pair other_lo other_hi) = -1 then
        (pair 0 0, overflowFault)
      else (quotientPayload sign (pair lo hi) (pair other_lo other_hi), fault) := by
  rw [quotient_dispatch]
  simp only [zero_magnitude,quotient_overflow_guard]

theorem remainder_policy (mode : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide remOp mode sign lo hi other_lo other_hi fault =
      if rank (pair other_lo other_hi) = 0 then (pair 0 0, runtimeFault)
      else (remainderPayload sign (pair lo hi) (pair other_lo other_hi), fault) := by
  rw [remainder_dispatch]
  simp only [zero_magnitude]

theorem quotient_mode_independent (mode1 mode2 : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide divOp mode1 sign lo hi other_lo other_hi fault =
      wide divOp mode2 sign lo hi other_lo other_hi fault := by
  rw [quotient_policy,quotient_policy]

theorem remainder_mode_independent (mode1 mode2 : UInt32) (sign : Bool)
    (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide remOp mode1 sign lo hi other_lo other_hi fault =
      wide remOp mode2 sign lo hi other_lo other_hi fault := by
  rw [remainder_policy,remainder_policy]

-- Actual caller controls: faults, sign restoration, quotient/remainder and word boundary.
example : (match «wide$fuel» (m := Option) 4096 3 2 false 7 0 0 0 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 3 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 true 18446744073709551609 18446744073709551615 0 0 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 3 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 2 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 true 18446744073709551609 18446744073709551615 3 0 7 with | some r => r.1.lo == 18446744073709551614 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 true 18446744073709551609 18446744073709551615 3 0 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 false 7 0 3 0 7 with | some r => r.1.lo == 2 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 false 7 0 3 0 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 true 7 0 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 18446744073709551614 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 true 7 0 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 true 18446744073709551609 18446744073709551615 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 2 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 true 18446744073709551609 18446744073709551615 18446744073709551613 18446744073709551615 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 18446744073709551615 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 false 18446744073709551615 18446744073709551615 0 1 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 false 18446744073709551615 18446744073709551615 0 1 7 with | some r => r.1.lo == 18446744073709551615 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 1 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 3 0 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 2 | none => false) = true := by decide
example : (match «wide$fuel» (m := Option) 4096 4 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7 with | some r => r.1.lo == 0 && r.1.hi == 0 && r.2 == 7 | none => false) = true := by decide

#print axioms rank_bound
#print axioms neg_exact
#print axioms sign_high
#print axioms sign_rank
#print axioms signed_bound
#print axioms signed_negative
#print axioms magnitude_zero
#print axioms magnitude_rank
#print axioms zero_rank
#print axioms zero_magnitude
#print axioms minimum_condition
#print axioms minus_one_condition
#print axioms quotient_overflow_guard
#print axioms sign_math
#print axioms quotient_sign_math
#print axioms quotient_dispatch
#print axioms remainder_dispatch
#print axioms quotient_policy
#print axioms remainder_policy
#print axioms quotient_mode_independent
#print axioms remainder_mode_independent
end Vesper.DdcWideDivisionProof
