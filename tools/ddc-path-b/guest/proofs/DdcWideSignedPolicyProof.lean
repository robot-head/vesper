import WideSignedPolicyExtract

namespace Vesper.DdcWideSignedPolicyProof
set_option linter.unusedSimpArgs false

abbrev M : Nat := 18446744073709551616
abbrev W : Nat := 340282366920938463463374607431768211456

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank, M, W] at *
  omega

theorem carry_exact (b : Bool) : (carry b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem low_carry (x y : UInt64) :
    (carry (decide ((x+y) < x))).toNat = (x.toNat+y.toNat)/M := by
  -- convert actual Bool comparison, modular low word, and borrow/carry condition
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp [carry, Id.run, pure, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, M]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] <;> omega

theorem add_exact (a b : Pair) :
    rank (add a b) = (rank a + rank b) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  have bl := b.lo.toNat_lt
  have bh := b.hi.toNat_lt
  simp [rank, add, pair, Id.run, pure, UInt64.toNat_add, low_carry]
  simp only [M,W] at *
  omega

theorem neg_exact (a : Pair) :
    rank (neg a) = (W-rank a) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  simp [rank, neg, pair, carry, Id.run, pure, UInt64.toNat_add,
    UInt64.toNat_sub, UInt64.toNat_not]
  (repeat' split) <;> simp_all [← UInt64.toNat_inj, UInt64.size, M, W] <;> omega

theorem sub_exact (a b : Pair) :
    rank (add a (neg b)) = (W+rank a-rank b)%W := by
  rw [add_exact, neg_exact]
  have ha := rank_bound a
  have hb := rank_bound b
  simp only [M,W] at *
  omega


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

def overflowAdd (a b : Pair) : Bool :=
  negative a == negative b && negative a != negative (add a b)

def overflowSub (a b : Pair) : Bool :=
  negative a != negative b && negative a != negative (add a (neg b))

abbrev outside (x : Int) : Prop := x < -(H : Int) ∨ (H : Int) ≤ x

def wrapSigned (x : Int) : Int :=
  if x < -(H : Int) then x + (W : Int) else if (H : Int) ≤ x then x - W else x

def clampSigned (x : Int) : Int :=
  if x < -(H : Int) then -(H : Int) else if (H : Int) ≤ x then (H : Int)-1 else x

theorem add_policy (a b : Pair) :
    signedRank (add a b) = wrapSigned (signedRank a + signedRank b) ∧
    (overflowAdd a b = true ↔ outside (signedRank a + signedRank b)) := by
  have ha := rank_bound a
  have hb := rank_bound b
  have hr := rank_bound (add a b)
  have h := add_exact a b
  unfold signedRank overflowAdd wrapSigned outside
  rw [sign_rank a, sign_rank b, sign_rank (add a b)]
  simp only [H, W] at *
  (repeat' split) <;> simp_all <;> omega

theorem sub_policy (a b : Pair) :
    signedRank (add a (neg b)) = wrapSigned (signedRank a - signedRank b) ∧
    (overflowSub a b = true ↔ outside (signedRank a - signedRank b)) := by
  have ha := rank_bound a
  have hb := rank_bound b
  have hr := rank_bound (add a (neg b))
  have h := sub_exact a b
  unfold signedRank overflowSub wrapSigned outside
  rw [sign_rank a, sign_rank b, sign_rank (add a (neg b))]
  simp only [H, W] at *
  (repeat' split) <;> simp_all <;> omega

def minimum : Pair := pair 0 9223372036854775808
def maximum : Pair := pair 18446744073709551615 9223372036854775807

theorem minimum_rank : signedRank minimum = -(H : Int) := by decide
theorem maximum_rank : signedRank maximum = (H : Int)-1 := by decide

theorem checked_add_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 0 2 true lo hi other_lo other_hi fault =
      (add (pair lo hi) (pair other_lo other_hi),
        if overflowAdd (pair lo hi) (pair other_lo other_hi) then 2 else fault) := by
  simp [wide, Id.run, pure, overflowAdd, negative, pair]
  (repeat' split) <;> simp_all

theorem checked_sub_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 1 2 true lo hi other_lo other_hi fault =
      (add (pair lo hi) (neg (pair other_lo other_hi)),
        if overflowSub (pair lo hi) (pair other_lo other_hi) then 2 else fault) := by
  simp [wide, Id.run, pure, overflowSub, negative, pair]
  (repeat' split) <;> simp_all

theorem sat_add_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 0 1 true lo hi other_lo other_hi fault =
      (if overflowAdd (pair lo hi) (pair other_lo other_hi) then
          if negative (pair lo hi) then minimum else maximum
        else add (pair lo hi) (pair other_lo other_hi), fault) := by
  simp [wide, Id.run, pure, overflowAdd, negative, minimum, maximum, pair]
  (repeat' split) <;> simp_all

theorem sat_sub_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide 1 1 true lo hi other_lo other_hi fault =
      (if overflowSub (pair lo hi) (pair other_lo other_hi) then
          if negative (pair lo hi) then minimum else maximum
        else add (pair lo hi) (neg (pair other_lo other_hi)), fault) := by
  simp [wide, Id.run, pure, overflowSub, negative, minimum, maximum, pair]
  (repeat' split) <;> simp_all

theorem checked_add_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    signedRank (wide 0 2 true lo hi other_lo other_hi fault).1 =
      wrapSigned (signedRank (pair lo hi) + signedRank (pair other_lo other_hi)) ∧
    (wide 0 2 true lo hi other_lo other_hi fault).2 =
      if outside (signedRank (pair lo hi) + signedRank (pair other_lo other_hi)) then 2 else fault := by
  rw [checked_add_dispatch]
  have h := add_policy (pair lo hi) (pair other_lo other_hi)
  simp [h.1, h.2]

theorem checked_sub_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    signedRank (wide 1 2 true lo hi other_lo other_hi fault).1 =
      wrapSigned (signedRank (pair lo hi) - signedRank (pair other_lo other_hi)) ∧
    (wide 1 2 true lo hi other_lo other_hi fault).2 =
      if outside (signedRank (pair lo hi) - signedRank (pair other_lo other_hi)) then 2 else fault := by
  rw [checked_sub_dispatch]
  have h := sub_policy (pair lo hi) (pair other_lo other_hi)
  simp [h.1, h.2]


theorem signed_negative (v : Pair) : negative v = true ↔ signedRank v < 0 := by
  have hv := rank_bound v
  unfold signedRank
  cases h : negative v <;> simp [h,W] at * <;> omega

theorem saturate_add_math (a b : Pair) :
    signedRank (if overflowAdd a b then if negative a then minimum else maximum else add a b) =
      clampSigned (signedRank a + signedRank b) := by
  have ha := signed_bound a
  have hb := signed_bound b
  have h := add_policy a b
  have sa := signed_negative a
  have sb := signed_negative b
  by_cases ov : overflowAdd a b = true
  · have outsideRange := h.2.mp ov
    have signs : negative a = negative b := by
      have hh := ov
      simp [overflowAdd] at hh
      exact hh.1
    cases na : negative a <;> cases nb : negative b <;> simp [na,nb] at signs
    all_goals
      simp [ov,na,nb,minimum_rank,maximum_rank,clampSigned] at *
      unfold outside at outsideRange
      simp only [H] at *
      (repeat' split) <;> omega
  · have insideRange : ¬ outside (signedRank a + signedRank b) :=
      fun out => ov (h.2.mpr out)
    simp [ov,h.1,clampSigned,wrapSigned]
    unfold outside at insideRange
    simp only [H,W] at *
    (repeat' split) <;> omega

theorem saturate_sub_math (a b : Pair) :
    signedRank (if overflowSub a b then if negative a then minimum else maximum else add a (neg b)) =
      clampSigned (signedRank a - signedRank b) := by
  have ha := signed_bound a
  have hb := signed_bound b
  have h := sub_policy a b
  have sa := signed_negative a
  have sb := signed_negative b
  by_cases ov : overflowSub a b = true
  · have outsideRange := h.2.mp ov
    have signs : negative a ≠ negative b := by
      have hh := ov
      simp [overflowSub] at hh
      exact hh.1
    cases na : negative a <;> cases nb : negative b <;> simp [na,nb] at signs
    all_goals
      simp [ov,na,nb,minimum_rank,maximum_rank,clampSigned] at *
      unfold outside at outsideRange
      simp only [H] at *
      (repeat' split) <;> omega
  · have insideRange : ¬ outside (signedRank a - signedRank b) :=
      fun out => ov (h.2.mpr out)
    simp [ov,h.1,clampSigned,wrapSigned]
    unfold outside at insideRange
    simp only [H,W] at *
    (repeat' split) <;> omega

theorem sat_add_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    signedRank (wide 0 1 true lo hi other_lo other_hi fault).1 =
      clampSigned (signedRank (pair lo hi) + signedRank (pair other_lo other_hi)) ∧
    (wide 0 1 true lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_add_dispatch]
  simp [saturate_add_math]

theorem sat_sub_rank (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    signedRank (wide 1 1 true lo hi other_lo other_hi fault).1 =
      clampSigned (signedRank (pair lo hi) - signedRank (pair other_lo other_hi)) ∧
    (wide 1 1 true lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_sub_dispatch]
  simp [saturate_sub_math]

-- Actual emitted signed dispatch controls, including checked failure payloads.
example : (wide 0 2 true 0 0 0 0 7).1.lo = 0 ∧ (wide 0 2 true 0 0 0 0 7).1.hi = 0 ∧ (wide 0 2 true 0 0 0 0 7).2 = 7 := by decide
example : (wide 0 2 true 18446744073709551615 9223372036854775807 1 0 7).1.lo = 0 ∧ (wide 0 2 true 18446744073709551615 9223372036854775807 1 0 7).1.hi = 9223372036854775808 ∧ (wide 0 2 true 18446744073709551615 9223372036854775807 1 0 7).2 = 2 := by decide
example : (wide 0 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.lo = 18446744073709551615 ∧ (wide 0 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775807 ∧ (wide 0 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).2 = 2 := by decide
example : (wide 0 2 true 0 9223372036854775808 1 0 7).1.lo = 1 ∧ (wide 0 2 true 0 9223372036854775808 1 0 7).1.hi = 9223372036854775808 ∧ (wide 0 2 true 0 9223372036854775808 1 0 7).2 = 7 := by decide
example : (wide 1 2 true 0 9223372036854775808 1 0 7).1.lo = 18446744073709551615 ∧ (wide 1 2 true 0 9223372036854775808 1 0 7).1.hi = 9223372036854775807 ∧ (wide 1 2 true 0 9223372036854775808 1 0 7).2 = 2 := by decide
example : (wide 1 2 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 1 2 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775808 ∧ (wide 1 2 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).2 = 2 := by decide
example : (wide 1 2 true 0 9223372036854775808 0 9223372036854775808 7).1.lo = 0 ∧ (wide 1 2 true 0 9223372036854775808 0 9223372036854775808 7).1.hi = 0 ∧ (wide 1 2 true 0 9223372036854775808 0 9223372036854775808 7).2 = 7 := by decide
example : (wide 0 1 true 18446744073709551615 9223372036854775807 1 0 7).1.lo = 18446744073709551615 ∧ (wide 0 1 true 18446744073709551615 9223372036854775807 1 0 7).1.hi = 9223372036854775807 ∧ (wide 0 1 true 18446744073709551615 9223372036854775807 1 0 7).2 = 7 := by decide
example : (wide 0 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 0 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775808 ∧ (wide 0 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 1 1 true 0 9223372036854775808 1 0 7).1.lo = 0 ∧ (wide 1 1 true 0 9223372036854775808 1 0 7).1.hi = 9223372036854775808 ∧ (wide 1 1 true 0 9223372036854775808 1 0 7).2 = 7 := by decide
example : (wide 1 1 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).1.lo = 18446744073709551615 ∧ (wide 1 1 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775807 ∧ (wide 1 1 true 18446744073709551615 9223372036854775807 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 1 1 true 0 0 1 0 7).1.lo = 18446744073709551615 ∧ (wide 1 1 true 0 0 1 0 7).1.hi = 18446744073709551615 ∧ (wide 1 1 true 0 0 1 0 7).2 = 7 := by decide

#print axioms rank_bound
#print axioms carry_exact
#print axioms low_carry
#print axioms add_exact
#print axioms neg_exact
#print axioms sub_exact
#print axioms sign_high
#print axioms sign_rank
#print axioms signed_bound
#print axioms add_policy
#print axioms sub_policy
#print axioms minimum_rank
#print axioms maximum_rank
#print axioms checked_add_dispatch
#print axioms checked_sub_dispatch
#print axioms sat_add_dispatch
#print axioms sat_sub_dispatch
#print axioms checked_add_rank
#print axioms checked_sub_rank
#print axioms signed_negative
#print axioms saturate_add_math
#print axioms saturate_sub_math
#print axioms sat_add_rank
#print axioms sat_sub_rank
end Vesper.DdcWideSignedPolicyProof
