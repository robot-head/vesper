import WideProductExtract

namespace Vesper.DdcWideProductProof
set_option linter.unusedSimpArgs false

abbrev B : Nat := 4294967296
abbrev M : Nat := 18446744073709551616

theorem small_product (u v : Nat) (hu : u < B) (hv : v < B) : u*v < M := by
  have h := Nat.mul_le_mul (show u ≤ B-1 by omega) (show v ≤ B-1 by omega)
  simp [B, M] at *
  omega

theorem word_product (u v : Nat) (hu : u < M) (hv : v < M) : u*v < M*M := by
  have h := Nat.mul_le_mul (show u ≤ M-1 by omega) (show v ≤ M-1 by omega)
  simp [B, M] at *
  omega

theorem shr32 (x : UInt64) :
    (wrapping_shr_u64 x 32).toNat = x.toNat / B := by
  simp [wrapping_shr_u64, Id.run, pure, UInt64.toNat_and, UInt64.toNat_sub,
    UInt64.toNat_ofBitVec, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change (x.toNat / B ||| x.toNat * B % M) &&& (2^32-1) = x.toNat / B
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
  have dvd : 2^32 ∣ M := by decide
  rw [Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod_left, Nat.or_zero]
  apply Nat.mod_eq_of_lt
  have h := x.toNat_lt
  change x.toNat / 4294967296 < 4294967296
  omega

theorem and32 (x : UInt64) :
    (x &&& 4294967295).toNat = x.toNat % B := by
  rw [UInt64.toNat_and]
  change x.toNat &&& (2^32-1) = x.toNat % 2^32
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem limb_expansion (a0 a1 b0 b1 : Nat) :
    (a0+B*a1)*(b0+B*b1) =
      a0*b0 + B*(a0*b1+a1*b0) + M*(a1*b1) := by
  change (a0+B*a1)*(b0+B*b1) =
      a0*b0 + B*(a0*b1+a1*b0) + (B*B)*(a1*b1)
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem carry_expansion (l f s h : Nat) :
    l + B*(f+s)+M*h =
      l%B + B*((l/B+f%B+s%B)%B) +
      M*(h+f/B+s/B+(l/B+f%B+s%B)/B) := by
  calc l + B*(f+s)+M*h =
      (l%B+B*(l/B)) + B*((f%B+B*(f/B))+(s%B+B*(s/B))) + M*h := by
        rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]
  _ = l%B + B*(l/B+f%B+s%B) + M*(h+f/B+s/B) := by
        change (l%B+B*(l/B)) + B*((f%B+B*(f/B))+(s%B+B*(s/B))) + (B*B)*h =
          l%B + B*(l/B+f%B+s%B) + (B*B)*(h+f/B+s/B)
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
  _ = l%B + B*((l/B+f%B+s%B)%B+B*((l/B+f%B+s%B)/B)) + M*(h+f/B+s/B) := by
        rw [Nat.mod_add_div]
  _ = l%B + B*((l/B+f%B+s%B)%B) +
      M*(h+f/B+s/B+(l/B+f%B+s%B)/B) := by
        change l%B + B*((l/B+f%B+s%B)%B+B*((l/B+f%B+s%B)/B)) + (B*B)*(h+f/B+s/B) =
          l%B + B*((l/B+f%B+s%B)%B) + (B*B)*(h+f/B+s/B+(l/B+f%B+s%B)/B)
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl

def low_part (a b : Nat) : Nat := (a%B)*(b%B)
def first_part (a b : Nat) : Nat := (a%B)*(b/B)
def second_part (a b : Nat) : Nat := (a/B)*(b%B)
def high_part (a b : Nat) : Nat := (a/B)*(b/B)
def middle (a b : Nat) : Nat :=
  low_part a b / B + first_part a b % B + second_part a b % B
def low_word (a b : Nat) : Nat := low_part a b % B + B*(middle a b % B)
def high_word (a b : Nat) : Nat :=
  high_part a b + first_part a b / B + second_part a b / B + middle a b / B

theorem model_exact (a b : Nat) :
    a*b = low_word a b + M * high_word a b := by
  calc a*b = (a%B+B*(a/B))*(b%B+B*(b/B)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = low_part a b+B*(first_part a b+second_part a b)+M*high_part a b := by
      rw [limb_expansion]
      rfl
    _ = low_word a b + M*high_word a b := by
      rw [carry_expansion]
      rfl

theorem low_bound (a b : Nat) : low_word a b < M := by
  have l := Nat.mod_lt (low_part a b) (show 0 < B by decide)
  have mid := Nat.mod_lt (middle a b) (show 0 < B by decide)
  unfold low_word
  simp only [B,M] at *
  omega

theorem high_bound (a b : Nat) (ha : a < M) (hb : b < M) : high_word a b < M := by
  have h := word_product a b ha hb
  rw [model_exact] at h
  simp only [M] at *
  omega

theorem low_model (a b : Nat) :
    (a*b) % M = low_word a b := by
  rw [model_exact, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_bound a b)]

theorem multiply_exact (a b : UInt64) :
    (multiply a b).lo.toNat + M*(multiply a b).hi.toNat = a.toNat*b.toNat := by
  have ha : a.toNat < M := a.toNat_lt
  have hb : b.toNat < M := b.toNat_lt
  have a0 : a.toNat%B < B := Nat.mod_lt _ (by decide)
  have b0 : b.toNat%B < B := Nat.mod_lt _ (by decide)
  have a1 : a.toNat/B < B := by
    simp only [B,M] at *
    omega
  have b1 : b.toNat/B < B := by
    simp only [B,M] at *
    omega
  have l : low_part a.toNat b.toNat < M := small_product _ _ a0 b0
  have f : first_part a.toNat b.toNat < M := small_product _ _ a0 b1
  have s : second_part a.toNat b.toNat < M := small_product _ _ a1 b0
  have h : high_part a.toNat b.toNat < M := small_product _ _ a1 b1
  have mid : middle a.toNat b.toNat < M := by
    have f0 := Nat.mod_lt (first_part a.toNat b.toNat) (show 0 < B by decide)
    have s0 := Nat.mod_lt (second_part a.toNat b.toNat) (show 0 < B by decide)
    unfold middle
    simp only [B,M] at *
    omega
  have high := high_bound a.toNat b.toNat ha hb
  simp only [multiply, «$block_multiply_0», pair, «$block_pair_0», Id.run, Pure.pure,
    UInt64.toNat_mul, UInt64.toNat_add, and32, shr32]
  change a.toNat*b.toNat % M +
    M*((((high_part a.toNat b.toNat % M + first_part a.toNat b.toNat % M / B) % M
       + second_part a.toNat b.toNat % M / B) % M
       + ((low_part a.toNat b.toNat % M / B + first_part a.toNat b.toNat % M % B) % M
          + second_part a.toNat b.toNat % M % B) % M / B) % M) = a.toNat*b.toNat
  have mid0 : low_part a.toNat b.toNat/B + first_part a.toNat b.toNat%B < M := by
    unfold middle at mid
    omega
  have high0 : high_part a.toNat b.toNat + first_part a.toNat b.toNat/B < M := by
    unfold high_word at high
    simp only [B,M] at *
    omega
  have high1 : high_part a.toNat b.toNat + first_part a.toNat b.toNat/B +
      second_part a.toNat b.toNat/B < M := by
    unfold high_word at high
    simp only [B,M] at *
    omega
  simp only [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt f, Nat.mod_eq_of_lt s, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt mid0, Nat.mod_eq_of_lt high0, Nat.mod_eq_of_lt high1]
  change a.toNat*b.toNat % M + M*((high_part a.toNat b.toNat + first_part a.toNat b.toNat/B +
    second_part a.toNat b.toNat/B + middle a.toNat b.toNat % M / B) % M) = a.toNat*b.toNat
  rw [Nat.mod_eq_of_lt mid]
  change a.toNat*b.toNat % M + M*(high_word a.toNat b.toNat % M) = a.toNat*b.toNat
  rw [Nat.mod_eq_of_lt high, low_model, ← model_exact]

theorem multiply_words (a b : UInt64) :
    (multiply a b).lo.toNat = a.toNat*b.toNat % M ∧
    (multiply a b).hi.toNat = a.toNat*b.toNat / M := by
  have exactness := multiply_exact a b
  have loBound : (multiply a b).lo.toNat < M := (multiply a b).lo.toNat_lt
  have hiBound : (multiply a b).hi.toNat < M := (multiply a b).hi.toNat_lt
  have low := congrArg (fun n : Nat => n % M) exactness
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt loBound] at low
  refine ⟨low, ?_⟩
  have div := Nat.mod_add_div (a.toNat*b.toNat) M
  rw [← low] at div
  simp only [M] at *
  omega


abbrev W : Nat := 340282366920938463463374607431768211456
abbrev mulOp : UInt32 := 2
abbrev wrapMode : UInt32 := 0
abbrev satMode : UInt32 := 1
abbrev checkedMode : UInt32 := 2
abbrev overflowFault : UInt32 := 2
abbrev wordMask : UInt64 := 18446744073709551615

def rank (v : Pair) : Nat := v.lo.toNat + M*v.hi.toNat

def zPart (a b : Pair) : Pair := multiply a.lo b.lo
def xPart (a b : Pair) : Pair := multiply a.lo b.hi
def yPart (a b : Pair) : Pair := multiply a.hi b.lo

theorem rank_bound (v : Pair) : rank v < W := by
  have lo := v.lo.toNat_lt
  have hi := v.hi.toNat_lt
  simp [rank,M,W] at *
  omega

theorem product_decomp (a b : Pair) :
    rank a * rank b =
      (zPart a b).lo.toNat +
      M*((zPart a b).hi.toNat + (xPart a b).lo.toNat + (yPart a b).lo.toNat) +
      W*((xPart a b).hi.toNat + (yPart a b).hi.toNat + a.hi.toNat*b.hi.toNat) := by
  have zr := multiply_exact a.lo b.lo
  have xr := multiply_exact a.lo b.hi
  have yr := multiply_exact a.hi b.lo
  calc rank a * rank b =
      a.lo.toNat*b.lo.toNat + M*(a.lo.toNat*b.hi.toNat + a.hi.toNat*b.lo.toNat) +
      W*(a.hi.toNat*b.hi.toNat) := by
        change (a.lo.toNat + M*a.hi.toNat)*(b.lo.toNat + M*b.hi.toNat) =
          a.lo.toNat*b.lo.toNat + M*(a.lo.toNat*b.hi.toNat + a.hi.toNat*b.lo.toNat) +
          (M*M)*(a.hi.toNat*b.hi.toNat)
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
    _ = _ := by
      rw [← zr, ← xr, ← yr]
      change (zPart a b).lo.toNat + M*(zPart a b).hi.toNat +
        M*(((xPart a b).lo.toNat + M*(xPart a b).hi.toNat) +
          ((yPart a b).lo.toNat + M*(yPart a b).hi.toNat)) +
        (M*M)*(a.hi.toNat*b.hi.toNat) =
        (zPart a b).lo.toNat +
        M*((zPart a b).hi.toNat + (xPart a b).lo.toNat + (yPart a b).lo.toNat) +
        (M*M)*((xPart a b).hi.toNat + (yPart a b).hi.toNat + a.hi.toNat*b.hi.toNat)
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl

def productFlag (a b : Pair) : Bool :=
  (a.hi != 0 && b.hi != 0)
    || (xPart a b).hi != 0
    || (yPart a b).hi != 0
    || decide ((zPart a b).hi + (xPart a b).lo < (zPart a b).hi)
    || decide ((zPart a b).hi + (xPart a b).lo + (yPart a b).lo <
      (zPart a b).hi + (xPart a b).lo)

theorem product_pair (a b : Pair) (incoming : Bool) :
    (product a b incoming).1 =
      pair (zPart a b).lo ((zPart a b).hi + (xPart a b).lo + (yPart a b).lo) := by
  simp [product, zPart, xPart, yPart, Id.run, pure, pair]
  (repeat' split) <;> simp_all

theorem product_flag (a b : Pair) (incoming : Bool) :
    (product a b incoming).2 = productFlag a b := by
  simp [product, productFlag, zPart, xPart, yPart, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> omega

theorem triple_carry (z x y : UInt64) :
    (decide (z+x < z) || decide (z+x+y < z+x)) = true ↔
      M ≤ z.toNat+x.toNat+y.toNat := by
  have hz := z.toNat_lt
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, M]
  omega

theorem product_payload (a b : Pair) (incoming : Bool) :
    rank (product a b incoming).1 = (rank a * rank b) % W := by
  rw [product_pair, product_decomp]
  have zl := (zPart a b).lo.toNat_lt
  have zh := (zPart a b).hi.toNat_lt
  have xl := (xPart a b).lo.toNat_lt
  have yl := (yPart a b).lo.toNat_lt
  simp [rank, pair, Id.run, pure, UInt64.toNat_add, M, W] at *
  omega

theorem product_overflow (a b : Pair) (incoming : Bool) :
    (product a b incoming).2 = true ↔ W ≤ rank a * rank b := by
  rw [product_flag, product_decomp]
  have zl := (zPart a b).lo.toNat_lt
  have zh := (zPart a b).hi.toNat_lt
  have xl := (xPart a b).lo.toNat_lt
  have yl := (yPart a b).lo.toNat_lt
  have hh : (a.hi != 0 && b.hi != 0) = true ↔ 0 < a.hi.toNat*b.hi.toNat := by
    simp [← UInt64.toNat_inj, Nat.pos_iff_ne_zero, Nat.mul_eq_zero]
  have carries := triple_carry (zPart a b).hi (xPart a b).lo (yPart a b).lo
  unfold productFlag
  simp only [Bool.or_assoc]
  rw [Bool.or_eq_true, hh, Bool.or_eq_true, Bool.or_eq_true, carries]
  simp [← UInt64.toNat_inj, M, W] at *
  omega

def maximum : Pair := pair wordMask wordMask

theorem maximum_rank : rank maximum = W-1 := by decide

theorem wrap_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp wrapMode false lo hi other_lo other_hi fault =
      ((product (pair lo hi) (pair other_lo other_hi) false).1, fault) := by
  simp [wide, mulOp, wrapMode, Id.run, pure, pair]

theorem checked_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp checkedMode false lo hi other_lo other_hi fault =
      ((product (pair lo hi) (pair other_lo other_hi) false).1,
        if (product (pair lo hi) (pair other_lo other_hi) false).2 then overflowFault else fault) := by
  simp [wide, mulOp, checkedMode, overflowFault, Id.run, pure, pair]
  (repeat' split) <;> simp_all

theorem sat_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp satMode false lo hi other_lo other_hi fault =
      (if (product (pair lo hi) (pair other_lo other_hi) false).2 then maximum
        else (product (pair lo hi) (pair other_lo other_hi) false).1, fault) := by
  simp [wide, mulOp, satMode, maximum, wordMask, Id.run, pure, pair]
  (repeat' split) <;> simp_all

theorem wrap_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide mulOp wrapMode false lo hi other_lo other_hi fault).1 =
      (rank (pair lo hi)*rank (pair other_lo other_hi))%W ∧
    (wide mulOp wrapMode false lo hi other_lo other_hi fault).2 = fault := by
  rw [wrap_dispatch]
  simp [product_payload]

theorem checked_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide mulOp checkedMode false lo hi other_lo other_hi fault).1 =
      (rank (pair lo hi)*rank (pair other_lo other_hi))%W ∧
    (wide mulOp checkedMode false lo hi other_lo other_hi fault).2 =
      if W ≤ rank (pair lo hi)*rank (pair other_lo other_hi) then overflowFault else fault := by
  rw [checked_dispatch]
  simp [product_payload, product_overflow]

theorem sat_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide mulOp satMode false lo hi other_lo other_hi fault).1 =
      min (rank (pair lo hi)*rank (pair other_lo other_hi)) (W-1) ∧
    (wide mulOp satMode false lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_dispatch]
  simp only [Prod.fst, Prod.snd, and_true]
  split
  · rename_i overflow
    have h := (product_overflow _ _ _).mp overflow
    rw [maximum_rank]
    omega
  · rename_i noOverflow
    have h : ¬ W ≤ rank (pair lo hi)*rank (pair other_lo other_hi) :=
      fun h => noOverflow ((product_overflow _ _ _).mpr h)
    rw [product_payload, Nat.mod_eq_of_lt (by omega)]
    omega

-- Actual full multiply caller checked, wrap and clamp controls.
example : (wide 2 2 false 0 1 0 1 7).1.lo = 0 ∧ (wide 2 2 false 0 1 0 1 7).1.hi = 0 ∧ (wide 2 2 false 0 1 0 1 7).2 = 2 := by decide
example : (wide 2 2 false 18446744073709551615 0 0 2 7).1.lo = 0 ∧ (wide 2 2 false 18446744073709551615 0 0 2 7).1.hi = 18446744073709551614 ∧ (wide 2 2 false 18446744073709551615 0 0 2 7).2 = 2 := by decide
example : (wide 2 2 false 18446744073709551615 0 2 1 7).1.lo = 18446744073709551614 ∧ (wide 2 2 false 18446744073709551615 0 2 1 7).1.hi = 0 ∧ (wide 2 2 false 18446744073709551615 0 2 1 7).2 = 2 := by decide
example : (wide 2 2 false 2 1 18446744073709551615 0 7).1.lo = 18446744073709551614 ∧ (wide 2 2 false 2 1 18446744073709551615 0 7).1.hi = 0 ∧ (wide 2 2 false 2 1 18446744073709551615 0 7).2 = 2 := by decide
example : (wide 2 2 false 0 0 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 2 2 false 0 0 18446744073709551615 18446744073709551615 7).1.hi = 0 ∧ (wide 2 2 false 0 0 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 2 2 false 18446744073709551615 0 18446744073709551615 0 7).1.lo = 1 ∧ (wide 2 2 false 18446744073709551615 0 18446744073709551615 0 7).1.hi = 18446744073709551614 ∧ (wide 2 2 false 18446744073709551615 0 18446744073709551615 0 7).2 = 7 := by decide
example : (wide 2 2 false 1 0 18446744073709551615 18446744073709551615 7).1.lo = 18446744073709551615 ∧ (wide 2 2 false 1 0 18446744073709551615 18446744073709551615 7).1.hi = 18446744073709551615 ∧ (wide 2 2 false 1 0 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 2 2 false 18446744073709551615 18446744073709551615 2 0 7).1.lo = 18446744073709551614 ∧ (wide 2 2 false 18446744073709551615 18446744073709551615 2 0 7).1.hi = 18446744073709551615 ∧ (wide 2 2 false 18446744073709551615 18446744073709551615 2 0 7).2 = 2 := by decide
example : (wide 2 1 false 0 1 0 1 7).1.lo = 18446744073709551615 ∧ (wide 2 1 false 0 1 0 1 7).1.hi = 18446744073709551615 ∧ (wide 2 1 false 0 1 0 1 7).2 = 7 := by decide
example : (wide 2 1 false 18446744073709551615 0 2 1 7).1.lo = 18446744073709551615 ∧ (wide 2 1 false 18446744073709551615 0 2 1 7).1.hi = 18446744073709551615 ∧ (wide 2 1 false 18446744073709551615 0 2 1 7).2 = 7 := by decide
example : (wide 2 1 false 18446744073709551615 0 18446744073709551615 0 7).1.lo = 1 ∧ (wide 2 1 false 18446744073709551615 0 18446744073709551615 0 7).1.hi = 18446744073709551614 ∧ (wide 2 1 false 18446744073709551615 0 18446744073709551615 0 7).2 = 7 := by decide
example : (wide 2 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.lo = 1 ∧ (wide 2 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.hi = 0 ∧ (wide 2 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 2 0 false 0 1 0 1 7).1.lo = 0 ∧ (wide 2 0 false 0 1 0 1 7).1.hi = 0 ∧ (wide 2 0 false 0 1 0 1 7).2 = 7 := by decide
example : (wide 2 0 false 18446744073709551615 0 2 1 7).1.lo = 18446744073709551614 ∧ (wide 2 0 false 18446744073709551615 0 2 1 7).1.hi = 0 ∧ (wide 2 0 false 18446744073709551615 0 2 1 7).2 = 7 := by decide

#print axioms small_product
#print axioms word_product
#print axioms shr32
#print axioms and32
#print axioms limb_expansion
#print axioms carry_expansion
#print axioms model_exact
#print axioms low_bound
#print axioms high_bound
#print axioms low_model
#print axioms multiply_exact
#print axioms multiply_words
#print axioms rank_bound
#print axioms product_decomp
#print axioms product_pair
#print axioms product_flag
#print axioms triple_carry
#print axioms product_payload
#print axioms product_overflow
#print axioms maximum_rank
#print axioms wrap_dispatch
#print axioms checked_dispatch
#print axioms sat_dispatch
#print axioms wrap_policy
#print axioms checked_policy
#print axioms sat_policy
end Vesper.DdcWideProductProof
