import WideSignedProductExtract

namespace Vesper.DdcWideSignedProductProof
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


theorem neg_exact (a : Pair) :
    rank (neg a) = (W-rank a) % W := by
  have al := a.lo.toNat_lt
  have ah := a.hi.toNat_lt
  simp [rank, neg, pair, carry, Id.run, pure, UInt64.toNat_add,
    UInt64.toNat_sub, UInt64.toNat_not]
  (repeat' split) <;> simp_all [← UInt64.toNat_inj, UInt64.size, M, W] <;> omega


theorem less_exact (a b : Pair) :
    less a b = true ↔ rank a < rank b := by
  have al := a.lo.toNat_lt
  have bl := b.lo.toNat_lt
  simp [less, rank, M, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega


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


def magnitude (v : Pair) : Pair := if negative v then neg v else v

theorem signed_as_magnitude (v : Pair) :
    signedRank v = if negative v then -(rank (magnitude v) : Int) else rank (magnitude v) := by
  have hr := rank_bound v
  unfold signedRank magnitude
  cases h : negative v
  · simp [h]
  · have hs := sign_rank v
    simp [h] at hs
    simp [h, neg_exact, H, W] at *
    omega

def negativeProduct (a b : Pair) : Bool := negative a != negative b
def magnitudeProduct (a b : Pair) : Nat := rank (magnitude a)*rank (magnitude b)
def signedProduct (a b : Pair) : Int := signedRank a*signedRank b

theorem signed_product_math (a b : Pair) :
    signedProduct a b =
      if negativeProduct a b then -(magnitudeProduct a b : Int) else magnitudeProduct a b := by
  unfold signedProduct negativeProduct magnitudeProduct
  rw [signed_as_magnitude a, signed_as_magnitude b]
  cases ha : negative a <;> cases hb : negative b <;>
    simp [ha,hb,Int.natCast_mul,Int.mul_neg,Int.neg_mul]

def signedMinimum : Pair := pair 0 9223372036854775808
def signedMaximum : Pair := pair wordMask 9223372036854775807
def signedBound (a b : Pair) : Pair :=
  if negativeProduct a b then signedMinimum else signedMaximum

theorem minimum_rank : rank signedMinimum = H := by decide
theorem maximum_rank : rank signedMaximum = H-1 := by decide
theorem minimum_value : signedRank signedMinimum = -(H : Int) := by decide
theorem maximum_value : signedRank signedMaximum = (H : Int)-1 := by decide

theorem bound_rank (a b : Pair) :
    rank (signedBound a b) = if negativeProduct a b then H else H-1 := by
  unfold signedBound
  cases h : negativeProduct a b <;> simp [h, minimum_rank, maximum_rank]

def absProduct (a b : Pair) : Pair × Bool :=
  product (magnitude a) (magnitude b) false

def signedFlag (a b : Pair) : Bool :=
  (absProduct a b).2 || less (signedBound a b) (absProduct a b).1

def signedPayload (a b : Pair) : Pair :=
  if negativeProduct a b then neg (absProduct a b).1 else (absProduct a b).1

abbrev outside (x : Int) : Prop := x < -(H : Int) ∨ (H : Int) ≤ x

def clampSigned (x : Int) : Int :=
  if x < -(H : Int) then -(H : Int) else if (H : Int) ≤ x then (H : Int)-1 else x

theorem abs_payload (a b : Pair) :
    rank (absProduct a b).1 = magnitudeProduct a b % W := by
  exact product_payload (magnitude a) (magnitude b) false

theorem abs_overflow (a b : Pair) :
    (absProduct a b).2 = true ↔ W ≤ magnitudeProduct a b := by
  exact product_overflow (magnitude a) (magnitude b) false

theorem signed_flag_exact (a b : Pair) :
    signedFlag a b = true ↔ outside (signedProduct a b) := by
  unfold signedFlag
  rw [Bool.or_eq_true, abs_overflow, less_exact, bound_rank, abs_payload, signed_product_math]
  unfold outside
  cases h : negativeProduct a b <;> simp [h,H,W] <;> omega

theorem signed_payload_rank (a b : Pair) :
    rank (signedPayload a b) = ((signedProduct a b) % (W : Int)).toNat := by
  unfold signedPayload
  rw [signed_product_math]
  cases h : negativeProduct a b <;> simp [h,neg_exact,abs_payload,H,W] <;> omega

theorem signed_in_range (r : Pair) (x : Int)
    (hr : rank r = (x % (W : Int)).toNat)
    (hx : -(H : Int) ≤ x ∧ x < H) : signedRank r = x := by
  unfold signedRank
  rw [sign_rank]
  have rb := rank_bound r
  simp only [H,W] at *
  split <;> simp_all <;> omega

theorem wrap_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp wrapMode true lo hi other_lo other_hi fault =
      (signedPayload (pair lo hi) (pair other_lo other_hi), fault) := by
  simp [wide, mulOp, wrapMode, signedPayload, negativeProduct, absProduct, magnitude, negative, pair, Id.run, pure]
  (repeat' split) <;> simp_all

theorem checked_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp checkedMode true lo hi other_lo other_hi fault =
      (signedPayload (pair lo hi) (pair other_lo other_hi),
        if signedFlag (pair lo hi) (pair other_lo other_hi) then overflowFault else fault) := by
  simp [wide, mulOp, checkedMode, overflowFault, signedPayload, signedFlag, signedBound, signedMinimum,
    signedMaximum, wordMask, negativeProduct, absProduct, magnitude, negative, pair, Id.run, pure]
  (repeat' split) <;> simp_all

theorem sat_dispatch (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    wide mulOp satMode true lo hi other_lo other_hi fault =
      (if signedFlag (pair lo hi) (pair other_lo other_hi) then signedBound (pair lo hi) (pair other_lo other_hi)
        else signedPayload (pair lo hi) (pair other_lo other_hi), fault) := by
  simp [wide, mulOp, satMode, signedPayload, signedFlag, signedBound, signedMinimum,
    signedMaximum, wordMask, negativeProduct, absProduct, magnitude, negative, pair, Id.run, pure]
  (repeat' split) <;> simp_all

theorem wrap_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide mulOp wrapMode true lo hi other_lo other_hi fault).1 =
      (signedProduct (pair lo hi) (pair other_lo other_hi) % (W : Int)).toNat ∧
    (wide mulOp wrapMode true lo hi other_lo other_hi fault).2 = fault := by
  rw [wrap_dispatch]
  simp [signed_payload_rank]

theorem checked_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    rank (wide mulOp checkedMode true lo hi other_lo other_hi fault).1 =
      (signedProduct (pair lo hi) (pair other_lo other_hi) % (W : Int)).toNat ∧
    (wide mulOp checkedMode true lo hi other_lo other_hi fault).2 =
      if outside (signedProduct (pair lo hi) (pair other_lo other_hi)) then overflowFault else fault := by
  rw [checked_dispatch]
  simp [signed_payload_rank,signed_flag_exact]

theorem saturate_math (a b : Pair) :
    signedRank (if signedFlag a b then signedBound a b else signedPayload a b) =
      clampSigned (signedProduct a b) := by
  by_cases h : signedFlag a b = true
  · have out := (signed_flag_exact a b).mp h
    rw [signed_product_math] at out
    cases sign : negativeProduct a b <;>
      simp [h, sign, signedBound, minimum_value, maximum_value, clampSigned, signed_product_math] at *
    all_goals
      unfold outside at out
      simp only [H] at *
      (repeat' split) <;> omega
  · have inside : ¬ outside (signedProduct a b) := fun out => h ((signed_flag_exact a b).mpr out)
    have value := signed_in_range (signedPayload a b) (signedProduct a b) (signed_payload_rank a b) (by
      unfold outside at inside
      omega)
    simp [h,value,clampSigned]
    unfold outside at inside
    simp only [H,W] at *
    (repeat' split) <;> omega

theorem sat_policy (lo hi other_lo other_hi : UInt64) (fault : UInt32) :
    signedRank (wide mulOp satMode true lo hi other_lo other_hi fault).1 =
      clampSigned (signedProduct (pair lo hi) (pair other_lo other_hi)) ∧
    (wide mulOp satMode true lo hi other_lo other_hi fault).2 = fault := by
  rw [sat_dispatch]
  simp [saturate_math]

-- Actual signed caller boundary controls, including negative extrema and checked failure payload.
example : (wide 2 0 true 18446744073709551615 18446744073709551615 2 0 7).1.lo = 18446744073709551614 ∧ (wide 2 0 true 18446744073709551615 18446744073709551615 2 0 7).1.hi = 18446744073709551615 ∧ (wide 2 0 true 18446744073709551615 18446744073709551615 2 0 7).2 = 7 := by decide
example : (wide 2 2 true 18446744073709551615 9223372036854775807 2 0 7).1.lo = 18446744073709551614 ∧ (wide 2 2 true 18446744073709551615 9223372036854775807 2 0 7).1.hi = 18446744073709551615 ∧ (wide 2 2 true 18446744073709551615 9223372036854775807 2 0 7).2 = 2 := by decide
example : (wide 2 2 true 0 9223372036854775808 0 9223372036854775808 7).1.lo = 0 ∧ (wide 2 2 true 0 9223372036854775808 0 9223372036854775808 7).1.hi = 0 ∧ (wide 2 2 true 0 9223372036854775808 0 9223372036854775808 7).2 = 2 := by decide
example : (wide 2 1 true 0 9223372036854775808 2 0 7).1.lo = 0 ∧ (wide 2 1 true 0 9223372036854775808 2 0 7).1.hi = 9223372036854775808 ∧ (wide 2 1 true 0 9223372036854775808 2 0 7).2 = 7 := by decide
example : (wide 2 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.lo = 0 ∧ (wide 2 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775808 ∧ (wide 2 2 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).2 = 2 := by decide
example : (wide 2 2 true 0 9223372036854775808 1 0 7).1.lo = 0 ∧ (wide 2 2 true 0 9223372036854775808 1 0 7).1.hi = 9223372036854775808 ∧ (wide 2 2 true 0 9223372036854775808 1 0 7).2 = 7 := by decide
example : (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.lo = 1 ∧ (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).1.hi = 0 ∧ (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 2 2 true 0 9223372036854775808 0 0 7).1.lo = 0 ∧ (wide 2 2 true 0 9223372036854775808 0 0 7).1.hi = 0 ∧ (wide 2 2 true 0 9223372036854775808 0 0 7).2 = 7 := by decide
example : (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).1.lo = 1 ∧ (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).1.hi = 9223372036854775808 ∧ (wide 2 2 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).2 = 7 := by decide
example : (wide 2 2 true 0 9223372036854775808 2 0 7).1.lo = 0 ∧ (wide 2 2 true 0 9223372036854775808 2 0 7).1.hi = 0 ∧ (wide 2 2 true 0 9223372036854775808 2 0 7).2 = 2 := by decide
example : (wide 2 1 true 18446744073709551615 9223372036854775807 2 0 7).1.lo = 18446744073709551615 ∧ (wide 2 1 true 18446744073709551615 9223372036854775807 2 0 7).1.hi = 9223372036854775807 ∧ (wide 2 1 true 18446744073709551615 9223372036854775807 2 0 7).2 = 7 := by decide
example : (wide 2 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.lo = 18446744073709551615 ∧ (wide 2 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).1.hi = 9223372036854775807 ∧ (wide 2 1 true 0 9223372036854775808 18446744073709551615 18446744073709551615 7).2 = 7 := by decide
example : (wide 2 1 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).1.lo = 1 ∧ (wide 2 1 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).1.hi = 9223372036854775808 ∧ (wide 2 1 true 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 7).2 = 7 := by decide
example : (wide 2 0 true 0 9223372036854775808 0 9223372036854775808 7).1.lo = 0 ∧ (wide 2 0 true 0 9223372036854775808 0 9223372036854775808 7).1.hi = 0 ∧ (wide 2 0 true 0 9223372036854775808 0 9223372036854775808 7).2 = 7 := by decide
example : (wide 2 0 true 0 9223372036854775808 2 0 7).1.lo = 0 ∧ (wide 2 0 true 0 9223372036854775808 2 0 7).1.hi = 0 ∧ (wide 2 0 true 0 9223372036854775808 2 0 7).2 = 7 := by decide
example : (wide 2 2 true 4294967297 0 4294967297 0 7).1.lo = 8589934593 ∧ (wide 2 2 true 4294967297 0 4294967297 0 7).1.hi = 1 ∧ (wide 2 2 true 4294967297 0 4294967297 0 7).2 = 7 := by decide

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
#print axioms neg_exact
#print axioms less_exact
#print axioms sign_high
#print axioms sign_rank
#print axioms signed_bound
#print axioms signed_negative
#print axioms signed_as_magnitude
#print axioms signed_product_math
#print axioms minimum_rank
#print axioms maximum_rank
#print axioms minimum_value
#print axioms maximum_value
#print axioms bound_rank
#print axioms abs_payload
#print axioms abs_overflow
#print axioms signed_flag_exact
#print axioms signed_payload_rank
#print axioms signed_in_range
#print axioms wrap_dispatch
#print axioms checked_dispatch
#print axioms sat_dispatch
#print axioms wrap_policy
#print axioms checked_policy
#print axioms saturate_math
#print axioms sat_policy
end Vesper.DdcWideSignedProductProof
