import MultiplyExtract

namespace Vesper.DdcWideMultiplyProof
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

-- Actual emitted carry and extreme-word controls.
example : (multiply 0 18446744073709551615).lo = 0 ∧ (multiply 0 18446744073709551615).hi = 0 := by decide
example : (multiply 1 18446744073709551615).lo = 18446744073709551615 ∧ (multiply 1 18446744073709551615).hi = 0 := by decide
example : (multiply 18446744073709551615 18446744073709551615).lo = 1 ∧ (multiply 18446744073709551615 18446744073709551615).hi = 18446744073709551614 := by decide
example : (multiply 18446744073709551614 18446744073709551615).lo = 2 ∧ (multiply 18446744073709551614 18446744073709551615).hi = 18446744073709551613 := by decide
example : (multiply 4294967295 4294967295).lo = 18446744065119617025 ∧ (multiply 4294967295 4294967295).hi = 0 := by decide
example : (multiply 4294967296 4294967296).lo = 0 ∧ (multiply 4294967296 4294967296).hi = 1 := by decide
example : (multiply 4294967295 4294967297).lo = 18446744073709551615 ∧ (multiply 4294967295 4294967297).hi = 0 := by decide
example : (multiply 9223372036854775808 2).lo = 0 ∧ (multiply 9223372036854775808 2).hi = 1 := by decide
example : (multiply 18446744073709551615 2).lo = 18446744073709551614 ∧ (multiply 18446744073709551615 2).hi = 1 := by decide
example : (multiply 2 18446744073709551615).lo = 18446744073709551614 ∧ (multiply 2 18446744073709551615).hi = 1 := by decide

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

end Vesper.DdcWideMultiplyProof
