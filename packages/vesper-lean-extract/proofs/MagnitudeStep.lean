import MagnitudeExtracted
open Vesper
namespace Vesper.Magnitude
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

def spec (hi lo radix digit : UInt64) : Nat := (hi.toNat * 2^64 + lo.toNat) * radix.toNat + digit.toNat
def valid (radix digit : UInt64) : Prop := (radix = 2 ∨ radix = 8 ∨ radix = 10 ∨ radix = 16) ∧ digit < radix

theorem invalid (hi lo radix digit : UInt64) (h : ¬ valid radix digit) : magnitude_step hi lo radix digit = none := by
  unfold valid at h
  by_cases a : radix = 2 <;> by_cases b : radix = 8 <;> by_cases c : radix = 10 <;> by_cases d : radix = 16 <;> simp_all [magnitude_step, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]

private theorem ofInt_toNat (x : UInt64) : UInt64.ofInt (x.toNat : Int) = x := by
  unfold UInt64.ofInt
  rw [Int.toNat_emod (Int.natCast_nonneg _) (by decide)]
  simp [Nat.mod_eq_of_lt (UInt64.toNat_lt x)]
private theorem mulConv (x y : UInt64) :
    UInt64.ofInt (((x.toNat : Int) * (y.toNat : Int)) % 18446744073709551616) = x * y := by
  apply UInt64.toNat_inj.mp
  unfold UInt64.ofInt
  rw [Int.toNat_emod (Int.emod_nonneg _ (by decide)) (by decide)]
  rw [Int.toNat_emod (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by decide)]
  simp [UInt64.toNat_ofNat', UInt64.toNat_mul, Int.toNat_mul]

private theorem maskNat (x : UInt64) : (x &&& 4294967295).toNat = x.toNat % 2^32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem shrNat (x : UInt64) : (x >>> (32 : UInt64)).toNat = x.toNat / 2^32 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow x.toNat 32

private theorem orNat (u l : UInt64) :
    ((u <<< (32 : UInt64)) ||| (l &&& 4294967295)).toNat =
      (u.toNat % 2^32) * 2^32 + l.toNat % 2^32 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, maskNat]
  change (u.toNat <<< 32 % 2^64) ||| (l.toNat % 2^32) = _
  have sh : u.toNat <<< 32 % 2^64 = (u.toNat % 2^32) <<< 32 := by
    simp only [Nat.shiftLeft_eq]
    omega
  rw [sh, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]

private def lower (lo radix digit : UInt64) : UInt64 := (lo &&& 4294967295) * radix + digit
private def upper (lo radix digit : UInt64) : UInt64 := (lo >>> (32 : UInt64)) * radix + ((lower lo radix digit) >>> (32 : UInt64))
private def carry (lo radix digit : UInt64) : UInt64 := upper lo radix digit >>> (32 : UInt64)
private def nextLo (lo radix digit : UInt64) : UInt64 := (upper lo radix digit <<< (32 : UInt64)) ||| (lower lo radix digit &&& 4294967295)
private def wideHi (hi radix : UInt64) : UInt64 :=
  ((hi >>> (32 : UInt64)) * radix) >>> (32 : UInt64) +
       ((((hi &&& 4294967295) * radix) >>> (32 : UInt64)) + (((hi >>> (32 : UInt64)) * radix) &&& 4294967295)) >>> (32 : UInt64)

private theorem lowerNat (lo radix digit : UInt64) (h : valid radix digit) :
    (lower lo radix digit).toNat = lo.toNat % 2^32 * radix.toNat + digit.toNat := by
  simp only [lower, UInt64.toNat_add, UInt64.toNat_mul, maskNat]
  have d := UInt64.lt_iff_toNat_lt.mp h.2
  have lm := Nat.mod_lt lo.toNat (show 0 < 2^32 by decide)
  rcases h.1 with r | r | r | r <;> subst radix <;> simp at * <;> omega

private theorem upperNat (lo radix digit : UInt64) (h : valid radix digit) :
    (upper lo radix digit).toNat = lo.toNat / 2^32 * radix.toNat + (lo.toNat % 2^32 * radix.toNat + digit.toNat) / 2^32 := by
  simp only [upper, UInt64.toNat_add, UInt64.toNat_mul, shrNat, lowerNat lo radix digit h]
  have lb := UInt64.toNat_lt lo
  have d := UInt64.lt_iff_toNat_lt.mp h.2
  have lm := Nat.mod_lt lo.toNat (show 0 < 2^32 by decide)
  rcases h.1 with r | r | r | r <;> subst radix <;> simp at * <;> omega

private theorem carryNat (lo radix digit : UInt64) (h : valid radix digit) :
    (carry lo radix digit).toNat = (lo.toNat * radix.toNat + digit.toNat) / 2^64 := by
  simp only [carry, shrNat, upperNat lo radix digit h]
  rcases h.1 with r | r | r | r <;> subst radix <;> simp <;> omega

private theorem nextLoNat (lo radix digit : UInt64) (h : valid radix digit) :
    (nextLo lo radix digit).toNat = (lo.toNat * radix.toNat + digit.toNat) % 2^64 := by
  simp only [nextLo, orNat, upperNat lo radix digit h, lowerNat lo radix digit h]
  rcases h.1 with r | r | r | r <;> subst radix <;> simp <;> omega

private theorem wideHiNat (hi radix digit : UInt64) (h : valid radix digit) :
    (wideHi hi radix).toNat = hi.toNat * radix.toNat / 2^64 := by
  simp only [wideHi, UInt64.toNat_add, UInt64.toNat_mul, shrNat, maskNat]
  have hb := UInt64.toNat_lt hi
  have hm := Nat.mod_lt hi.toNat (show 0 < 2^32 by decide)
  rcases h.1 with r | r | r | r <;> subst radix <;> simp only [UInt64.toNat_ofNat] at *
  all_goals
    repeat' rw [Nat.mod_eq_of_lt (show _ < 2^64 by omega)]
    omega

private theorem ofInt_32 : UInt64.ofInt 32 = 32 := rfl
private theorem ofInt_2 : UInt64.ofInt 2 = 2 := rfl
private theorem mulConv2 (x : UInt64) :
    UInt64.ofInt ((x.toNat : Int) * 2 % 18446744073709551616) = x * 2 := mulConv x 2
private theorem ofInt_8 : UInt64.ofInt 8 = 8 := rfl
private theorem mulConv8 (x : UInt64) :
    UInt64.ofInt ((x.toNat : Int) * 8 % 18446744073709551616) = x * 8 := mulConv x 8
private theorem ofInt_10 : UInt64.ofInt 10 = 10 := rfl
private theorem mulConv10 (x : UInt64) :
    UInt64.ofInt ((x.toNat : Int) * 10 % 18446744073709551616) = x * 10 := mulConv x 10
private theorem ofInt_16 : UInt64.ofInt 16 = 16 := rfl
private theorem mulConv16 (x : UInt64) :
    UInt64.ofInt ((x.toNat : Int) * 16 % 18446744073709551616) = x * 16 := mulConv x 16

private def model (hi lo radix digit : UInt64) : Option (UInt64 × UInt64) :=
  if wideHi hi radix = 0 then
    let product := hi * radix
    if product + carry lo radix digit < product then none
    else some (product + carry lo radix digit, nextLo lo radix digit)
  else none

private theorem extract_eq (hi lo radix digit : UInt64) (h : valid radix digit) :
    magnitude_step hi lo radix digit = model hi lo radix digit := by
  have d := h.2
  by_cases hp : wideHi hi radix = 0 <;>
    by_cases ha : hi * radix + carry lo radix digit < hi * radix
  all_goals
    rcases h.1 with r | r | r | r <;> subst radix <;>
      simp [magnitude_step, show ¬ _ ≤ digit from UInt64.not_le.mpr d, checked_mul_u64, mul_wide, checked_add_u64,
        ofInt_toNat, ofInt_32, ofInt_2, ofInt_8, ofInt_10, ofInt_16, mulConv2, mulConv8, mulConv10, mulConv16,
        model, wideHi, carry, nextLo, upper, lower] at hp ha ⊢ <;>
      simp [hp, ha, Id.run, pure]
  all_goals simp [UInt64.not_lt.mpr ha]

private theorem splitSpec (hi lo radix digit : UInt64) (h : valid radix digit) :
    spec hi lo radix digit / 2^64 =
      hi.toNat * radix.toNat + (lo.toNat * radix.toNat + digit.toNat) / 2^64 ∧
    spec hi lo radix digit % 2^64 = (lo.toNat * radix.toNat + digit.toNat) % 2^64 := by
  rcases h.1 with r | r | r | r <;> subst radix <;> simp [spec] <;> omega

theorem exact (hi lo radix digit : UInt64) (h : valid radix digit) :
    magnitude_step hi lo radix digit =
      if spec hi lo radix digit < 2^128 then
         some (UInt64.ofNat (spec hi lo radix digit / 2^64),
               UInt64.ofNat (spec hi lo radix digit % 2^64))
      else none := by
  rw [extract_eq hi lo radix digit h]
  have ⟨sHi, sLo⟩ := splitSpec hi lo radix digit h
  have highCond : wideHi hi radix = 0 ↔ hi.toNat * radix.toNat < 2^64 := by
    rw [← UInt64.toNat_inj, wideHiNat hi radix digit h]
    simp
  by_cases fit : spec hi lo radix digit < 2^128
  · have fitHi : hi.toNat * radix.toNat < 2^64 := by omega
    have p : (hi * radix).toNat = hi.toNat * radix.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fitHi]
    have a : (hi * radix + carry lo radix digit).toNat = spec hi lo radix digit / 2^64 := by
      rw [UInt64.toNat_add, p, carryNat lo radix digit h, ← sHi]
      exact Nat.mod_eq_of_lt (by omega)
    have noOverflow : ¬ hi * radix + carry lo radix digit < hi * radix := by
      rw [UInt64.lt_iff_toNat_lt, a, p, sHi]
      omega
    simp only [model, highCond.mpr fitHi, noOverflow, ite_true, ite_false, ite_eq_left fit]
    congr 2
    · apply UInt64.toNat_inj.mp
      rw [a, UInt64.toNat_ofNat']
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · apply UInt64.toNat_inj.mp
      rw [nextLoNat lo radix digit h, ← sLo, UInt64.toNat_ofNat', Nat.mod_mod]
  · by_cases fitHi : hi.toNat * radix.toNat < 2^64
    · have p : (hi * radix).toNat = hi.toNat * radix.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fitHi]
      have carryBound := UInt64.toNat_lt (carry lo radix digit)
      rw [carryNat lo radix digit h] at carryBound
      have over : hi * radix + carry lo radix digit < hi * radix := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, p, carryNat lo radix digit h, ← sHi]
        omega
      simp only [model, highCond.mpr fitHi, over, ite_true, ite_eq_right fit]
    · simp only [model, show ¬ wideHi hi radix = 0 from fun q => fitHi (highCond.mp q), ite_false, ite_eq_right fit]

#print axioms invalid
#print axioms exact
end Vesper.Magnitude
