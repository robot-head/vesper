import Extract

namespace Vesper.DdcExtractProof
set_option linter.unusedSimpArgs false

def valid (offset bits : UInt64) : Prop :=
  0 < bits.toNat ∧ offset.toNat < 64 ∧ offset.toNat + bits.toNat ≤ 64

theorem tag_exact (x offset bits value : UInt64) :
    (extract x offset bits value).1 = true ↔ valid offset bits := by
  simp [extract, valid, Id.run, pure]
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    ← UInt64.toNat_inj, UInt64.toNat_sub] <;> omega

theorem invalid_untouched (x offset bits value : UInt64) (h : ¬valid offset bits) :
    extract x offset bits value = (false, value) := by
  simp [extract, valid, Id.run, pure] at *
  (repeat' split) <;> simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    ← UInt64.toNat_inj, UInt64.toNat_sub] <;> omega

theorem shift_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shr_u64 x n).toNat = x.toNat / 2^n.toNat := by
  have keep : n &&& 63 = n := by
    rw [← UInt32.toNat_inj, UInt32.toNat_and]
    change n.toNat &&& (2^6-1) = n.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases zero : n = 0
  · subst n
    simp [wrapping_shr_u64, Id.run, pure]
  · have positive : 0 < n.toNat := by
      rw [← UInt32.toNat_inj] at zero
      simp_all
      omega
    have rem : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hn
    have powPos : 0 < 2^(64-n.toNat) := Nat.two_pow_pos _
    have powLt : 2^(64-n.toNat) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have nPow : 1 < 2^n.toNat := Nat.one_lt_two_pow (by omega)
    have divLt : x.toNat / 2^n.toNat < 2^(64-n.toNat) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      rw [show 64 - n.toNat + n.toNat = 64 by omega]
      exact x.toNat_lt
    simp [wrapping_shr_u64, Id.run, pure, keep, zero, UInt64.toNat_and,
      UInt64.toNat_sub, UInt64.toNat_ofBitVec, rem]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt nPow, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt powLt]
    have maskEq : (18446744073709551615 + 2^(64-n.toNat)) % 18446744073709551616 =
        2^(64-n.toNat)-1 := by omega
    rw [maskEq, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
    have dvd : 2^(64-n.toNat) ∣ 18446744073709551616 := by
      change 2^(64-n.toNat) ∣ 2^64
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod_left, Nat.or_zero,
      Nat.mod_eq_of_lt divLt]

theorem cast32_nat (n : UInt64) (h : n.toNat < 2^32) :
    (UInt32.ofInt (Int.ofNat n.toNat)).toNat = n.toNat := by
  unfold UInt32.ofInt
  have hn : 0 ≤ Int.ofNat n.toNat := by
    change 0 ≤ (n.toNat : Int)
    omega
  have hlt : Int.ofNat n.toNat < 2^32 := by
    change (n.toNat : Int) < 4294967296
    omega
  rw [Int.emod_eq_of_lt hn hlt]
  simp [Nat.mod_eq_of_lt h]

theorem mask_nat (bits : UInt64) (hb : 0 < bits.toNat) (hb' : bits.toNat ≤ 64) :
    (mask_for bits).toNat = 2^bits.toNat - 1 := by
  have sub : (64 - bits).toNat = 64 - bits.toNat := by
    simp [UInt64.toNat_sub]
    omega
  have cast : (UInt32.ofInt (Int.ofNat (64-bits).toNat)).toNat = 64 - bits.toNat := by
    rw [cast32_nat]
    · exact sub
    · omega
  simp only [mask_for, «$block_mask_for_0», Id.run, Pure.pure]
  rw [shift_nat]
  · rw [cast]
    change (2^64-1) / 2^(64-bits.toNat) = 2^bits.toNat-1
    have hp : 0 < 2^(64-bits.toNat) := Nat.two_pow_pos _
    have product : 2^bits.toNat * 2^(64-bits.toNat) = 2^64 := by
      rw [← Nat.pow_add, show bits.toNat + (64-bits.toNat) = 64 by omega]
    have low : (2^bits.toNat-1)*2^(64-bits.toNat) ≤ 2^64-1 := by
      rw [Nat.sub_mul, product, Nat.one_mul]
      omega
    have high : 2^64-1 < 2^bits.toNat * 2^(64-bits.toNat) := by
      rw [product]
      omega
    have lo := (Nat.le_div_iff_mul_le hp).mpr low
    have hi := (Nat.div_lt_iff_lt_mul hp).mpr high
    omega
  · rw [cast]
    omega

theorem valid_value (x offset bits value : UInt64) (h : valid offset bits) :
    (extract x offset bits value).2.toNat = (x.toNat / 2^offset.toNat) % 2^bits.toNat := by
  obtain ⟨hb, ho, hend⟩ := h
  have nb : bits ≠ 0 := by
    intro eq
    subst bits
    simp at hb
  have lt : ¬offset ≥ 64 := by
    change ¬ (64 : UInt64) ≤ offset
    rw [UInt64.le_iff_toNat_le]
    change ¬ 64 ≤ offset.toNat
    omega
  have bound : ¬bits > 64-offset := by
    change ¬ (64-offset : UInt64) < bits
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
    change ¬ (2^64 - offset.toNat + 64) % 2^64 < bits.toNat
    omega
  have cast := cast32_nat offset (by omega)
  simp only [Int.ofNat_eq_natCast] at cast
  simp [extract, Id.run, pure, nb, lt, bound, UInt64.toNat_and]
  rw [shift_nat, mask_nat bits hb (by omega), cast, Nat.and_two_pow_sub_one_eq_mod]
  omega

-- Closed controls against the actual extracted pair.
example : extract 18446744073709551615 0 64 0 = (true, 18446744073709551615) := by decide
example : extract 9223372036854775808 63 1 9 = (true, 1) := by decide
example : extract 0x123456789abcdef0 8 8 9 = (true, 0xde) := by decide
example : extract 123 0 0 9 = (false, 9) := by decide
example : extract 123 64 1 9 = (false, 9) := by decide
example : extract 123 63 2 9 = (false, 9) := by decide
example : extract 123 1 64 9 = (false, 9) := by decide
example : extract 123 18446744073709551615 1 9 = (false, 9) := by decide
example : extract 123 0 18446744073709551615 9 = (false, 9) := by decide
example : extract 123 18446744073709551615 18446744073709551615 9 = (false, 9) := by decide

#print axioms cast32_nat
#print axioms mask_nat
#print axioms valid_value

#print axioms tag_exact
#print axioms invalid_untouched
#print axioms shift_nat
end Vesper.DdcExtractProof
