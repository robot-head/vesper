import DwarfExtracted

/-!
Correspondence theorems for DWARF emission (`dwarf.ves`, `x86_64.ves`, `util.ves`),
bounded byte and LEB128 decoding (`read.ves`), generated function-table validation
(`table.ves`), and `.eh_frame` indexing and CFA execution (`cfi.ves`).
-/
namespace Vesper.DwarfCorrespondence

set_option autoImplicit false

open DwarfUnwind.Vesper

-- Shared ABI, byte, LEB128, and DWARF constants matching the extracted sources.
def abiSysvX64 : UInt64 := 1
def abiAarch64 : UInt64 := 2
def abiWindowsX64 : UInt64 := 3
def x86RbpHw : UInt64 := 5
def x86RsiHw : UInt64 := 6
def x86RdiHw : UInt64 := 7
def x86RbxHw : UInt64 := 3
def x86RspHw : UInt64 := 4
def x86R12Hw : UInt64 := 12
def x86R13Hw : UInt64 := 13
def x86R14Hw : UInt64 := 14
def x86R15Hw : UInt64 := 15
def x86Xmm0Hw : UInt64 := 16
def dwXmm0 : UInt8 := 17
def dwRsp : UInt64 := 7
def dwArmSp : UInt64 := 31
def dwRbp : UInt8 := 6
def dwRsi : UInt8 := 4
def dwRdi : UInt8 := 5
def dwRbx : UInt8 := 3
def dwR12 : UInt8 := 12
def dwR13 : UInt8 := 13
def dwR14 : UInt8 := 14
def dwR15 : UInt8 := 15
-- `callee_saved_registers` in `x86_64.ves`: bits 3 (rbx) and 12..15 (r12..r15).
def calleeSavedMask : UInt32 := 0xf008
def unassignedReg : UInt8 := 255
def byteRadix : Nat := UInt8.size
def lebPayload : UInt64 := 127
def lebContinue : UInt64 := 128
def lebContinueByte : UInt8 := 128
def lebSign : UInt64 := 64
def lebMaxShift : Nat := 63
def lebSteps : Nat := 10
def allOnes64 : UInt64 := 18446744073709551615
def halfBytes : UInt64 := 2
def word32Bytes : UInt64 := 4
def word64Bytes : UInt64 := 8

def dwCfaAdvanceLoc : UInt8 := 0x40
def dwCfaAdvanceLoc1 : UInt8 := 0x02
def dwCfaAdvanceLoc2 : UInt8 := 0x03
def dwCfaAdvanceLoc4 : UInt8 := 0x04
def dwCfaOffset : UInt8 := 0x80
def smallAdvanceLimit : UInt64 := 0x40
def advance1Limit : UInt64 := 0x100
def advance2Limit : UInt64 := 0x10000

def eventEnter : UInt64 := 1
def eventSave : UInt64 := 2
def eventLeave : UInt64 := 3
def eventResume : UInt64 := 4

def ruleSameValue : UInt64 := 1
def ruleOffset : UInt64 := 2
def cfaByRegister : UInt64 := 1
def tableBadRange : UInt64 := 1
def tableBadFrame : UInt64 := 2

def sysvReturnOffset : UInt64 := 8
def aarch64ReturnOffset : UInt64 := 0
def sysvRowBase : Nat := 5
def ruleStride : Nat := 3
def sysvFrameBytes : UInt64 := 32

-- ---------------------------------------------------------------------------
-- Utility arithmetic lemmas
-- ---------------------------------------------------------------------------

private theorem toNat_ofNat_u64 (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

private theorem widen_u8_eq (b : UInt8) :
    UInt64.ofInt (Int.ofNat b.toNat) = UInt64.ofNat b.toNat := by
  apply UInt64.toNat_inj.mp
  have hb := b.toNat_lt
  simp [UInt64.ofInt]
  omega

private theorem ofInt_toUInt8 (x : UInt64) : UInt8.ofInt (Int.ofNat x.toNat) = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  have h : (Int.ofNat x.toNat % 2 ^ 8).toNat = x.toNat % 256 := by
    rw [show (2 ^ 8 : Int) = ((256 : Nat) : Int) from rfl,
        show Int.ofNat x.toNat = (x.toNat : Int) from rfl,
        ← Int.natCast_emod, Int.toNat_natCast]
  simp only [UInt8.ofInt, UInt64.toNat_toUInt8, UInt8.toNat_ofNat', h, Nat.mod_mod]

private theorem ofInt_toUInt32 (x : UInt64) : UInt32.ofInt (Int.ofNat x.toNat) = x.toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h : (Int.ofNat x.toNat % 2 ^ 32).toNat = x.toNat % 4294967296 := by
    rw [show (2 ^ 32 : Int) = ((4294967296 : Nat) : Int) from rfl,
        show Int.ofNat x.toNat = (x.toNat : Int) from rfl,
        ← Int.natCast_emod, Int.toNat_natCast]
  simp only [UInt32.ofInt, UInt64.toNat_toUInt32, UInt32.toNat_ofNat', h, Nat.mod_mod]

private theorem toUInt8_of_u64 (v : UInt64) (h : v.toNat < 256) :
    UInt8.ofInt (Int.ofNat v.toNat) = UInt8.ofNat v.toNat := by
  rw [ofInt_toUInt8]
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt h]

private theorem u64_ge_iff (a b : UInt64) : a ≥ b ↔ b.toNat ≤ a.toNat := by
  change b ≤ a ↔ b.toNat ≤ a.toNat
  exact UInt64.le_iff_toNat_le

private theorem or_shiftLeft_eq_add (acc b s : Nat) (hacc : acc < 2 ^ s) :
    acc ||| (b <<< s) = acc + (b <<< s) := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.add_comm]

private theorem shr7_nat (v : UInt64) : («wrapping_shr_u64» v 7).toNat = v.toNat / 128 := by
  simp [«wrapping_shr_u64», Nat.shiftRight_eq_div_pow]
  have hm : ((144115188075855872 : UInt64) - 1).toNat = 2 ^ 57 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 57 ∣ 2 ^ 64), Nat.shiftLeft_eq]
  simp
  have := v.toNat_lt
  omega

private theorem shr8_lt_256 (delta : UInt64) (h : delta.toNat < 65536) :
    («wrapping_shr_u64» delta 8).toNat < 256 := by
  have hs : («wrapping_shr_u64» delta 8).toNat = delta.toNat / 256 := by
    simp [«wrapping_shr_u64», Nat.shiftRight_eq_div_pow]
    have hm : ((72057594037927936 : UInt64) - 1).toNat = 2 ^ 56 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64), Nat.shiftLeft_eq]
    simp
    have := delta.toNat_lt
    omega
  omega

private theorem shl_one_fin :
    ∀ k : Fin 64, («wrapping_shl_u64» 1 (UInt32.ofNat k.val)).toNat = 2 ^ k.val := by
  decide

private theorem narrow_u32_of_lt64 (bits : UInt64) (_hb : bits.toNat < 64) :
    «narrow_u32» bits = UInt32.ofNat bits.toNat := by
  apply UInt32.toNat_inj.mp
  simp [«narrow_u32», UInt32.ofInt]
  omega

private theorem shl_u64_mul_one (v : UInt64) (n : UInt32) :
    «wrapping_shl_u64» v n = v * «wrapping_shl_u64» 1 n := by
  unfold «wrapping_shl_u64»
  simp only [«$block_wrapping_shl_u64_0», Id.run, pure, UInt64.one_mul]

private theorem shifted_left_toNat (v : UInt64) (bits : UInt64) (hb : bits.toNat < 64) :
    («shifted_left» v bits).toNat = (v.toNat <<< bits.toNat) % 2 ^ 64 := by
  have hdec : ¬ (bits ≥ (64 : UInt64)) := by
    intro h; have := (u64_ge_iff bits 64).mp h; change 64 ≤ bits.toNat at this; omega
  unfold «shifted_left»
  simp only [«$block_shifted_left_0», decide_eq_false hdec,
    Bool.false_eq_true, ite_false, «$block_shifted_left_2», «$block_shifted_left_3»,
    narrow_u32_of_lt64 bits hb, Id.run, pure]
  rw [shl_u64_mul_one, UInt64.toNat_mul, shl_one_fin ⟨bits.toNat, hb⟩, Nat.shiftLeft_eq]

-- ---------------------------------------------------------------------------
-- 1. Bounded byte, fixed-width, sign-extension, and LEB128 reader (`read.ves`)
-- ---------------------------------------------------------------------------

def littleEndianAt (a : Array UInt8) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => littleEndianAt a start n + (a[start + n]?.getD 0).toNat * byteRadix ^ n

private theorem byteRadix_pow (n : Nat) : byteRadix ^ n = 2 ^ (8 * n) := by
  change (2 ^ 8) ^ n = 2 ^ (8 * n)
  rw [← Nat.pow_mul]

private theorem littleEndianAt_bound (a : Array UInt8) (start count : Nat) :
    littleEndianAt a start count < 2 ^ (8 * count) := by
  induction count with
  | zero => simp [littleEndianAt]
  | succ n ih =>
    rw [littleEndianAt, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, byteRadix_pow]
    have limit : (a[start + n]?.getD 0).toNat + 1 ≤ 2 ^ 8 := UInt8.toNat_lt _
    have room := Nat.mul_le_mul_left (2 ^ (8 * n)) limit
    rw [Nat.mul_succ, Nat.mul_comm (2 ^ (8 * n)) _] at room
    omega

theorem reader_u8_exact (bytes : Array UInt8) (r : Reader) (hsz64 : bytes.size < 2 ^ 64) :
    «read_u8» bytes r =
      if h : r.at.toNat < r.end.toNat ∧ r.at.toNat < bytes.size then
        (UInt64.ofNat (bytes[r.at.toNat]'h.2).toNat, { r with «at» := r.at + 1 })
      else
        ((0 : UInt64), Reader.mk r.at r.at false) := by
  have hsz_nat : bytes.size.toUInt64.toNat = bytes.size := toNat_ofNat_u64 bytes.size hsz64
  by_cases h1 : r.at ≥ r.end
  · have hge : r.end.toNat ≤ r.at.toNat := (u64_ge_iff r.at r.end).mp h1
    have hn : ¬ (r.at.toNat < r.end.toNat ∧ r.at.toNat < bytes.size) := by omega
    rw [dite_eq_right hn]
    unfold «read_u8»
    simp only [«$block_read_u8_0», decide_eq_true h1, ite_true, «$block_read_u8_1»,
      «$block_read_u8_3», «$block_read_u8_4», «fail», «$block_fail_0», Id.run, pure]
  · have hlt_end : r.at.toNat < r.end.toNat := by
      have := mt (u64_ge_iff r.at r.end).mpr h1; omega
    by_cases h2 : r.at ≥ bytes.size.toUInt64
    · have hge : bytes.size ≤ r.at.toNat := by
        have := (u64_ge_iff r.at bytes.size.toUInt64).mp h2
        rw [hsz_nat] at this; exact this
      have hn : ¬ (r.at.toNat < r.end.toNat ∧ r.at.toNat < bytes.size) := by omega
      rw [dite_eq_right hn]
      unfold «read_u8»
      simp only [«$block_read_u8_0», decide_eq_false h1, Bool.false_eq_true, ite_false,
        «$block_read_u8_2», decide_eq_true h2, ite_true, «$block_read_u8_3»,
        «$block_read_u8_4», «fail», «$block_fail_0», Id.run, pure]
    · have hlt_sz : r.at.toNat < bytes.size := by
        have := mt (u64_ge_iff r.at bytes.size.toUInt64).mpr h2
        rw [hsz_nat] at this; omega
      have hp : r.at.toNat < r.end.toNat ∧ r.at.toNat < bytes.size := ⟨hlt_end, hlt_sz⟩
      rw [dite_eq_left hp]
      unfold «read_u8»
      simp only [«$block_read_u8_0», decide_eq_false h1, Bool.false_eq_true, ite_false,
        «$block_read_u8_2», decide_eq_false h2, «$block_read_u8_3», «$block_read_u8_5»,
        «$block_read_u8_6», Array.getElem?_eq_getElem hlt_sz, «Option::unwrap_or»,
        «$block_Option::unwrap_or_0», «$block_Option::unwrap_or_2», «$block_Option::unwrap_or_1»,
        widen_u8_eq, Id.run, pure]

theorem reader_skip_exact (r : Reader) (count : UInt64) :
    «skip_bytes» r count =
      if count > r.end - r.at then
        ((), Reader.mk r.at r.at false)
      else
        ((), { r with «at» := r.at + count }) := by
  by_cases h : count > r.end - r.at
  · rw [ite_eq_left h]
    unfold «skip_bytes»
    simp only [«$block_skip_bytes_0», decide_eq_true h, ite_true, «$block_skip_bytes_1»,
      «$block_skip_bytes_3», «fail», «$block_fail_0», Id.run, pure]
  · rw [ite_eq_right h]
    unfold «skip_bytes»
    simp only [«$block_skip_bytes_0», decide_eq_false h, Bool.false_eq_true, ite_false,
      «$block_skip_bytes_2», «$block_skip_bytes_3», Id.run, pure]

private def readFixedLoopFuel (remaining : Nat) : Nat := 3 * remaining + 2

private theorem read_fixed_loop (bytes : Array UInt8) (r : Reader) (count : UInt64)
    (hsz64 : bytes.size < 2 ^ 64)
    (hcount : count.toNat ≤ 8)
    (hfit : r.at.toNat + count.toNat ≤ r.end.toNat)
    (hsz : r.at.toNat + count.toNat ≤ bytes.size)
    (i remaining : Nat) (hspan : i + remaining = count.toNat) (extra : Nat) :
    «$block_read_fixed_1$fuel» (m := Option) (extra + readFixedLoopFuel remaining)
      (UInt64.ofNat i) count
      (UInt64.ofNat (littleEndianAt bytes r.at.toNat i))
      bytes { r with «at» := UInt64.ofNat (r.at.toNat + i) } =
    some (UInt64.ofNat (littleEndianAt bytes r.at.toNat count.toNat),
          { r with «at» := UInt64.ofNat (r.at.toNat + count.toNat) }) := by
  have hend := r.end.toNat_lt
  induction remaining generalizing i with
  | zero =>
    have hi : i = count.toNat := by omega
    subst hi
    have hge : ¬ (UInt64.ofNat count.toNat < count) := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_u64 _ (by omega)]
      omega
    rw [show extra + readFixedLoopFuel 0 = extra + 2 by rfl, «$block_read_fixed_1$fuel»]
    simp only [decide_eq_false hge, Bool.false_eq_true, ite_false]
    rw [«$block_read_fixed_3$fuel»]
    rfl
  | succ n ih =>
    have hi_lt : i < count.toNat := by omega
    have hi_u64 : (UInt64.ofNat i).toNat = i := toNat_ofNat_u64 i (by omega)
    have hlt : UInt64.ofNat i < count := by
      rw [UInt64.lt_iff_toNat_lt, hi_u64]; exact hi_lt
    have hat_u64 : (UInt64.ofNat (r.at.toNat + i)).toNat = r.at.toNat + i :=
      toNat_ofNat_u64 _ (by omega)
    have hmem : r.at.toNat + i < bytes.size := by omega
    let bi : UInt8 := bytes[r.at.toNat + i]'hmem
    have hread : «read_u8» bytes { r with «at» := UInt64.ofNat (r.at.toNat + i) } =
        (UInt64.ofNat bi.toNat,
         { r with «at» := UInt64.ofNat (r.at.toNat + (i + 1)) }) := by
      rw [reader_u8_exact bytes _ hsz64]
      have hp : (UInt64.ofNat (r.at.toNat + i)).toNat < r.end.toNat ∧
                (UInt64.ofNat (r.at.toNat + i)).toNat < bytes.size := by
        rw [hat_u64]; omega
      rw [dite_eq_left hp]
      have hbv : bytes[(UInt64.ofNat (r.at.toNat + i)).toNat]'hp.2 = bi := by
        simp only [hat_u64, bi]
      have hat_next : UInt64.ofNat (r.at.toNat + i) + (1 : UInt64) =
          UInt64.ofNat (r.at.toNat + (i + 1)) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hat_u64, toNat_ofNat_u64 _ (by omega),
            show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hbv, hat_next]
    have hmul : (UInt64.ofNat i * (8 : UInt64)).toNat = 8 * i := by
      rw [UInt64.toNat_mul, hi_u64, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hpow_fit : 2 ^ 8 * 2 ^ (8 * i) ≤ 2 ^ 64 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsh_lt : bi.toNat <<< (8 * i) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      have hmul_lt := Nat.mul_lt_mul_of_pos_right bi.toNat_lt (Nat.pow_pos (a := 2) (n := 8 * i) (by decide))
      have : 256 = 2 ^ 8 := rfl
      omega
    have hsh : «shifted_left» (UInt64.ofNat bi.toNat) (UInt64.ofNat i * (8 : UInt64)) =
        UInt64.ofNat (bi.toNat <<< (8 * i)) := by
      apply UInt64.toNat_inj.mp
      have hbi_lt : bi.toNat < 2 ^ 64 := by have := bi.toNat_lt; omega
      rw [shifted_left_toNat _ _ (by omega), hmul, toNat_ofNat_u64 _ hbi_lt,
          toNat_ofNat_u64 _ hsh_lt, Nat.mod_eq_of_lt hsh_lt]
    have hacc_lt : littleEndianAt bytes r.at.toNat i < 2 ^ (8 * i) :=
      littleEndianAt_bound bytes r.at.toNat i
    have hacc_u64 : littleEndianAt bytes r.at.toNat i < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hnext_lt : littleEndianAt bytes r.at.toNat (i + 1) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (littleEndianAt_bound bytes r.at.toNat (i + 1))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hcombine :
        (UInt64.ofNat (littleEndianAt bytes r.at.toNat i) |||
         UInt64.ofNat (bi.toNat <<< (8 * i))) =
        UInt64.ofNat (littleEndianAt bytes r.at.toNat (i + 1)) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_or, toNat_ofNat_u64 _ hacc_u64, toNat_ofNat_u64 _ hsh_lt,
          or_shiftLeft_eq_add _ _ _ hacc_lt, toNat_ofNat_u64 _ hnext_lt,
          littleEndianAt, Array.getElem?_eq_getElem hmem, Option.getD_some,
          Nat.shiftLeft_eq, byteRadix_pow]
    have hidx : UInt64.ofNat i + (1 : UInt64) = UInt64.ofNat (i + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, hi_u64, show (1 : UInt64).toNat = 1 from rfl,
          toNat_ofNat_u64 _ (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [show extra + readFixedLoopFuel (n + 1) = extra + readFixedLoopFuel n + 3 by
          unfold readFixedLoopFuel; omega]
    rw [«$block_read_fixed_1$fuel»]
    simp only [decide_eq_true hlt, ite_true]
    rw [«$block_read_fixed_2$fuel»]
    simp only [hread, hsh, hcombine]
    rw [«$block_read_fixed_4$fuel»]
    simp only [hidx]
    exact ih (i + 1) (by omega)

theorem read_fixed_le (bytes : Array UInt8) (r : Reader) (count : UInt64) (extra : Nat)
    (hsz64 : bytes.size < 2 ^ 64)
    (hcount : count.toNat ≤ 8)
    (hfit : r.at.toNat + count.toNat ≤ r.end.toNat)
    (hsz : r.at.toNat + count.toNat ≤ bytes.size) :
    «read_fixed$fuel» (m := Option) (extra + readFixedLoopFuel count.toNat + 2) bytes r count =
    some (UInt64.ofNat (littleEndianAt bytes r.at.toNat count.toNat),
          { r with «at» := UInt64.ofNat (r.at.toNat + count.toNat) }) := by
  have hzero : ({ r with «at» := UInt64.ofNat (r.at.toNat + 0) } : Reader) = r := by
    cases r; simp
  have h := read_fixed_loop bytes r count hsz64 hcount hfit hsz 0 count.toNat (Nat.zero_add _) extra
  rw [hzero] at h
  change «$block_read_fixed_0$fuel» (m := Option) (extra + readFixedLoopFuel count.toNat + 1)
    bytes count r = _
  rw [«$block_read_fixed_0$fuel»]
  exact h

theorem read_fixed_widths_le (bytes : Array UInt8) (r : Reader) (extra : Nat)
    (hsz64 : bytes.size < 2 ^ 64) :
    (r.at.toNat + 2 ≤ r.end.toNat → r.at.toNat + 2 ≤ bytes.size →
      «read_u16$fuel» (m := Option) (extra + readFixedLoopFuel 2 + 4) bytes r =
        some (UInt64.ofNat (littleEndianAt bytes r.at.toNat 2),
              { r with «at» := UInt64.ofNat (r.at.toNat + 2) })) ∧
    (r.at.toNat + 4 ≤ r.end.toNat → r.at.toNat + 4 ≤ bytes.size →
      «read_u32$fuel» (m := Option) (extra + readFixedLoopFuel 4 + 4) bytes r =
        some (UInt64.ofNat (littleEndianAt bytes r.at.toNat 4),
              { r with «at» := UInt64.ofNat (r.at.toNat + 4) })) ∧
    (r.at.toNat + 8 ≤ r.end.toNat → r.at.toNat + 8 ≤ bytes.size →
      «read_u64$fuel» (m := Option) (extra + readFixedLoopFuel 8 + 4) bytes r =
        some (UInt64.ofNat (littleEndianAt bytes r.at.toNat 8),
              { r with «at» := UInt64.ofNat (r.at.toNat + 8) })) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hfit hsz
    change «$block_read_u16_0$fuel» (m := Option) (extra + readFixedLoopFuel 2 + 3) bytes r = _
    rw [«$block_read_u16_0$fuel»]
    have hr := read_fixed_le bytes r (2 : UInt64) extra hsz64 (by decide) hfit hsz
    rw [show (2 : UInt64).toNat = 2 from rfl] at hr
    simp only [bind, Option.bind, hr]
    rfl
  · intro hfit hsz
    change «$block_read_u32_0$fuel» (m := Option) (extra + readFixedLoopFuel 4 + 3) bytes r = _
    rw [«$block_read_u32_0$fuel»]
    have hr := read_fixed_le bytes r (4 : UInt64) extra hsz64 (by decide) hfit hsz
    rw [show (4 : UInt64).toNat = 4 from rfl] at hr
    simp only [bind, Option.bind, hr]
    rfl
  · intro hfit hsz
    change «$block_read_u64_0$fuel» (m := Option) (extra + readFixedLoopFuel 8 + 3) bytes r = _
    rw [«$block_read_u64_0$fuel»]
    have hr := read_fixed_le bytes r (8 : UInt64) extra hsz64 (by decide) hfit hsz
    rw [show (8 : UInt64).toNat = 8 from rfl] at hr
    simp only [bind, Option.bind, hr]
    rfl

theorem sign_extend_two_complement (value : UInt64) :
    (∀ bytes : UInt64, 8 ≤ bytes.toNat → «sign_extend» value bytes = value) ∧
    (∀ bytes : UInt64, 1 ≤ bytes.toNat → bytes.toNat < 8 →
      let bits := bytes.toNat * 8
      «sign_extend» value bytes =
        if (value.toNat &&& (1 <<< (bits - 1))) != 0 then
          value ||| «shifted_left» allOnes64 (UInt64.ofNat bits)
        else
          value) := by
  constructor
  · intro bytes hge
    have hdec : bytes ≥ (8 : UInt64) := (u64_ge_iff bytes 8).mpr hge
    unfold «sign_extend»
    simp only [«$block_sign_extend_0», decide_eq_true hdec, ite_true, «$block_sign_extend_1»,
      Id.run, pure]
  · intro bytes hlo hhi
    have hdec : ¬ (bytes ≥ (8 : UInt64)) := by
      intro h; have := (u64_ge_iff bytes 8).mp h; change 8 ≤ bytes.toNat at this; omega
    have hbits_eq : bytes * (8 : UInt64) = UInt64.ofNat (bytes.toNat * 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl,
          toNat_ofNat_u64 _ (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub_le : (1 : UInt64) ≤ UInt64.ofNat (bytes.toNat * 8) := by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat_u64 _ (by omega)]
      show 1 ≤ bytes.toNat * 8; omega
    have hsub : (bytes * (8 : UInt64) - 1).toNat = bytes.toNat * 8 - 1 := by
      rw [hbits_eq, UInt64.toNat_sub_of_le _ _ hsub_le,
          toNat_ofNat_u64 _ (by omega), show (1 : UInt64).toNat = 1 from rfl]
    have hsign_eq : («shifted_left» (1 : UInt64) (bytes * (8 : UInt64) - 1)).toNat =
        1 <<< (bytes.toNat * 8 - 1) := by
      rw [shifted_left_toNat _ _ (by omega), hsub, show (1 : UInt64).toNat = 1 from rfl]
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hcond : ((value &&& «shifted_left» (1 : UInt64) (bytes * (8 : UInt64) - 1)) != (0 : UInt64)) =
        ((value.toNat &&& (1 <<< (bytes.toNat * 8 - 1))) != 0) := by
      by_cases hz : value.toNat &&& (1 <<< (bytes.toNat * 8 - 1)) = 0
      · have h0 : value &&& «shifted_left» (1 : UInt64) (bytes * (8 : UInt64) - 1) = 0 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, hsign_eq, hz]; rfl
        rw [h0, hz]; rfl
      · have hne : value &&& «shifted_left» (1 : UInt64) (bytes * (8 : UInt64) - 1) ≠ 0 := by
          intro heq
          have := congrArg UInt64.toNat heq
          rw [UInt64.toNat_and, hsign_eq] at this
          exact hz this
        have hb1 : ((value &&& «shifted_left» (1 : UInt64) (bytes * (8 : UInt64) - 1)) != (0 : UInt64)) = true :=
          bne_iff_ne.mpr hne
        have hb2 : ((value.toNat &&& (1 <<< (bytes.toNat * 8 - 1))) != 0) = true :=
          bne_iff_ne.mpr hz
        rw [hb1, hb2]
    unfold «sign_extend»
    simp only [«$block_sign_extend_0», decide_eq_false hdec,
      Bool.false_eq_true, ite_false, «$block_sign_extend_2», «$block_sign_extend_3»,
      Id.run, pure]
    rw [hcond]
    by_cases hs : ((value.toNat &&& (1 <<< (bytes.toNat * 8 - 1))) != 0) = true
    · simp only [hs, ite_true, «$block_sign_extend_5», «$block_sign_extend_7», hbits_eq, allOnes64, Id.run, pure]
    · simp only [hs, Bool.false_eq_true, ite_false, «$block_sign_extend_6», «$block_sign_extend_7», Id.run, pure]

-- Structural ULEB128 digit encoder/decoder matching `DwarfFrameSize.lean`.
private def ulebLow (v : UInt64) : UInt8 := UInt8.ofInt (Int.ofNat (v &&& lebPayload).toNat)

private theorem ulebLow_nat (v : UInt64) : (ulebLow v).toNat = v.toNat % 128 := by
  have h : (v &&& lebPayload).toNat = v.toNat % 128 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7
  rw [ulebLow, ofInt_toUInt8, UInt64.toNat_toUInt8, h]
  omega

private theorem ulebCont_nat (v : UInt64) : (ulebLow v ||| lebContinueByte).toNat = v.toNat % 128 + 128 := by
  rw [UInt8.toNat_or, ulebLow_nat]
  exact Nat.or_two_pow_eq_add_of_lt (n := 7) (Nat.mod_lt _ (by decide))

def ulebDigits : Nat → UInt64 → Array UInt8
  | 0, _ => #[]
  | n + 1, v =>
    if «wrapping_shr_u64» v 7 = 0 then #[ulebLow v]
    else #[ulebLow v ||| lebContinueByte] ++ ulebDigits n («wrapping_shr_u64» v 7)

private theorem ulebDigits_pos (n : Nat) (v : UInt64) : 1 ≤ (ulebDigits (n + 1) v).size := by
  rw [ulebDigits]
  split <;> simp

private theorem ulebDigits_size_le (n : Nat) (v : UInt64) : (ulebDigits n v).size ≤ n := by
  induction n generalizing v with
  | zero => simp [ulebDigits]
  | succ n ih =>
    rw [ulebDigits]
    split
    · simp
    · simp only [Array.size_append, Array.size_singleton]
      have := ih («wrapping_shr_u64» v 7)
      omega

private theorem emit_uleb_loop (n extra : Nat) (v : UInt64) (buf : Array UInt8)
    (h : v.toNat < 128 ^ (n + 1)) :
    «$block_push_uleb_1$fuel» (m := Option) (extra + 2 + 3 * n) v buf =
      some ((), buf ++ ulebDigits (n + 1) v) := by
  have hlow_eq : ∀ x : UInt64, UInt8.ofInt (Int.ofNat (x &&& 127).toNat) = ulebLow x := fun _ => rfl
  induction n generalizing v buf with
  | zero =>
    have hz : «wrapping_shr_u64» v 7 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [shr7_nat]; simp at h; exact Nat.div_eq_of_lt h
    rw [«$block_push_uleb_1$fuel»]
    simp only [hlow_eq, hz, beq_self_eq_true, ite_true, ulebDigits]
    rw [«$block_push_uleb_3$fuel»]
    simp only [Array.push_eq_append, pure]
  | succ n ih =>
    rw [show extra + 2 + 3 * (n + 1) = (extra + 2 + 3 * n) + 3 by omega]
    by_cases hz : «wrapping_shr_u64» v 7 = 0
    · rw [«$block_push_uleb_1$fuel»]
      simp only [hlow_eq, hz, beq_self_eq_true, ite_true, ulebDigits]
      rw [«$block_push_uleb_3$fuel»]
      simp only [Array.push_eq_append, pure]
    · have hne : («wrapping_shr_u64» v 7 == 0) = false := beq_false_of_ne hz
      have hnext : («wrapping_shr_u64» v 7).toNat < 128 ^ (n + 1) := by
        rw [shr7_nat, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
        exact h
      rw [«$block_push_uleb_1$fuel»]
      simp only [hlow_eq, hne, Bool.false_eq_true, ite_false, ulebDigits, hz]
      rw [«$block_push_uleb_4$fuel»]
      rw [«$block_push_uleb_5$fuel»]
      have hrec := ih («wrapping_shr_u64» v 7) (buf.push (ulebLow v ||| lebContinueByte)) hnext
      rw [Array.push_eq_append, Array.append_assoc] at hrec
      exact hrec

private theorem and127_eq_mod (x : Nat) : x &&& 127 = x % 128 :=
  Nat.and_two_pow_sub_one_eq_mod x 7

private theorem read_uleb_digits (n k extra : Nat) (prefixBytes suffixBytes : Array UInt8)
    (v acc : UInt64)
    (hkn : k + n ≤ 9)
    (hv_pow : v.toNat < 128 ^ (n + 1))
    (hacc_lt : acc.toNat < 2 ^ (7 * k))
    (hval_fit : v.toNat < 2 ^ (64 - 7 * k)) :
    let encoded := ulebDigits (n + 1) v
    let bytes := prefixBytes ++ encoded ++ suffixBytes
    let pos := prefixBytes.size
    let endPos := prefixBytes.size + encoded.size
    bytes.size < 2 ^ 64 →
    «$block_read_uleb_1$fuel» (m := Option) (extra + 7 * encoded.size + 1)
      acc (UInt64.ofNat (7 * k)) bytes
      (Reader.mk (UInt64.ofNat pos) (UInt64.ofNat endPos) true) =
    some (UInt64.ofNat (acc.toNat + (v.toNat <<< (7 * k))),
          Reader.mk (UInt64.ofNat endPos) (UInt64.ofNat endPos) true) := by
  induction n generalizing k prefixBytes v acc with
  | zero =>
    intro encoded bytes pos endPos hsz64
    have hz : «wrapping_shr_u64» v 7 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [shr7_nat]; simp at hv_pow; exact Nat.div_eq_of_lt hv_pow
    have hv128 : v.toNat < 128 := by simp at hv_pow; exact hv_pow
    have henc : encoded = #[ulebLow v] := by simp [encoded, ulebDigits, hz]
    have hlow : (ulebLow v).toNat = v.toNat := by
      rw [ulebLow_nat, Nat.mod_eq_of_lt hv128]
    have hbytes_sz : bytes.size = prefixBytes.size + encoded.size + suffixBytes.size := by
      simp only [bytes, Array.size_append]
    have hpos_lt : pos < 2 ^ 64 := by omega
    have hend_lt : endPos < 2 ^ 64 := by omega
    have hmem : pos < bytes.size := by simp [bytes, henc, pos]; omega
    have hget : (bytes[pos]'hmem).toNat = v.toNat := by
      simp [bytes, henc, pos, hlow]
    have hread : «read_u8» bytes (Reader.mk (UInt64.ofNat pos) (UInt64.ofNat endPos) true) =
        (UInt64.ofNat v.toNat, Reader.mk (UInt64.ofNat endPos) (UInt64.ofNat endPos) true) := by
      rw [reader_u8_exact bytes _ hsz64]
      have hp : (UInt64.ofNat pos).toNat < (UInt64.ofNat endPos).toNat ∧
                (UInt64.ofNat pos).toNat < bytes.size := by
        rw [toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ hend_lt]
        have : encoded.size = 1 := by simp [henc]
        omega
      rw [dite_eq_left hp]
      have hbv : (bytes[(UInt64.ofNat pos).toNat]'hp.2).toNat = v.toNat := by
        simpa [toNat_ofNat_u64 _ hpos_lt] using hget
      have hend_sz : endPos = pos + 1 := by
        change prefixBytes.size + encoded.size = prefixBytes.size + 1
        simp [henc]
      have hnext : UInt64.ofNat pos + (1 : UInt64) = UInt64.ofNat endPos := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ hend_lt,
            show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hbv, hnext]
    have hmask : (UInt64.ofNat v.toNat &&& (127 : UInt64)) = UInt64.ofNat v.toNat := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]
      show v.toNat &&& 127 = v.toNat
      rw [and127_eq_mod, Nat.mod_eq_of_lt hv128]
    have hcont : (UInt64.ofNat v.toNat &&& (128 : UInt64)) = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]
      change v.toNat &&& 128 = 0
      have hlt7 : v.toNat &&& 128 < 2 ^ 7 := by
        rw [Nat.and_comm]; exact Nat.and_lt_two_pow 128 hv128
      rw [← Nat.mod_eq_of_lt hlt7, Nat.and_mod_two_pow]
      simp
    have hsh_lt : v.toNat <<< (7 * k) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (64 - 7 * k) * 2 ^ (7 * k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
      have hmul := Nat.mul_lt_mul_of_pos_right hval_fit (Nat.pow_pos (a := 2) (n := 7 * k) (by decide))
      omega
    have hsum_lt : acc.toNat + (v.toNat <<< (7 * k)) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (64 - 7 * k) * 2 ^ (7 * k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
      have hmul : (v.toNat + 1) * 2 ^ (7 * k) ≤ 2 ^ (64 - 7 * k) * 2 ^ (7 * k) :=
        Nat.mul_le_mul_right _ hval_fit
      rw [Nat.succ_mul] at hmul; omega
    have hcomb : acc ||| «shifted_left» (UInt64.ofNat v.toNat) (UInt64.ofNat (7 * k)) =
        UInt64.ofNat (acc.toNat + (v.toNat <<< (7 * k))) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_or, shifted_left_toNat _ _ (by rw [toNat_ofNat_u64 _ (by omega)]; omega),
          toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
          Nat.mod_eq_of_lt hsh_lt, toNat_ofNat_u64 _ hsum_lt,
          or_shiftLeft_eq_add _ _ _ hacc_lt]
    rw [show extra + 7 * encoded.size + 1 = extra + 8 by simp [henc]]
    rw [«$block_read_uleb_1$fuel»]
    simp only [hread, hmask, hcomb, hcont, beq_self_eq_true, ite_true]
    rw [«$block_read_uleb_3$fuel»]
    simp only
    rw [«$block_read_uleb_5$fuel»]
    simp only [ite_true]
    rw [«$block_read_uleb_6$fuel»]
    rfl
  | succ n ih =>
    intro encoded bytes pos endPos hsz64
    have hbytes_sz : bytes.size = prefixBytes.size + encoded.size + suffixBytes.size := by
      simp only [bytes, Array.size_append]
    have hpos_lt : pos < 2 ^ 64 := by omega
    have hend_lt : endPos < 2 ^ 64 := by omega
    by_cases hz : «wrapping_shr_u64» v 7 = 0
    · have hv128 : v.toNat < 128 := by
        have hdiv : v.toNat / 128 = 0 := by simpa [hz] using (shr7_nat v).symm
        omega
      have henc : encoded = #[ulebLow v] := by simp [encoded, ulebDigits, hz]
      have hlow : (ulebLow v).toNat = v.toNat := by rw [ulebLow_nat, Nat.mod_eq_of_lt hv128]
      have hmem : pos < bytes.size := by simp [bytes, henc, pos]; omega
      have hread : «read_u8» bytes (Reader.mk (UInt64.ofNat pos) (UInt64.ofNat endPos) true) =
          (UInt64.ofNat v.toNat, Reader.mk (UInt64.ofNat endPos) (UInt64.ofNat endPos) true) := by
        rw [reader_u8_exact bytes _ hsz64]
        have hp : (UInt64.ofNat pos).toNat < (UInt64.ofNat endPos).toNat ∧
                  (UInt64.ofNat pos).toNat < bytes.size := by
          rw [toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ hend_lt]
          have : encoded.size = 1 := by simp [henc]
          omega
        rw [dite_eq_left hp]
        have hbv : (bytes[(UInt64.ofNat pos).toNat]'hp.2).toNat = v.toNat := by
          simp [bytes, henc, pos, hlow, toNat_ofNat_u64 _ hpos_lt]
        have hend_sz : endPos = pos + 1 := by
          change prefixBytes.size + encoded.size = prefixBytes.size + 1
          simp [henc]
        have hnext : UInt64.ofNat pos + (1 : UInt64) = UInt64.ofNat endPos := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ hend_lt,
              show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hbv, hnext]
      have hmask : (UInt64.ofNat v.toNat &&& (127 : UInt64)) = UInt64.ofNat v.toNat := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]
        show v.toNat &&& 127 = v.toNat
        rw [and127_eq_mod, Nat.mod_eq_of_lt hv128]
      have hcont : (UInt64.ofNat v.toNat &&& (128 : UInt64)) = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]
        change v.toNat &&& 128 = 0
        have hlt7 : v.toNat &&& 128 < 2 ^ 7 := by
          rw [Nat.and_comm]; exact Nat.and_lt_two_pow 128 hv128
        rw [← Nat.mod_eq_of_lt hlt7, Nat.and_mod_two_pow]
        simp
      have hsh_lt : v.toNat <<< (7 * k) < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        have hpow : 2 ^ (64 - 7 * k) * 2 ^ (7 * k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
        have hmul := Nat.mul_lt_mul_of_pos_right hval_fit (Nat.pow_pos (a := 2) (n := 7 * k) (by decide))
        omega
      have hsum_lt : acc.toNat + (v.toNat <<< (7 * k)) < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        have hpow : 2 ^ (64 - 7 * k) * 2 ^ (7 * k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
        have hmul : (v.toNat + 1) * 2 ^ (7 * k) ≤ 2 ^ (64 - 7 * k) * 2 ^ (7 * k) :=
          Nat.mul_le_mul_right _ hval_fit
        rw [Nat.succ_mul] at hmul; omega
      have hcomb : acc ||| «shifted_left» (UInt64.ofNat v.toNat) (UInt64.ofNat (7 * k)) =
          UInt64.ofNat (acc.toNat + (v.toNat <<< (7 * k))) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_or, shifted_left_toNat _ _ (by rw [toNat_ofNat_u64 _ (by omega)]; omega),
            toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
            Nat.mod_eq_of_lt hsh_lt, toNat_ofNat_u64 _ hsum_lt,
            or_shiftLeft_eq_add _ _ _ hacc_lt]
      rw [show extra + 7 * encoded.size + 1 = extra + 8 by simp [henc]]
      rw [«$block_read_uleb_1$fuel»]
      simp only [hread, hmask, hcomb, hcont, beq_self_eq_true, ite_true]
      rw [«$block_read_uleb_3$fuel»]
      simp only
      rw [«$block_read_uleb_5$fuel»]
      simp only [ite_true]
      rw [«$block_read_uleb_6$fuel»]
      rfl
    · let b0 : UInt8 := ulebLow v ||| lebContinueByte
      let v' : UInt64 := «wrapping_shr_u64» v 7
      have henc : encoded = #[b0] ++ ulebDigits (n + 1) v' := by
        simp [encoded, ulebDigits, hz, b0, v']
      have hb0_nat : b0.toNat = v.toNat % 128 + 128 := ulebCont_nat v
      have hmem : pos < bytes.size := by simp [bytes, henc, pos]; omega
      have hread : «read_u8» bytes (Reader.mk (UInt64.ofNat pos) (UInt64.ofNat endPos) true) =
          (UInt64.ofNat b0.toNat, Reader.mk (UInt64.ofNat (pos + 1)) (UInt64.ofNat endPos) true) := by
        rw [reader_u8_exact bytes _ hsz64]
        have hp : (UInt64.ofNat pos).toNat < (UInt64.ofNat endPos).toNat ∧
                  (UInt64.ofNat pos).toNat < bytes.size := by
          rw [toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ hend_lt]
          have : 1 ≤ encoded.size := by simp [henc]
          omega
        rw [dite_eq_left hp]
        have hbv : bytes[(UInt64.ofNat pos).toNat]'hp.2 = b0 := by
          simp [bytes, henc, pos, toNat_ofNat_u64 _ hpos_lt]
        have hnext : UInt64.ofNat pos + (1 : UInt64) = UInt64.ofNat (pos + 1) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_ofNat_u64 _ hpos_lt, toNat_ofNat_u64 _ (by omega),
              show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [hbv, hnext]
      have hmask : (UInt64.ofNat b0.toNat &&& (127 : UInt64)) = UInt64.ofNat (v.toNat % 128) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega), hb0_nat]
        change (v.toNat % 128 + 128) &&& 127 = v.toNat % 128
        rw [and127_eq_mod]; omega
      have hcont_ne : ((UInt64.ofNat b0.toNat &&& (128 : UInt64)) == 0) = false := by
        have hne128 : ∀ r : Fin 128, (r.val + 128) &&& 128 ≠ 0 := by decide
        apply beq_false_of_ne
        intro hc
        have hval := congrArg UInt64.toNat hc
        rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega), hb0_nat] at hval
        exact hne128 ⟨v.toNat % 128, Nat.mod_lt _ (by decide)⟩ hval
      have hacc_next_lt : acc.toNat + ((v.toNat % 128) <<< (7 * k)) < 2 ^ (7 * (k + 1)) := by
        rw [Nat.shiftLeft_eq, show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add]
        have hmul : (v.toNat % 128 + 1) * 2 ^ (7 * k) ≤ 2 ^ 7 * 2 ^ (7 * k) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        have hcomm : 2 ^ 7 * 2 ^ (7 * k) = 2 ^ (7 * k) * 2 ^ 7 := Nat.mul_comm _ _
        omega
      have hacc_next_u64 : acc.toNat + ((v.toNat % 128) <<< (7 * k)) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hacc_next_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hsh_lt : (v.toNat % 128) <<< (7 * k) < 2 ^ 64 := by omega
      have hcomb : acc ||| «shifted_left» (UInt64.ofNat (v.toNat % 128)) (UInt64.ofNat (7 * k)) =
          UInt64.ofNat (acc.toNat + ((v.toNat % 128) <<< (7 * k))) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_or, shifted_left_toNat _ _ (by rw [toNat_ofNat_u64 _ (by omega)]; omega),
            toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
            Nat.mod_eq_of_lt hsh_lt, toNat_ofNat_u64 _ hacc_next_u64,
            or_shiftLeft_eq_add _ _ _ hacc_lt]
      have hshift_add : UInt64.ofNat (7 * k) + (7 : UInt64) = UInt64.ofNat (7 * (k + 1)) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
            show (7 : UInt64).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      have hnot_ge64 : ¬ (UInt64.ofNat (7 * (k + 1)) ≥ (64 : UInt64)) := by
        intro h; have := (u64_ge_iff _ _).mp h
        rw [toNat_ofNat_u64 _ (by omega)] at this
        change 64 ≤ 7 * (k + 1) at this; omega
      have hbytes_eq : bytes = (prefixBytes.push b0) ++ ulebDigits (n + 1) v' ++ suffixBytes := by
        simp only [bytes, henc, Array.push_eq_append, Array.append_assoc]
      have hsz_eq : encoded.size = (ulebDigits (n + 1) v').size + 1 := by
        simp [henc]; omega
      have hv'_pow : v'.toNat < 128 ^ (n + 1) := by
        rw [shr7_nat, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
        exact hv_pow
      have hv'_fit : v'.toNat < 2 ^ (64 - 7 * (k + 1)) := by
        rw [shr7_nat]
        have hpow : 2 ^ (64 - 7 * k) = 2 ^ (64 - 7 * (k + 1)) * 128 := by
          change 2 ^ (64 - 7 * k) = 2 ^ (64 - 7 * (k + 1)) * 2 ^ 7
          rw [← Nat.pow_add]; congr 1; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hfuel : extra + 7 * encoded.size + 1 =
          extra + 7 * (ulebDigits (n + 1) v').size + 1 + 7 := by
        rw [hsz_eq]; omega
      rw [hfuel, «$block_read_uleb_1$fuel»]
      simp only [hread, hmask, hcomb, hshift_add, hcont_ne, Bool.false_eq_true, ite_false]
      rw [«$block_read_uleb_4$fuel»]
      simp only [Bool.not_true]
      rw [«$block_read_uleb_5$fuel»]
      simp only [Bool.false_eq_true, ite_false]
      rw [«$block_read_uleb_7$fuel»]
      rw [«$block_read_uleb_8$fuel»]
      simp only [decide_eq_false hnot_ge64, Bool.false_eq_true, ite_false]
      rw [«$block_read_uleb_11$fuel»]
      rw [«$block_read_uleb_12$fuel»]
      have hrec := ih (k + 1) (prefixBytes.push b0) v'
        (UInt64.ofNat (acc.toNat + ((v.toNat % 128) <<< (7 * k))))
        (by omega) hv'_pow (by rw [toNat_ofNat_u64 _ hacc_next_u64]; exact hacc_next_lt) hv'_fit
        (by rw [← hbytes_eq]; exact hsz64)
      have hend_eq : (prefixBytes.push b0).size + (ulebDigits (n + 1) v').size = endPos := by
        simp [endPos, hsz_eq]; omega
      have hpos_eq : (prefixBytes.push b0).size = pos + 1 := by simp [pos]
      rw [← hbytes_eq, hend_eq, hpos_eq] at hrec
      have hsum_eq :
          (UInt64.ofNat (acc.toNat + ((v.toNat % 128) <<< (7 * k)))).toNat +
            (v'.toNat <<< (7 * (k + 1))) =
          acc.toNat + (v.toNat <<< (7 * k)) := by
        rw [toNat_ofNat_u64 _ hacc_next_u64, shr7_nat, Nat.add_assoc]
        congr 1
        simp only [Nat.shiftLeft_eq, show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add]
        have hdecomp : v.toNat % 128 + v.toNat / 128 * 128 = v.toNat := by omega
        calc v.toNat % 128 * 2 ^ (7 * k) + v.toNat / 128 * (2 ^ (7 * k) * 2 ^ 7)
            = (v.toNat % 128 + v.toNat / 128 * 128) * 2 ^ (7 * k) := by
              rw [Nat.add_mul, Nat.mul_comm (2 ^ (7 * k)) (2 ^ 7), ← Nat.mul_assoc]
          _ = v.toNat * 2 ^ (7 * k) := by rw [hdecomp]
      rw [hsum_eq] at hrec
      exact hrec

/-- Encoding any 64-bit unsigned integer with `push_uleb$fuel` and decoding the
appended bytes with `read_uleb$fuel` recovers the exact integer and advances
the cursor to the end of the encoded bytes with `ok = true`. -/
theorem uleb_roundtrip (buf suffix : Array UInt8) (v : UInt64) (extra : Nat)
    (hsz : (buf ++ ulebDigits lebSteps v ++ suffix).size < 2 ^ 64) :
    ∃ encoded,
      «push_uleb$fuel» (m := Option) (extra + 31) buf v = some ((), buf ++ encoded) ∧
      «read_uleb$fuel» (m := Option) (extra + 7 * encoded.size + 3)
        (buf ++ encoded ++ suffix)
        (Reader.mk (UInt64.ofNat buf.size) (UInt64.ofNat (buf.size + encoded.size)) true) =
        some (v, Reader.mk (UInt64.ofNat (buf.size + encoded.size))
                           (UInt64.ofNat (buf.size + encoded.size)) true) := by
  have hv_pow : v.toNat < 128 ^ 10 := by have := v.toNat_lt; omega
  have hz0 : UInt64.ofInt (Int.ofNat (0 : UInt64).toNat) = 0 := rfl
  refine ⟨ulebDigits lebSteps v, ?_, ?_⟩
  · change «$block_push_uleb_0$fuel» (m := Option) (extra + 30) buf v = _
    rw [«$block_push_uleb_0$fuel»]
    exact emit_uleb_loop 9 extra v buf hv_pow
  · change «$block_read_uleb_0$fuel» (m := Option) (extra + 7 * (ulebDigits lebSteps v).size + 2) _ _ = _
    rw [«$block_read_uleb_0$fuel»]
    simp only [hz0]
    have h := read_uleb_digits 9 0 extra buf suffix v 0 (by decide) hv_pow
      (by decide) (by simpa using v.toNat_lt) hsz
    have hv_eq : UInt64.ofNat ((0 : UInt64).toNat + (v.toNat <<< (7 * 0))) = v := by
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, Nat.mul_zero, Nat.shiftLeft_zero,
          UInt64.ofNat_toNat]
    rw [hv_eq] at h
    exact h

/-- Single-byte signed LEB128 decoding sign-extends bit 6 (`0x40`) across all upper bits,
and a continuation byte at `shift = 63` (`shift + 7 ≥ 64`) marks `reader_ok = false`. -/
theorem sleb_decode :
    (∀ (bytes : Array UInt8) (r : Reader) (b : UInt8) (extra : Nat),
      bytes.size < 2 ^ 64 →
      r.at.toNat < r.end.toNat → r.at.toNat < bytes.size →
      bytes[r.at.toNat]? = some b → (b.toNat &&& 128) = 0 →
      «read_sleb$fuel» (m := Option) (extra + 10) bytes r =
        some (if (b.toNat &&& 64) != 0 then
                UInt64.ofNat (b.toNat &&& 127) ||| «shifted_left» allOnes64 7
              else
                UInt64.ofNat (b.toNat &&& 127),
              { r with «at» := r.at + 1 })) ∧
    (∀ (bytes : Array UInt8) (r : Reader) (acc : UInt64) (b : UInt8) (extra : Nat),
      bytes.size < 2 ^ 64 →
      r.at.toNat < r.end.toNat → r.at.toNat < bytes.size →
      bytes[r.at.toNat]? = some b → r.ok = true → (b.toNat &&& 128) ≠ 0 →
      «$block_read_sleb_1$fuel» (m := Option) (extra + 8) acc (UInt64.ofNat lebMaxShift) bytes r =
        some (acc ||| «shifted_left» (UInt64.ofNat (b.toNat &&& 127)) (UInt64.ofNat lebMaxShift),
              Reader.mk (r.at + 1) r.end false)) := by
  constructor
  · intro bytes r b extra hsz64 hlt hsz hget hstop
    have hread : «read_u8» bytes r = (UInt64.ofNat b.toNat, { r with «at» := r.at + 1 }) := by
      rw [reader_u8_exact bytes r hsz64, dite_eq_left ⟨hlt, hsz⟩]
      have hbeq : bytes[r.at.toNat]'hsz = b := by
        rw [Array.getElem?_eq_getElem hsz] at hget; exact Option.some.inj hget
      rw [hbeq]
    have hb_lt : b.toNat < 256 := b.toNat_lt
    have hand127 : b.toNat &&& 127 < 128 := by rw [and127_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hcont0 : (UInt64.ofNat b.toNat &&& (128 : UInt64)) = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]; exact hstop
    have hlow : (UInt64.ofNat b.toNat &&& (127 : UInt64)) = UInt64.ofNat (b.toNat &&& 127) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega)]
      rfl
    have hsh0 : «shifted_left» (UInt64.ofNat (b.toNat &&& 127)) 0 =
        UInt64.ofNat (b.toNat &&& 127) := by
      apply UInt64.toNat_inj.mp
      rw [shifted_left_toNat _ _ (by decide), toNat_ofNat_u64 _ (by omega),
          Nat.shiftLeft_eq, show (0 : UInt64).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one]
      exact Nat.mod_eq_of_lt (by omega)
    have hsign_eq : ((UInt64.ofNat b.toNat &&& (64 : UInt64)) != (0 : UInt64)) = ((b.toNat &&& 64) != 0) := by
      by_cases hz : b.toNat &&& 64 = 0
      · have h0 : UInt64.ofNat b.toNat &&& (64 : UInt64) = 0 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)]; exact hz
        rw [h0, hz]; rfl
      · have hne : UInt64.ofNat b.toNat &&& (64 : UInt64) ≠ 0 := by
          intro h
          have := congrArg UInt64.toNat h
          rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)] at this
          exact hz this
        rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hz]
    have hz0 : UInt64.ofInt (Int.ofNat (0 : UInt64).toNat) = 0 := rfl
    change «$block_read_sleb_0$fuel» (m := Option) (extra + 9) bytes r = _
    rw [«$block_read_sleb_0$fuel»]
    simp only [hz0]
    rw [«$block_read_sleb_1$fuel»]
    simp only [hread, hlow, hsh0, UInt64.zero_or, UInt64.zero_add, hcont0, beq_self_eq_true, ite_true]
    rw [«$block_read_sleb_3$fuel»]
    simp only
    rw [«$block_read_sleb_5$fuel»]
    simp only [ite_true]
    rw [«$block_read_sleb_6$fuel»]
    simp only [show decide ((7 : UInt64) < 64) = true by decide, ite_true]
    rw [«$block_read_sleb_9$fuel»]
    simp only [hsign_eq]
    rw [«$block_read_sleb_11$fuel»]
    by_cases hs : ((b.toNat &&& 64) != 0) = true
    · simp only [hs, ite_true]
      rw [«$block_read_sleb_12$fuel»]
      simp only [allOnes64]
      rw [«$block_read_sleb_14$fuel»]
      rfl
    · simp only [hs, Bool.false_eq_true, ite_false]
      rw [«$block_read_sleb_13$fuel»]
      rw [«$block_read_sleb_14$fuel»]
      rfl
  · intro bytes r acc b extra hsz64 hlt hsz hget hok hcont
    have hread : «read_u8» bytes r = (UInt64.ofNat b.toNat, { r with «at» := r.at + 1 }) := by
      rw [reader_u8_exact bytes r hsz64, dite_eq_left ⟨hlt, hsz⟩]
      have hbeq : bytes[r.at.toNat]'hsz = b := by
        rw [Array.getElem?_eq_getElem hsz] at hget; exact Option.some.inj hget
      rw [hbeq]
    have hb_lt : b.toNat < 256 := b.toNat_lt
    have hand127 : b.toNat &&& 127 < 128 := by rw [and127_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hlow : (UInt64.ofNat b.toNat &&& (127 : UInt64)) = UInt64.ofNat (b.toNat &&& 127) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega)]
      rfl
    have hne : (UInt64.ofNat b.toNat &&& (128 : UInt64) == 0) = false := by
      apply beq_false_of_ne
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_and, toNat_ofNat_u64 _ (by omega)] at this
      exact hcont this
    rw [«$block_read_sleb_1$fuel»]
    simp only [hread, hlow, hne, Bool.false_eq_true, ite_false]
    rw [«$block_read_sleb_4$fuel»]
    simp only [hok, Bool.not_true]
    rw [«$block_read_sleb_5$fuel»]
    simp only [Bool.false_eq_true, ite_false]
    rw [«$block_read_sleb_7$fuel»]
    rw [«$block_read_sleb_8$fuel»]
    simp only [lebMaxShift]
    rw [«$block_read_sleb_16$fuel»]
    rfl

-- ---------------------------------------------------------------------------
-- 2. Register numbering, advance opcodes, and DWARF call-frame emission
-- ---------------------------------------------------------------------------

theorem x86_dwarf_columns :
    «dwarf_register» x86RbxHw = dwRbx ∧
    «dwarf_register» x86RbpHw = dwRbp ∧
    «dwarf_register» x86RsiHw = dwRsi ∧
    «dwarf_register» x86RdiHw = dwRdi ∧
    «dwarf_register» x86RspHw = dwRsp.toUInt8 ∧
    «dwarf_register» x86R12Hw = dwR12 ∧
    «dwarf_register» x86R13Hw = dwR13 ∧
    «dwarf_register» x86R14Hw = dwR14 ∧
    «dwarf_register» x86R15Hw = dwR15 ∧
    (∀ k : UInt64, k.toNat < 16 →
      «dwarf_register» (x86Xmm0Hw + k) = dwXmm0 + k.toUInt8) ∧
    «callee_saved_registers» = calleeSavedMask ∧
    «find_callee_saved_register$fuel» (m := Option) 60 0 = some 3 ∧
    «find_callee_saved_register$fuel» (m := Option) 100 calleeSavedMask = some unassignedReg ∧
    «register_index$fuel» (m := Option) 40 abiSysvX64 dwRbp.toUInt64 = some (some (1 : UInt64)) ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 dwRsi.toUInt64 = some (some (2 : UInt64)) ∧
    «register_index$fuel» (m := Option) 40 abiWindowsX64 dwRdi.toUInt64 = some (some (3 : UInt64)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_, by decide,
          by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro k hk
  have hnat : (x86Xmm0Hw + k).toNat = 16 + k.toNat := by
    rw [UInt64.toNat_add, show x86Xmm0Hw.toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hge : x86Xmm0Hw + k ≥ (16 : UInt64) :=
    (u64_ge_iff _ _).mpr (by change 16 ≤ (x86Xmm0Hw + k).toNat; omega)
  unfold «dwarf_register»
  simp only [«$block_dwarf_register_0», show (UInt64.ofInt (Int.ofNat (16 : UInt8).toNat)) = 16 by decide,
    decide_eq_true hge, ite_true, «$block_dwarf_register_1», dwXmm0, ofInt_toUInt8, Id.run, pure]
  apply UInt8.toNat_inj.mp
  have hcast : (x86Xmm0Hw + k).toUInt8.toNat = 16 + k.toNat := by
    rw [UInt64.toNat_toUInt8, hnat, Nat.mod_eq_of_lt (by omega)]
  have hsub : ((x86Xmm0Hw + k).toUInt8 - (16 : UInt8)).toNat = k.toNat := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hcast]; show 16 ≤ 16 + k.toNat; omega),
        hcast]
    show (16 + k.toNat) - 16 = k.toNat; omega
  have hku8 : k.toUInt8.toNat = k.toNat := by
    rw [UInt64.toNat_toUInt8]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt8.toNat_add, UInt8.toNat_add, hsub, hku8]

theorem advance_encoding (buf : Array UInt8) (location target : UInt64) :
    let delta := target - location
    «push_advance» buf location target =
      (if delta = 0 then ((), buf, location)
       else if delta < smallAdvanceLimit then
         ((), buf.push (dwCfaAdvanceLoc ||| delta.toUInt8), target)
       else if delta < advance1Limit then
         ((), (buf.push dwCfaAdvanceLoc1).push delta.toUInt8, target)
       else if delta < advance2Limit then
         ((), ((buf.push dwCfaAdvanceLoc2).push (delta &&& 255).toUInt8).push
                («wrapping_shr_u64» delta 8).toUInt8, target)
       else
         ((), («push32» (buf.push dwCfaAdvanceLoc4) delta.toUInt32).2, target)) := by
  intro delta
  unfold «push_advance»
  by_cases h0 : delta = 0
  · simp only [«$block_push_advance_0», show target - location = delta from rfl,
      h0, beq_self_eq_true, ite_true, «$block_push_advance_1», Id.run, pure]
  · have hne0 : (delta == 0) = false := beq_false_of_ne h0
    by_cases h1 : delta < smallAdvanceLimit
    · have h1' : delta < (64 : UInt64) := h1
      simp only [«$block_push_advance_0», show target - location = delta from rfl,
        h0, hne0, Bool.false_eq_true, ite_false, «$block_push_advance_2», «$block_push_advance_3»,
        decide_eq_true h1', h1, ite_true, «$block_push_advance_5», «$block_push_advance_7»,
        dwCfaAdvanceLoc, ofInt_toUInt8, Id.run, pure]
    · have h1' : ¬ (delta < (64 : UInt64)) := h1
      by_cases h2 : delta < advance1Limit
      · have h2' : delta < (256 : UInt64) := h2
        simp only [«$block_push_advance_0», show target - location = delta from rfl,
          h0, hne0, Bool.false_eq_true, ite_false, «$block_push_advance_2», «$block_push_advance_3»,
          decide_eq_false h1', h1, «$block_push_advance_6», decide_eq_true h2', h2, ite_true,
          «$block_push_advance_8», «$block_push_advance_10», «$block_push_advance_7»,
          dwCfaAdvanceLoc1, ofInt_toUInt8, Id.run, pure]
      · have h2' : ¬ (delta < (256 : UInt64)) := h2
        by_cases h3 : delta < advance2Limit
        · have h3' : delta < (65536 : UInt64) := h3
          simp only [«$block_push_advance_0», show target - location = delta from rfl,
            h0, hne0, Bool.false_eq_true, ite_false, «$block_push_advance_2», «$block_push_advance_3»,
            decide_eq_false h1', h1, «$block_push_advance_6», decide_eq_false h2', h2,
            «$block_push_advance_9», decide_eq_true h3', h3, ite_true,
            «$block_push_advance_11», «$block_push_advance_13», «$block_push_advance_10»,
            «$block_push_advance_7», dwCfaAdvanceLoc2, ofInt_toUInt8, Id.run, pure]
        · have h3' : ¬ (delta < (65536 : UInt64)) := h3
          simp only [«$block_push_advance_0», show target - location = delta from rfl,
            h0, hne0, Bool.false_eq_true, ite_false, «$block_push_advance_2», «$block_push_advance_3»,
            decide_eq_false h1', h1, «$block_push_advance_6», decide_eq_false h2', h2,
            «$block_push_advance_9», decide_eq_false h3', h3,
            «$block_push_advance_12», «$block_push_advance_13», «$block_push_advance_10»,
            «$block_push_advance_7», dwCfaAdvanceLoc4, ofInt_toUInt32, Id.run, pure]

-- Concrete canonical System V x86-64 and AArch64 call frames built via `cfi_event`.
private def sysvSampleFrame : FrameEvents :=
  let e0 := «frame_events» true
  let e1 := («cfi_event» e0 eventEnter 4 sysvFrameBytes 0).2
  let e2 := («cfi_event» e1 eventSave 8 x86RbxHw 16).2
  let e3 := («cfi_event» e2 eventLeave 24 0 0).2
  («cfi_event» e3 eventResume 28 0 0).2

private def armSampleFrame : FrameEvents :=
  let e0 := «frame_events» true
  let e1 := («cfi_event» e0 eventEnter 4 sysvFrameBytes 0).2
  let e2 := («cfi_event» e1 eventSave 8 19 0).2
  let e3 := («cfi_event» e2 eventLeave 24 0 0).2
  («cfi_event» e3 eventResume 28 0 0).2

private def sysvSampleProgram : Array UInt8 :=
  #[0x44, 0x0e, 0x28, 0x44, 0x83, 0x03, 0x50, 0x0a, 0x0e, 0x08, 0xc3, 0x44, 0x0b]

private def armSampleProgram : Array UInt8 :=
  #[0x44, 0x0e, 0x20, 0x44, 0x93, 0x04, 0x50, 0x0a, 0x0e, 0x00, 0xd3, 0x44, 0x0b]

set_option maxRecDepth 8192 in
theorem emitted_call_program :
    («system_v_program$fuel» (m := Option) 200 sysvSampleFrame 32 false).map Prod.fst =
      some sysvSampleProgram ∧
    («system_v_program$fuel» (m := Option) 200 armSampleFrame 32 true).map Prod.fst =
      some armSampleProgram ∧
    «frame_size$fuel» (m := Option) 100 sysvSampleProgram false = some (some sysvFrameBytes) ∧
    «frame_size$fuel» (m := Option) 100 armSampleProgram true = some (some sysvFrameBytes) ∧
    («system_v_program$fuel» (m := Option) 200
      («cfi_event» sysvSampleFrame eventLeave 32 0 0).2 32 false).map Prod.fst =
      some sysvSampleProgram ∧
    «advance_bytes» dwCfaAdvanceLoc1 = some (2 : UInt64) ∧
    «advance_bytes» dwCfaAdvanceLoc2 = some (3 : UInt64) ∧
    «advance_bytes» dwCfaAdvanceLoc4 = some (5 : UInt64) ∧
    «write_eh_frame$fuel» (m := Option) 100 #[0x1000, 0, 0, 0] #[] = some #[] ∧
    «write_eh_frame$fuel» (m := Option) 100 #[UInt64.ofNat (2 ^ 64 - 4), 8, 0, 0] #[] = some #[] := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- 3. Table validation, `.eh_frame` indexing, and CFA row execution
-- ---------------------------------------------------------------------------

def ValidFn (f : Function) : Prop :=
  0 < f.length.toNat ∧ f.start.toNat + f.length.toNat < 2 ^ 64

def DisjointFn (a b : Function) : Prop :=
  a.start.toNat + a.length.toNat ≤ b.start.toNat ∨
  b.start.toNat + b.length.toNat ≤ a.start.toNat

def CoversFn (f : Function) (pc : UInt64) : Prop :=
  f.start ≤ pc ∧ pc - f.start < f.length

/-- Range validation in `table_new$fuel` rejects empty intervals, wrapping intervals,
and overlapping pairs with `TABLE_BAD_RANGE`, and malformed `.eh_frame` bytes with
`TABLE_BAD_FRAME`. -/
theorem table_ranges_disjoint :
    (∀ (addr : UInt64) (eh : Array UInt8) (s : UInt64),
      «table_new$fuel» (m := Option) 40 addr eh #[«function» s 0] =
        some (Except.error tableBadRange)) ∧
    (∀ (addr : UInt64) (eh : Array UInt8) (s len : UInt64),
      s + len < s →
      «table_new$fuel» (m := Option) 40 addr eh #[«function» s len] =
        some (Except.error tableBadRange)) ∧
    (∀ (addr : UInt64) (eh : Array UInt8),
      «table_new$fuel» (m := Option) 80 addr eh
        #[«function» 0x1000 0x40, «function» 0x1020 0x40] =
        some (Except.error tableBadRange)) ∧
    (∀ (addr : UInt64),
      «table_new$fuel» (m := Option) 80 addr #[0xff, 0xff, 0xff, 0xff] #[] =
        some (Except.error tableBadFrame)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addr eh s
    change «$block_table_new_0$fuel» (m := Option) 39 addr eh #[«function» s 0] = _
    simp [«$block_table_new_0$fuel», «$block_table_new_1$fuel», «$block_table_new_2$fuel»,
          «$block_table_new_5$fuel», «$block_table_new_4$fuel», «$block_table_new_7$fuel»,
          «$block_table_new_9$fuel», «$block_table_new_10$fuel», «function», tableBadRange]
  · intro addr eh s len hwrap
    have hlen_ne : len ≠ 0 := by
      intro hz; subst hz; simp [UInt64.add_zero] at hwrap
    change «$block_table_new_0$fuel» (m := Option) 39 addr eh #[«function» s len] = _
    simp [«$block_table_new_0$fuel», «$block_table_new_1$fuel», «$block_table_new_2$fuel»,
          «$block_table_new_5$fuel», «$block_table_new_4$fuel», «$block_table_new_8$fuel»,
          «$block_table_new_9$fuel», «$block_table_new_10$fuel», «function»,
          hlen_ne, hwrap, tableBadRange]
  · intro addr eh
    change «$block_table_new_0$fuel» (m := Option) 79 addr eh
      #[«function» 0x1000 0x40, «function» 0x1020 0x40] = _
    simp [«$block_table_new_0$fuel», «$block_table_new_1$fuel», «$block_table_new_2$fuel»,
          «$block_table_new_5$fuel», «$block_table_new_4$fuel», «$block_table_new_8$fuel»,
          «$block_table_new_9$fuel», «$block_table_new_11$fuel», «$block_table_new_12$fuel»,
          «$block_table_new_14$fuel», «$block_table_new_15$fuel», «$block_table_new_16$fuel»,
          «$block_table_new_18$fuel», «$block_table_new_20$fuel», «$block_table_new_22$fuel»,
          «$block_table_new_23$fuel», «$block_table_new_28$fuel», «function», tableBadRange]
  · intro addr
    have hread : «read_u32$fuel» (m := Option) 73 #[0xff, 0xff, 0xff, 0xff] («reader» 0 4) =
        some (0xffffffff, Reader.mk 4 4 true) := by rfl
    have hentry : «entry_at$fuel» (m := Option) 69 #[0xff, 0xff, 0xff, 0xff] 0 =
        some none := by rfl
    have hsec : «section_new» addr #[0xff, 0xff, 0xff, 0xff] =
        Section.mk addr #[0xff, 0xff, 0xff, 0xff] := by
      simp [«section_new», «$block_section_new_0», Id.run, pure]
    have hsz4 : Nat.toUInt64 (#[0xff, 0xff, 0xff, 0xff] : Array UInt8).size = 4 := by decide
    have hz0 : UInt64.ofInt (Int.ofNat (0 : UInt64).toNat) = 0 := rfl
    have hidx : «frame_index$fuel» (m := Option) 76 («section_new» addr #[0xff, 0xff, 0xff, 0xff]) =
        some none := by
      rw [hsec]
      change «$block_frame_index_0$fuel» (m := Option) 75 (Section.mk addr #[0xff, 0xff, 0xff, 0xff]) = _
      rw [«$block_frame_index_0$fuel»]
      simp only [hz0]
      rw [«$block_frame_index_1$fuel»]
      simp only [hsz4, hread, bind, Option.bind, «reader_ok», «$block_reader_ok_0», Id.run, pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
      rw [«$block_frame_index_4$fuel»]
      simp only [show ((0xffffffff : UInt64) == 0) = false by decide]
      rw [«$block_frame_index_5$fuel»]
      simp only [Bool.false_eq_true, ite_false]
      rw [«$block_frame_index_7$fuel»]
      rw [«$block_frame_index_8$fuel»]
      simp only [hentry, bind, Option.bind]
      rw [«$block_frame_index_12$fuel»]
      rfl
    change «$block_table_new_0$fuel» (m := Option) 79 addr #[0xff, 0xff, 0xff, 0xff] #[] = _
    rw [«$block_table_new_0$fuel»]
    simp only
    rw [«$block_table_new_1$fuel»]
    simp only [show decide ((0 : UInt64) < (#[] : Array Function).size.toUInt64) = false by decide,
      Bool.false_eq_true, ite_false]
    rw [«$block_table_new_3$fuel»]
    simp only [hidx]
    rw [«$block_table_new_31$fuel»]
    rfl

private def scanFuel (remaining : Nat) : Nat := 9 * remaining + 2

private theorem function_at_loop (table : GeneratedTable) (pc : UInt64)
    (hsize : table.functions.size < 2 ^ 64)
    (i remaining : Nat) (hspan : i + remaining = table.functions.size) (extra : Nat) :
    (∀ f, «$block_function_at_1$fuel» (m := Option) (extra + scanFuel remaining)
            (UInt64.ofNat i) table.functions.size.toUInt64 pc table = some (some f) →
      ∃ j, i ≤ j ∧ j < table.functions.size ∧ table.functions[j]? = some f ∧ CoversFn f pc) ∧
    («$block_function_at_1$fuel» (m := Option) (extra + scanFuel remaining)
            (UInt64.ofNat i) table.functions.size.toUInt64 pc table = some none →
      ∀ j, i ≤ j → j < table.functions.size →
        ∀ f, table.functions[j]? = some f → ¬ CoversFn f pc) := by
  have hsz_nat : table.functions.size.toUInt64.toNat = table.functions.size :=
    toNat_ofNat_u64 table.functions.size hsize
  induction remaining generalizing i with
  | zero =>
    have hi : i = table.functions.size := by omega
    subst hi
    have hge : ¬ (UInt64.ofNat table.functions.size < table.functions.size.toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_u64 _ hsize]
      omega
    constructor
    · intro f h
      simp only [scanFuel, Nat.mul_zero, Nat.zero_add,
        «$block_function_at_1$fuel», decide_eq_false hge, Bool.false_eq_true, ite_false,
        «$block_function_at_3$fuel»] at h
      cases h
    · intro _ j hj1 hj2; omega
  | succ n ih =>
    have hi_lt : i < table.functions.size := by omega
    have hlt : UInt64.ofNat i < table.functions.size.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_u64 _ (by omega), hsz_nat]
      exact hi_lt
    have hget : table.functions[(UInt64.ofNat i).toNat]? = some (table.functions[i]'hi_lt) := by
      rw [toNat_ofNat_u64 _ (by omega), Array.getElem?_eq_getElem hi_lt]
    have hinc : UInt64.ofNat i + (1 : UInt64) = UInt64.ofNat (i + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
          show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hfuel : extra + scanFuel (n + 1) = extra + scanFuel n + 9 := by
      unfold scanFuel; omega
    by_cases hcov : CoversFn (table.functions[i]'hi_lt) pc
    · rcases hcov with ⟨hlo, hhi⟩
      have hge_lo : pc ≥ (table.functions[i]'hi_lt).start := hlo
      have hres : «$block_function_at_1$fuel» (m := Option) (extra + scanFuel (n + 1))
          (UInt64.ofNat i) table.functions.size.toUInt64 pc table =
          some (some (table.functions[i]'hi_lt)) := by
        rw [hfuel, «$block_function_at_1$fuel»]
        simp only [decide_eq_true hlt, ite_true]
        rw [«$block_function_at_2$fuel»]
        simp only [hget]
        rw [«$block_function_at_5$fuel»]
        simp only [decide_eq_true hge_lo, ite_true]
        rw [«$block_function_at_7$fuel»]
        simp only [decide_eq_true hhi]
        rw [«$block_function_at_9$fuel»]
        simp only [↓reduceIte]
        rw [«$block_function_at_10$fuel»]
        rfl
      constructor
      · intro f hf
        rw [hres] at hf
        cases hf
        exact ⟨i, Nat.le_refl _, hi_lt, Array.getElem?_eq_getElem hi_lt, hlo, hhi⟩
      · intro hn; rw [hres] at hn; cases hn
    · have hstep : «$block_function_at_1$fuel» (m := Option) (extra + scanFuel (n + 1))
          (UInt64.ofNat i) table.functions.size.toUInt64 pc table =
          «$block_function_at_1$fuel» (m := Option) (extra + scanFuel n)
            (UInt64.ofNat (i + 1)) table.functions.size.toUInt64 pc table := by
        rw [hfuel, «$block_function_at_1$fuel»]
        simp only [decide_eq_true hlt, ite_true]
        rw [«$block_function_at_2$fuel»]
        simp only [hget]
        rw [«$block_function_at_5$fuel»]
        by_cases hlo : (table.functions[i]'hi_lt).start ≤ pc
        · have hge_lo : pc ≥ (table.functions[i]'hi_lt).start := hlo
          have hnhi : ¬ (pc - (table.functions[i]'hi_lt).start < (table.functions[i]'hi_lt).length) :=
            fun h => hcov ⟨hlo, h⟩
          simp only [decide_eq_true hge_lo, ite_true]
          rw [«$block_function_at_7$fuel»]
          simp only [decide_eq_false hnhi]
          rw [«$block_function_at_9$fuel»]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [«$block_function_at_11$fuel»]
          rw [«$block_function_at_12$fuel»]
          rw [«$block_function_at_4$fuel»]
          rw [«$block_function_at_14$fuel»]
          simp only [hinc]
        · have hnge_lo : ¬ (pc ≥ (table.functions[i]'hi_lt).start) := hlo
          simp only [decide_eq_false hnge_lo, Bool.false_eq_true, ite_false]
          rw [«$block_function_at_8$fuel»]
          simp only
          rw [«$block_function_at_9$fuel»]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [«$block_function_at_11$fuel»]
          rw [«$block_function_at_12$fuel»]
          rw [«$block_function_at_4$fuel»]
          rw [«$block_function_at_14$fuel»]
          simp only [hinc]
      obtain ⟨ihSome, ihNone⟩ := ih (i + 1) (by omega)
      constructor
      · intro f hf
        rw [hstep] at hf
        obtain ⟨j, hj1, hj2, hgetj, hcj⟩ := ihSome f hf
        exact ⟨j, by omega, hj2, hgetj, hcj⟩
      · intro hn j hj1 hj2 f hf
        rw [hstep] at hn
        by_cases heq : j = i
        · subst heq
          rw [Array.getElem?_eq_getElem hi_lt] at hf
          cases hf; exact hcov
        · exact ihNone hn j (by omega) hj2 f hf

theorem function_lookup_unique (table : GeneratedTable) (pc : UInt64) (extra : Nat)
    (hsize : table.functions.size < 2 ^ 64)
    (hdisj : ∀ i j, ∀ hi : i < table.functions.size, ∀ hj : j < table.functions.size,
      i ≠ j → DisjointFn (table.functions[i]'hi) (table.functions[j]'hj)) :
    (∀ f, «function_at$fuel» (m := Option) (extra + scanFuel table.functions.size + 2) table pc =
        some (some f) →
      (∃ i, ∃ hi : i < table.functions.size, table.functions[i]'hi = f ∧ CoversFn f pc) ∧
      (∀ j, ∀ hj : j < table.functions.size, CoversFn (table.functions[j]'hj) pc →
        table.functions[j]'hj = f)) ∧
    («function_at$fuel» (m := Option) (extra + scanFuel table.functions.size + 2) table pc =
        some none →
      ∀ j, ∀ hj : j < table.functions.size, ¬ CoversFn (table.functions[j]'hj) pc) := by
  have ⟨hsome, hnone⟩ := function_at_loop table pc hsize 0 table.functions.size (Nat.zero_add _) extra
  have hdef : «function_at$fuel» (m := Option) (extra + scanFuel table.functions.size + 2) table pc =
      «$block_function_at_1$fuel» (m := Option) (extra + scanFuel table.functions.size)
        (UInt64.ofNat 0) table.functions.size.toUInt64 pc table := by
    change «$block_function_at_0$fuel» (m := Option) (extra + scanFuel table.functions.size + 1)
      pc table = _
    simp only [«$block_function_at_0$fuel»]
    rfl
  constructor
  · intro f hf
    rw [hdef] at hf
    obtain ⟨i, _, hi, hget, hcov⟩ := hsome f hf
    rw [Array.getElem?_eq_getElem hi] at hget
    have heqf : table.functions[i]'hi = f := Option.some.inj hget
    refine ⟨⟨i, hi, heqf, hcov⟩, ?_⟩
    intro j hj hcovj
    by_cases hij : j = i
    · subst hij; exact heqf
    · exfalso
      have hd := hdisj i j hi hj (Ne.symm hij)
      rw [heqf] at hd
      have hsub1 : (pc - f.start).toNat = pc.toNat - f.start.toNat :=
        UInt64.toNat_sub_of_le _ _ hcov.1
      have hsub2 : (pc - (table.functions[j]'hj).start).toNat =
          pc.toNat - (table.functions[j]'hj).start.toNat :=
        UInt64.toNat_sub_of_le _ _ hcovj.1
      have h1 := UInt64.le_iff_toNat_le.mp hcov.1
      have h2 := UInt64.lt_iff_toNat_lt.mp hcov.2
      have h3 := UInt64.le_iff_toNat_le.mp hcovj.1
      have h4 := UInt64.lt_iff_toNat_lt.mp hcovj.2
      rcases hd with hleft | hright <;> omega
  · intro hn j hj
    rw [hdef] at hn
    exact hnone hn j (Nat.zero_le _) hj (table.functions[j]'hj) (Array.getElem?_eq_getElem hj)

private theorem find_fde_loop (entries : Array Fde) (addr : UInt64)
    (hsize : entries.size < 2 ^ 64)
    (i remaining : Nat) (hspan : i + remaining = entries.size) (extra : Nat) :
    (∀ fde, «$block_find_fde_1$fuel» (m := Option) (extra + scanFuel remaining)
              (UInt64.ofNat i) entries.size.toUInt64 addr entries = some (some fde) →
      ∃ j, ∃ hj : j < entries.size, i ≤ j ∧ entries[j]'hj = fde ∧
        fde.start ≤ addr ∧ addr - fde.start < fde.length) ∧
    («$block_find_fde_1$fuel» (m := Option) (extra + scanFuel remaining)
              (UInt64.ofNat i) entries.size.toUInt64 addr entries = some none →
      ∀ j, ∀ hj : j < entries.size, i ≤ j →
        ¬ ((entries[j]'hj).start ≤ addr ∧ addr - (entries[j]'hj).start < (entries[j]'hj).length)) := by
  have hsz_nat : entries.size.toUInt64.toNat = entries.size :=
    toNat_ofNat_u64 entries.size hsize
  induction remaining generalizing i with
  | zero =>
    have hi : i = entries.size := by omega
    subst hi
    have hge : ¬ (UInt64.ofNat entries.size < entries.size.toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_u64 _ hsize]
      omega
    constructor
    · intro fde h
      simp only [scanFuel, Nat.mul_zero, Nat.zero_add,
        «$block_find_fde_1$fuel», decide_eq_false hge, Bool.false_eq_true, ite_false,
        «$block_find_fde_3$fuel»] at h
      cases h
    · intro _ j hj hij; omega
  | succ n ih =>
    have hi_lt : i < entries.size := by omega
    have hlt : UInt64.ofNat i < entries.size.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_u64 _ (by omega), hsz_nat]
      exact hi_lt
    have hget : entries[(UInt64.ofNat i).toNat]? = some (entries[i]'hi_lt) := by
      rw [toNat_ofNat_u64 _ (by omega), Array.getElem?_eq_getElem hi_lt]
    have hinc : UInt64.ofNat i + (1 : UInt64) = UInt64.ofNat (i + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toNat_ofNat_u64 _ (by omega), toNat_ofNat_u64 _ (by omega),
          show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hfuel : extra + scanFuel (n + 1) = extra + scanFuel n + 9 := by
      unfold scanFuel; omega
    by_cases hcov : (entries[i]'hi_lt).start ≤ addr ∧ addr - (entries[i]'hi_lt).start < (entries[i]'hi_lt).length
    · have hge_lo : addr ≥ (entries[i]'hi_lt).start := hcov.1
      have hres : «$block_find_fde_1$fuel» (m := Option) (extra + scanFuel (n + 1))
          (UInt64.ofNat i) entries.size.toUInt64 addr entries =
          some (some (entries[i]'hi_lt)) := by
        rw [hfuel, «$block_find_fde_1$fuel»]
        simp only [decide_eq_true hlt, ite_true]
        rw [«$block_find_fde_2$fuel»]
        simp only [hget]
        rw [«$block_find_fde_5$fuel»]
        simp only [decide_eq_true hge_lo, ite_true]
        rw [«$block_find_fde_7$fuel»]
        simp only [decide_eq_true hcov.2]
        rw [«$block_find_fde_9$fuel»]
        simp only [↓reduceIte]
        rw [«$block_find_fde_10$fuel»]
        rfl
      constructor
      · intro fde hf
        rw [hres] at hf; cases hf
        exact ⟨i, hi_lt, Nat.le_refl _, rfl, hcov.1, hcov.2⟩
      · intro hn; rw [hres] at hn; cases hn
    · have hstep : «$block_find_fde_1$fuel» (m := Option) (extra + scanFuel (n + 1))
          (UInt64.ofNat i) entries.size.toUInt64 addr entries =
          «$block_find_fde_1$fuel» (m := Option) (extra + scanFuel n)
            (UInt64.ofNat (i + 1)) entries.size.toUInt64 addr entries := by
        rw [hfuel, «$block_find_fde_1$fuel»]
        simp only [decide_eq_true hlt, ite_true]
        rw [«$block_find_fde_2$fuel»]
        simp only [hget]
        rw [«$block_find_fde_5$fuel»]
        by_cases hlo : (entries[i]'hi_lt).start ≤ addr
        · have hge_lo : addr ≥ (entries[i]'hi_lt).start := hlo
          have hnhi : ¬ (addr - (entries[i]'hi_lt).start < (entries[i]'hi_lt).length) :=
            fun h => hcov ⟨hlo, h⟩
          simp only [decide_eq_true hge_lo, ite_true]
          rw [«$block_find_fde_7$fuel»]
          simp only [decide_eq_false hnhi]
          rw [«$block_find_fde_9$fuel»]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [«$block_find_fde_11$fuel»]
          rw [«$block_find_fde_12$fuel»]
          rw [«$block_find_fde_4$fuel»]
          rw [«$block_find_fde_14$fuel»]
          simp only [hinc]
        · have hnge_lo : ¬ (addr ≥ (entries[i]'hi_lt).start) := hlo
          simp only [decide_eq_false hnge_lo, Bool.false_eq_true, ite_false]
          rw [«$block_find_fde_8$fuel»]
          simp only
          rw [«$block_find_fde_9$fuel»]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [«$block_find_fde_11$fuel»]
          rw [«$block_find_fde_12$fuel»]
          rw [«$block_find_fde_4$fuel»]
          rw [«$block_find_fde_14$fuel»]
          simp only [hinc]
      obtain ⟨ihSome, ihNone⟩ := ih (i + 1) (by omega)
      constructor
      · intro fde hf
        rw [hstep] at hf
        obtain ⟨j, hj, hij, hgetj, h1, h2⟩ := ihSome fde hf
        exact ⟨j, hj, by omega, hgetj, h1, h2⟩
      · intro hn j hj hij
        rw [hstep] at hn
        by_cases heq : j = i
        · subst heq; exact hcov
        · exact ihNone hn j hj (by omega)

theorem fde_lookup_exact (entries : Array Fde) (addr : UInt64) (extra : Nat)
    (hsize : entries.size < 2 ^ 64) :
    (∀ fde, «find_fde$fuel» (m := Option) (extra + scanFuel entries.size + 2) entries addr =
        some (some fde) →
      ∃ i, ∃ hi : i < entries.size, entries[i]'hi = fde ∧
        fde.start ≤ addr ∧ addr - fde.start < fde.length) ∧
    («find_fde$fuel» (m := Option) (extra + scanFuel entries.size + 2) entries addr =
        some none →
      ∀ i, ∀ hi : i < entries.size,
        ¬ ((entries[i]'hi).start ≤ addr ∧ addr - (entries[i]'hi).start < (entries[i]'hi).length)) := by
  have ⟨hsome, hnone⟩ := find_fde_loop entries addr hsize 0 entries.size (Nat.zero_add _) extra
  have hdef : «find_fde$fuel» (m := Option) (extra + scanFuel entries.size + 2) entries addr =
      «$block_find_fde_1$fuel» (m := Option) (extra + scanFuel entries.size)
        (UInt64.ofNat 0) entries.size.toUInt64 addr entries := by
    change «$block_find_fde_0$fuel» (m := Option) (extra + scanFuel entries.size + 1) addr entries = _
    simp only [«$block_find_fde_0$fuel»]
    rfl
  constructor
  · intro fde hf
    rw [hdef] at hf
    obtain ⟨i, hi, _, heq, h1, h2⟩ := hsome fde hf
    exact ⟨i, hi, heq, h1, h2⟩
  · intro hn i hi
    rw [hdef] at hn
    exact hnone hn i hi (Nat.zero_le _)

-- End-to-end emission -> indexing -> CIE/FDE lookup -> row execution for both ABIs.
private noncomputable def roundtripSysvCheck : Option Bool := do
  let frame ← «write_eh_frame$fuel» (m := Option) 300
    #[0x10000, 32, 0, sysvSampleProgram.size.toUInt64] sysvSampleProgram
  let sec := «section_new» 0x400000 frame
  let some entries ← «frame_index$fuel» (m := Option) 1200 sec | pure false
  if entries.size != 1 then pure false else
  let some fde ← «find_fde$fuel» (m := Option) 40 entries 0x10010 | pure false
  let outside ← «find_fde$fuel» (m := Option) 40 entries 0x10020
  if outside.isSome then pure false else
  let some cie ← «cie_at$fuel» (m := Option) 600 frame 0x400000 fde.cie | pure false
  let (body, bodyStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiSysvX64 0x10010
  let (leave, leaveStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiSysvX64 0x10018
  let (resumed, resumedStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiSysvX64 0x1001c
  let some rbxSlot ← «register_index$fuel» (m := Option) 40 abiSysvX64 dwRbx.toUInt64 | pure false
  let some rbpSlot ← «register_index$fuel» (m := Option) 40 abiSysvX64 dwRbp.toUInt64 | pure false
  let retSlot := «register_count» abiSysvX64
  pure (
    «fde_start» fde == 0x10000 &&
    «fde_length» fde == 32 &&
    cie.code_alignment == 1 &&
    cie.return_column == 16 &&
    bodyStatus == 0 &&
    «row_cfa_kind» body == cfaByRegister &&
    «row_cfa_register» body == dwRsp &&
    «row_cfa_offset» body == 40 &&
    «row_rule» body rbxSlot == (ruleOffset, (0 : UInt64) - 24, 0) &&
    «row_rule» body rbpSlot == (ruleSameValue, 0, 0) &&
    «row_rule» body retSlot == (ruleOffset, (0 : UInt64) - 8, 0) &&
    leaveStatus == 0 &&
    «row_cfa_offset» leave == sysvReturnOffset &&
    «row_rule» leave rbxSlot == (ruleSameValue, 0, 0) &&
    resumedStatus == 0 &&
    «row_cfa_offset» resumed == 40 &&
    «row_rule» resumed rbxSlot == (ruleOffset, (0 : UInt64) - 24, 0))

private noncomputable def roundtripArmCheck : Option Bool := do
  let frame ← «absolute_frame$fuel» (m := Option) 300
    #[0x20000, 32, 0, armSampleProgram.size.toUInt64] armSampleProgram true
  let sec := «section_new» 0x500000 frame
  let some entries ← «frame_index$fuel» (m := Option) 1200 sec | pure false
  if entries.size != 1 then pure false else
  let some fde ← «find_fde$fuel» (m := Option) 40 entries 0x20010 | pure false
  let outside ← «find_fde$fuel» (m := Option) 40 entries 0x1fffc
  if outside.isSome then pure false else
  let some cie ← «cie_at$fuel» (m := Option) 600 frame 0x500000 fde.cie | pure false
  let (body, bodyStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiAarch64 0x20010
  let (leave, leaveStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiAarch64 0x20018
  let (resumed, resumedStatus) ← «row_at$fuel» (m := Option) 2000 sec fde abiAarch64 0x2001c
  let some x19Slot ← «register_index$fuel» (m := Option) 40 abiAarch64 19 | pure false
  let some x20Slot ← «register_index$fuel» (m := Option) 40 abiAarch64 20 | pure false
  let retSlot := «register_count» abiAarch64
  pure (
    «fde_start» fde == 0x20000 &&
    «fde_length» fde == 32 &&
    cie.code_alignment == 1 &&
    cie.return_column == 30 &&
    bodyStatus == 0 &&
    «row_cfa_kind» body == cfaByRegister &&
    «row_cfa_register» body == dwArmSp &&
    «row_cfa_offset» body == 32 &&
    «row_rule» body x19Slot == (ruleOffset, (0 : UInt64) - 32, 0) &&
    «row_rule» body x20Slot == (ruleSameValue, 0, 0) &&
    «row_rule» body retSlot == (ruleSameValue, 0, 0) &&
    leaveStatus == 0 &&
    «row_cfa_offset» leave == aarch64ReturnOffset &&
    «row_rule» leave x19Slot == (ruleSameValue, 0, 0) &&
    resumedStatus == 0 &&
    «row_cfa_offset» resumed == 32 &&
    «row_rule» resumed x19Slot == (ruleOffset, (0 : UInt64) - 32, 0))

set_option maxRecDepth 16384 in
theorem eh_frame_indexed :
    roundtripSysvCheck = some true ∧ roundtripArmCheck = some true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem emitted_call_row :
    (do
      let frame ← «write_eh_frame$fuel» (m := Option) 300
        #[0x10000, 32, 0, sysvSampleProgram.size.toUInt64] sysvSampleProgram
      let sec := «section_new» 0x400000 frame
      let some entries ← «frame_index$fuel» (m := Option) 1200 sec | pure false
      let some fde ← «find_fde$fuel» (m := Option) 40 entries 0x10010 | pure false
      let (row, status) ← «row_at$fuel» (m := Option) 2000 sec fde abiSysvX64 0x10010
      pure (status == 0 && «row_cfa_kind» row == cfaByRegister &&
            «row_cfa_register» row == «stack_register» abiSysvX64 &&
            «row_cfa_offset» row == 32 + sysvReturnOffset)) = some true ∧
    (do
      let frame ← «absolute_frame$fuel» (m := Option) 300
        #[0x20000, 32, 0, armSampleProgram.size.toUInt64] armSampleProgram true
      let sec := «section_new» 0x500000 frame
      let some entries ← «frame_index$fuel» (m := Option) 1200 sec | pure false
      let some fde ← «find_fde$fuel» (m := Option) 40 entries 0x20010 | pure false
      let (row, status) ← «row_at$fuel» (m := Option) 2000 sec fde abiAarch64 0x20010
      pure (status == 0 && «row_cfa_kind» row == cfaByRegister &&
            «row_cfa_register» row == «stack_register» abiAarch64 &&
            «row_cfa_offset» row == 32 + aarch64ReturnOffset)) = some true := by
  decide +kernel

theorem call_walk_locations :
    (∀ r : Row, ∀ k op len : UInt64, («set_rule» r none k op len).2 = r) ∧
    (∀ r : Row, ∀ idx k op len : UInt64,
      sysvRowBase + idx.toNat * ruleStride + ruleStride ≤ r.words.size →
      r.words.size < 2 ^ 64 →
      «row_rule» («set_rule» r (some idx) k op len).2 idx = (k, op, len)) ∧
    (∀ r initial : Row, ∀ idx : UInt64,
      sysvRowBase + idx.toNat * ruleStride + ruleStride ≤ r.words.size →
      r.words.size < 2 ^ 64 →
      «row_rule» («restore_rule» r initial (some idx)).2 idx = «row_rule» initial idx) := by
  have hread : ∀ r : Row, ∀ atIdx val : UInt64, atIdx.toNat < r.words.size →
      «word» («set_word» r atIdx val).2 atIdx = val := by
    intro r atIdx val hfit
    simp [«word», «set_word», hfit, «Option::unwrap_or»]
  have hother : ∀ r : Row, ∀ a b val : UInt64, a ≠ b →
      «word» («set_word» r a val).2 b = «word» r b := by
    intro r a b val hne
    have hdiff : a.toNat ≠ b.toNat := fun eq => hne (UInt64.toNat_inj.mp eq)
    simp [«word», «set_word», hdiff]
  have hsize : ∀ r : Row, ∀ a val : UInt64, («set_word» r a val).2.words.size = r.words.size := by
    intro r a val; simp [«set_word»]
  have hbounds : ∀ r : Row, ∀ idx : UInt64,
      sysvRowBase + idx.toNat * ruleStride + ruleStride ≤ r.words.size →
      r.words.size < 2 ^ 64 →
      ((5 : UInt64) + idx * (3 : UInt64)).toNat = 5 + idx.toNat * 3 ∧
      ((5 : UInt64) + idx * (3 : UInt64) + 1).toNat = 5 + idx.toNat * 3 + 1 ∧
      ((5 : UInt64) + idx * (3 : UInt64) + 2).toNat = 5 + idx.toNat * 3 + 2 ∧
      5 + idx.toNat * 3 + 2 < r.words.size := by
    intro r idx hfit hsz
    unfold sysvRowBase ruleStride at hfit
    have hmul : idx.toNat * 3 < 2 ^ 64 := by omega
    have hpt : ((5 : UInt64) + idx * (3 : UInt64)).toNat = 5 + idx.toNat * 3 := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, show (5 : UInt64).toNat = 5 from rfl,
          show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt hmul,
          Nat.mod_eq_of_lt (by omega)]
    have hpt1 : ((5 : UInt64) + idx * (3 : UInt64) + 1).toNat = 5 + idx.toNat * 3 + 1 := by
      rw [UInt64.toNat_add, hpt, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hpt2 : ((5 : UInt64) + idx * (3 : UInt64) + 2).toNat = 5 + idx.toNat * 3 + 2 := by
      rw [UInt64.toNat_add, hpt, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hpt, hpt1, hpt2, by omega⟩
  refine ⟨fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro r idx k op len hfit hsz
    obtain ⟨hpt, hpt1, hpt2, hlt⟩ := hbounds r idx hfit hsz
    have hd1 : (5 : UInt64) + idx * 3 + 1 ≠ 5 + idx * 3 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    have hd2 : (5 : UInt64) + idx * 3 + 2 ≠ 5 + idx * 3 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    have hd3 : (5 : UInt64) + idx * 3 + 2 ≠ 5 + idx * 3 + 1 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    change («word» («set_word» («set_word» («set_word» r (5 + idx * 3) k).2
              (5 + idx * 3 + 1) op).2 (5 + idx * 3 + 2) len).2 (5 + idx * 3),
            «word» («set_word» («set_word» («set_word» r (5 + idx * 3) k).2
              (5 + idx * 3 + 1) op).2 (5 + idx * 3 + 2) len).2 (5 + idx * 3 + 1),
            «word» («set_word» («set_word» («set_word» r (5 + idx * 3) k).2
              (5 + idx * 3 + 1) op).2 (5 + idx * 3 + 2) len).2 (5 + idx * 3 + 2)) = (k, op, len)
    rw [hother _ _ _ _ hd2, hother _ _ _ _ hd1, hread _ _ _ (by omega),
        hother _ _ _ _ hd3, hread _ _ _ (by rw [hsize]; omega),
        hread _ _ _ (by rw [hsize, hsize]; omega)]
  · intro r initial idx hfit hsz
    obtain ⟨hpt, hpt1, hpt2, hlt⟩ := hbounds r idx hfit hsz
    have hd1 : (5 : UInt64) + idx * 3 + 1 ≠ 5 + idx * 3 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    have hd2 : (5 : UInt64) + idx * 3 + 2 ≠ 5 + idx * 3 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    have hd3 : (5 : UInt64) + idx * 3 + 2 ≠ 5 + idx * 3 + 1 := by
      rw [Ne, ← UInt64.toNat_inj]; omega
    change («word» («set_word» («set_word» («set_word» r (5 + idx * 3)
              («row_rule» initial idx).1).2
              (5 + idx * 3 + 1) («row_rule» initial idx).2.1).2
              (5 + idx * 3 + 2) («row_rule» initial idx).2.2).2 (5 + idx * 3),
            «word» («set_word» («set_word» («set_word» r (5 + idx * 3)
              («row_rule» initial idx).1).2
              (5 + idx * 3 + 1) («row_rule» initial idx).2.1).2
              (5 + idx * 3 + 2) («row_rule» initial idx).2.2).2 (5 + idx * 3 + 1),
            «word» («set_word» («set_word» («set_word» r (5 + idx * 3)
              («row_rule» initial idx).1).2
              (5 + idx * 3 + 1) («row_rule» initial idx).2.1).2
              (5 + idx * 3 + 2) («row_rule» initial idx).2.2).2 (5 + idx * 3 + 2)) =
      «row_rule» initial idx
    rw [hother _ _ _ _ hd2, hother _ _ _ _ hd1, hread _ _ _ (by omega),
        hother _ _ _ _ hd3, hread _ _ _ (by rw [hsize]; omega),
        hread _ _ _ (by rw [hsize, hsize]; omega)]

end Vesper.DwarfCorrespondence
