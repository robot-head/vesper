import PrologueExtract
open Vesper
namespace PrologueMeasurementProof
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem byte_shape (code : Array UInt64) (base len i : UInt64) :
    byte code base len i =
      if len ≤ i then none else some
        (wrapping_shr_u64 ( «Option::unwrap_or» code[(base + i / 8).toNat]? 0)
          (UInt32.ofInt (Int.ofNat ((i % 8) * 8).toNat)) &&& 255) := by
  unfold byte
  by_cases h : len ≤ i
  · simp [h, Id.run, pure]
  · simp [h, Id.run, pure]

theorem byte_outside (code : Array UInt64) (base len i : UInt64) (h : len ≤ i) :
    byte code base len i = none := by rw [byte_shape, ite_eq_left h]

theorem sat32_nat (a b : UInt64) (h : a.toNat + b.toNat < 2^64) :
    (sat32 a b).toNat = min (a.toNat + b.toNat) 4294967295 := by
  have hn : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
  change (if decide ((a+b) > (4294967295 : UInt64)) then 4294967295 else a+b).toNat = _
  by_cases ht : a+b > (4294967295 : UInt64)
  · have h' := UInt64.lt_iff_toNat_lt.mp ht
    change 4294967295 < (a+b).toNat at h'
    simp only [ht, decide_true, ite_true]
    rw [Nat.min_eq_right (by omega)]
    rfl
  · have h' : (a+b).toNat ≤ 4294967295 := by
      have hh := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ht)
      exact hh
    simp only [ht, decide_false, Bool.false_eq_true, ite_false]
    rw [hn, Nat.min_eq_left (by omega)]

noncomputable abbrev armLoop (fuel : Nat) (i n x : UInt64) (m : Measured)
    (known : Bool) (base : UInt64) (code : Array UInt64) (len : UInt64) :=
  «$block_measure_aarch64_1$fuel» (m := Option) fuel i n x m known base code len

theorem arm_stop (k : Nat) (i n x : UInt64) (m : Measured) (known : Bool)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : ¬ i < n) :
    armLoop (k+2) i n x m known base code len = some m := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_3$fuel»,
    h, decide_false, Bool.false_eq_true, ite_false, pure]

theorem arm_record (k : Nat) (i n x : UInt64) (m : Measured) (known : Bool)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : i < n)
    (hw : word32 code base len (i * 4) = 0xa9bf7bfd) :
    armLoop (k+11) i n x m known base code len =
      armLoop k (i+1) n x {m with frame_record := sat32 m.frame_record 16} known base code len := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_2$fuel», «$block_measure_aarch64_5$fuel», «$block_measure_aarch64_6$fuel», «$block_measure_aarch64_8$fuel», «$block_measure_aarch64_9$fuel», «$block_measure_aarch64_11$fuel», «$block_measure_aarch64_13$fuel», «$block_measure_aarch64_15$fuel», «$block_measure_aarch64_12$fuel», «$block_measure_aarch64_81$fuel», h, hw, decide_true, ite_true, pure, bind]
  rfl

theorem arm_x16_commit (k : Nat) (i n x : UInt64) (m : Measured)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : i < n)
    (hw : word32 code base len (i * 4) = 0xcb3063ff)
    (hx : ¬ x > (4294967295 : UInt64)) :
    armLoop (k+37) i n x m true base code len =
      armLoop k (i+1) n x {m with sp_sub := sat32 m.sp_sub x} false base code len := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_2$fuel», «$block_measure_aarch64_5$fuel», «$block_measure_aarch64_6$fuel», «$block_measure_aarch64_8$fuel», «$block_measure_aarch64_9$fuel», «$block_measure_aarch64_11$fuel», «$block_measure_aarch64_14$fuel», «$block_measure_aarch64_17$fuel», «$block_measure_aarch64_20$fuel», «$block_measure_aarch64_21$fuel», «$block_measure_aarch64_23$fuel», «$block_measure_aarch64_34$fuel», «$block_measure_aarch64_35$fuel», «$block_measure_aarch64_37$fuel», «$block_measure_aarch64_48$fuel», «$block_measure_aarch64_49$fuel», «$block_measure_aarch64_51$fuel», «$block_measure_aarch64_52$fuel», «$block_measure_aarch64_54$fuel», «$block_measure_aarch64_60$fuel», «$block_measure_aarch64_63$fuel», «$block_measure_aarch64_69$fuel», «$block_measure_aarch64_73$fuel», «$block_measure_aarch64_74$fuel», «$block_measure_aarch64_77$fuel», «$block_measure_aarch64_78$fuel», «$block_measure_aarch64_71$fuel», «$block_measure_aarch64_64$fuel», «$block_measure_aarch64_61$fuel», «$block_measure_aarch64_55$fuel», «$block_measure_aarch64_38$fuel», «$block_measure_aarch64_24$fuel», «$block_measure_aarch64_18$fuel», «$block_measure_aarch64_15$fuel», «$block_measure_aarch64_12$fuel», «$block_measure_aarch64_81$fuel», h, hw, hx, decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false, pure, bind]
  rfl

theorem arm_x16_stale (k : Nat) (i n x : UInt64) (m : Measured)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : i < n)
    (hw : word32 code base len (i * 4) = 0xcb3063ff) :
    armLoop (k+25) i n x m false base code len = some m := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_2$fuel», «$block_measure_aarch64_5$fuel», «$block_measure_aarch64_6$fuel», «$block_measure_aarch64_8$fuel», «$block_measure_aarch64_9$fuel», «$block_measure_aarch64_11$fuel», «$block_measure_aarch64_14$fuel», «$block_measure_aarch64_17$fuel», «$block_measure_aarch64_20$fuel», «$block_measure_aarch64_21$fuel», «$block_measure_aarch64_23$fuel», «$block_measure_aarch64_34$fuel», «$block_measure_aarch64_35$fuel», «$block_measure_aarch64_37$fuel», «$block_measure_aarch64_48$fuel», «$block_measure_aarch64_49$fuel», «$block_measure_aarch64_51$fuel», «$block_measure_aarch64_52$fuel», «$block_measure_aarch64_54$fuel», «$block_measure_aarch64_60$fuel», «$block_measure_aarch64_63$fuel», «$block_measure_aarch64_69$fuel», «$block_measure_aarch64_72$fuel», «$block_measure_aarch64_3$fuel», h, hw, decide_true, ite_true, pure, bind]
  rfl

theorem arm_x16_too_big (k : Nat) (i n x : UInt64) (m : Measured)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : i < n)
    (hw : word32 code base len (i * 4) = 0xcb3063ff) (hx : x > (4294967295 : UInt64)) :
    armLoop (k+27) i n x m true base code len = some m := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_2$fuel», «$block_measure_aarch64_5$fuel», «$block_measure_aarch64_6$fuel», «$block_measure_aarch64_8$fuel», «$block_measure_aarch64_9$fuel», «$block_measure_aarch64_11$fuel», «$block_measure_aarch64_14$fuel», «$block_measure_aarch64_17$fuel», «$block_measure_aarch64_20$fuel», «$block_measure_aarch64_21$fuel», «$block_measure_aarch64_23$fuel», «$block_measure_aarch64_34$fuel», «$block_measure_aarch64_35$fuel», «$block_measure_aarch64_37$fuel», «$block_measure_aarch64_48$fuel», «$block_measure_aarch64_49$fuel», «$block_measure_aarch64_51$fuel», «$block_measure_aarch64_52$fuel», «$block_measure_aarch64_54$fuel», «$block_measure_aarch64_60$fuel», «$block_measure_aarch64_63$fuel», «$block_measure_aarch64_69$fuel», «$block_measure_aarch64_73$fuel», «$block_measure_aarch64_74$fuel», «$block_measure_aarch64_76$fuel», «$block_measure_aarch64_3$fuel», h, hw, hx, decide_true, ite_true, pure, bind]
  rfl

theorem arm_movz5000 (k : Nat) (i n x : UInt64) (m : Measured) (known : Bool)
    (base : UInt64) (code : Array UInt64) (len : UInt64) (h : i < n)
    (hw : word32 code base len (i * 4) = 0xd2827110) :
    armLoop (k+29) i n x m known base code len =
      armLoop k (i+1) n 5000 m true base code len := by
  simp only [armLoop, «$block_measure_aarch64_1$fuel», «$block_measure_aarch64_2$fuel», «$block_measure_aarch64_5$fuel», «$block_measure_aarch64_6$fuel», «$block_measure_aarch64_8$fuel», «$block_measure_aarch64_9$fuel», «$block_measure_aarch64_11$fuel», «$block_measure_aarch64_14$fuel», «$block_measure_aarch64_17$fuel», «$block_measure_aarch64_20$fuel», «$block_measure_aarch64_21$fuel», «$block_measure_aarch64_23$fuel», «$block_measure_aarch64_34$fuel», «$block_measure_aarch64_35$fuel», «$block_measure_aarch64_37$fuel», «$block_measure_aarch64_48$fuel», «$block_measure_aarch64_49$fuel», «$block_measure_aarch64_51$fuel», «$block_measure_aarch64_52$fuel», «$block_measure_aarch64_54$fuel», «$block_measure_aarch64_59$fuel», «$block_measure_aarch64_61$fuel», «$block_measure_aarch64_55$fuel», «$block_measure_aarch64_38$fuel», «$block_measure_aarch64_24$fuel», «$block_measure_aarch64_18$fuel», «$block_measure_aarch64_15$fuel», «$block_measure_aarch64_12$fuel», «$block_measure_aarch64_81$fuel», h, hw, decide_true, ite_true, pure, bind]
  rfl

def recordSteps : Nat → Measured → Measured
  | 0, m => m
  | k+1, m => recordSteps k {m with frame_record := sat32 m.frame_record 16}

theorem arm_records (remaining k : Nat) (i n x : UInt64) (m : Measured) (known : Bool)
    (base : UInt64) (code : Array UInt64) (len : UInt64)
    (h : i.toNat + remaining = n.toNat)
    (hw : ∀ j : UInt64, i ≤ j → j < n → word32 code base len (j*4) = 0xa9bf7bfd) :
    armLoop (k+11*remaining+2) i n x m known base code len =
      some (recordSteps remaining m) := by
  induction remaining generalizing i m with
  | zero =>
    have eq : i = n := UInt64.toNat_inj.mp (by omega)
    subst i
    simpa only [recordSteps, Nat.mul_zero, Nat.add_zero] using
      arm_stop k n n x m known base code len (UInt64.lt_irrefl _)
  | succ rest ih =>
    have more : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      have hn := n.toNat_lt
      rw [UInt64.lt_iff_toNat_lt] at more
      change i.toNat + 1 < 2^64
      omega
    have inext : i ≤ i+1 := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [show k+11*(rest+1)+2 = (k+11*rest+2)+11 from by omega,
      arm_record _ _ _ _ _ _ _ _ _ more (hw i (UInt64.le_refl _) more)]
    exact ih _ _ (by omega) (fun j hj hlt => hw j (UInt64.le_trans inext hj) hlt)

theorem arm_all_records (k : Nat) (code : Array UInt64) (base len : UInt64)
    (hw : ∀ j : UInt64, j < len / 4 → word32 code base len (j*4) = 0xa9bf7bfd) :
    «measure_aarch64$fuel» (m := Option) (k+11*(len/4).toNat+4) code base len =
      some (recordSteps (len/4).toNat ⟨0,0,0,0⟩) := by
  change armLoop (k+11*(len/4).toNat+2) 0 (len/4) 0 ⟨0,0,0,0⟩ false base code len = _
  exact arm_records _ _ _ _ _ _ _ _ _ _ (by simp) (fun j _ hj => hw j hj)

noncomputable abbrev xLoop (fuel : Nat) (m : Measured) (i base : UInt64)
    (code : Array UInt64) (len : UInt64) :=
  «$block_measure_x86_64_1$fuel» (m := Option) fuel m i base code len

theorem x86_sub8 (k : Nat) (m : Measured) (i base : UInt64) (code : Array UInt64)
    (len imm : UInt64) (h : i < len) (hr : 4 ≤ len-i)
    (h0 : byte code base len i = some 0x48)
    (h1 : byte code base len (i+1) = some 0x83)
    (h2 : byte code base len (i+2) = some 0xec)
    (h3 : byte code base len (i+3) = some imm) (hi : ¬ 128 ≤ imm) :
    xLoop (k+31) m i base code len =
      xLoop k {m with sp_sub := sat32 m.sp_sub imm} (i+4) base code len := by
  simp only [xLoop, «$block_measure_x86_64_1$fuel», «$block_measure_x86_64_3$fuel», «$block_measure_x86_64_5$fuel», «$block_measure_x86_64_7$fuel», «$block_measure_x86_64_8$fuel», «$block_measure_x86_64_10$fuel», «$block_measure_x86_64_11$fuel», «$block_measure_x86_64_13$fuel», «$block_measure_x86_64_14$fuel», «$block_measure_x86_64_16$fuel», «$block_measure_x86_64_19$fuel», «$block_measure_x86_64_21$fuel», «$block_measure_x86_64_23$fuel», «$block_measure_x86_64_25$fuel», «$block_measure_x86_64_26$fuel», «$block_measure_x86_64_28$fuel», «$block_measure_x86_64_30$fuel», «$block_measure_x86_64_32$fuel», «$block_measure_x86_64_33$fuel», «$block_measure_x86_64_35$fuel», «$block_measure_x86_64_36$fuel», «$block_measure_x86_64_38$fuel», «$block_measure_x86_64_39$fuel», «$block_measure_x86_64_43$fuel», «$block_measure_x86_64_42$fuel», «$block_measure_x86_64_47$fuel», «$block_measure_x86_64_48$fuel», «$block_measure_x86_64_41$fuel», «$block_measure_x86_64_29$fuel», «$block_measure_x86_64_20$fuel», «$block_measure_x86_64_17$fuel», h, hr, h0, h1, h2, h3, hi,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, pure, bind]
  rfl

theorem x86_negative8 (k : Nat) (m : Measured) (i base : UInt64) (code : Array UInt64)
    (len imm : UInt64) (h : i < len) (hr : 4 ≤ len-i)
    (h0 : byte code base len i = some 0x48)
    (h1 : byte code base len (i+1) = some 0x83)
    (h2 : byte code base len (i+2) = some 0xec)
    (h3 : byte code base len (i+3) = some imm) (hi : 128 ≤ imm) :
    xLoop (k+27) m i base code len = some m := by
  simp only [xLoop, «$block_measure_x86_64_1$fuel», «$block_measure_x86_64_3$fuel», «$block_measure_x86_64_5$fuel», «$block_measure_x86_64_7$fuel», «$block_measure_x86_64_8$fuel», «$block_measure_x86_64_10$fuel», «$block_measure_x86_64_11$fuel», «$block_measure_x86_64_13$fuel», «$block_measure_x86_64_14$fuel», «$block_measure_x86_64_16$fuel», «$block_measure_x86_64_19$fuel», «$block_measure_x86_64_21$fuel», «$block_measure_x86_64_23$fuel», «$block_measure_x86_64_25$fuel», «$block_measure_x86_64_26$fuel», «$block_measure_x86_64_28$fuel», «$block_measure_x86_64_30$fuel», «$block_measure_x86_64_32$fuel», «$block_measure_x86_64_33$fuel», «$block_measure_x86_64_35$fuel», «$block_measure_x86_64_36$fuel», «$block_measure_x86_64_38$fuel», «$block_measure_x86_64_39$fuel», «$block_measure_x86_64_43$fuel», «$block_measure_x86_64_42$fuel», «$block_measure_x86_64_46$fuel», «$block_measure_x86_64_2$fuel», h, hr, h0, h1, h2, h3, hi,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, pure, bind]
  rfl

theorem x86_sub32 (k : Nat) (m : Measured) (i base : UInt64) (code : Array UInt64)
    (len imm : UInt64) (h : i < len) (hr : 4 ≤ len-i) (hw : 7 ≤ len-i)
    (h0 : byte code base len i = some 0x48)
    (h1 : byte code base len (i+1) = some 0x81)
    (h2 : byte code base len (i+2) = some 0xec)
    (hi : word32 code base len (i+3) = imm) (small : ¬ 2147483648 ≤ imm) :
    xLoop (k+37) m i base code len =
      xLoop k {m with sp_sub := sat32 m.sp_sub imm} (i+7) base code len := by
  simp only [xLoop, «$block_measure_x86_64_1$fuel», «$block_measure_x86_64_3$fuel», «$block_measure_x86_64_5$fuel», «$block_measure_x86_64_7$fuel», «$block_measure_x86_64_8$fuel», «$block_measure_x86_64_10$fuel», «$block_measure_x86_64_11$fuel», «$block_measure_x86_64_13$fuel», «$block_measure_x86_64_14$fuel», «$block_measure_x86_64_16$fuel», «$block_measure_x86_64_19$fuel», «$block_measure_x86_64_21$fuel», «$block_measure_x86_64_23$fuel», «$block_measure_x86_64_25$fuel», «$block_measure_x86_64_26$fuel», «$block_measure_x86_64_28$fuel», «$block_measure_x86_64_30$fuel», «$block_measure_x86_64_32$fuel», «$block_measure_x86_64_33$fuel», «$block_measure_x86_64_35$fuel», «$block_measure_x86_64_37$fuel», «$block_measure_x86_64_38$fuel», «$block_measure_x86_64_40$fuel», «$block_measure_x86_64_50$fuel», «$block_measure_x86_64_52$fuel», «$block_measure_x86_64_53$fuel», «$block_measure_x86_64_55$fuel», «$block_measure_x86_64_56$fuel», «$block_measure_x86_64_58$fuel», «$block_measure_x86_64_59$fuel», «$block_measure_x86_64_63$fuel», «$block_measure_x86_64_64$fuel», «$block_measure_x86_64_61$fuel», «$block_measure_x86_64_41$fuel», «$block_measure_x86_64_29$fuel», «$block_measure_x86_64_20$fuel», «$block_measure_x86_64_17$fuel», h, hr, hw, h0, h1, h2, hi, small,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, pure, bind]
  rfl

theorem x86_negative32 (k : Nat) (m : Measured) (i base : UInt64) (code : Array UInt64)
    (len imm : UInt64) (h : i < len) (hr : 4 ≤ len-i) (hw : 7 ≤ len-i)
    (h0 : byte code base len i = some 0x48)
    (h1 : byte code base len (i+1) = some 0x81)
    (h2 : byte code base len (i+2) = some 0xec)
    (hi : word32 code base len (i+3) = imm) (large : 2147483648 ≤ imm) :
    xLoop (k+32) m i base code len = some m := by
  simp only [xLoop, «$block_measure_x86_64_1$fuel», «$block_measure_x86_64_3$fuel», «$block_measure_x86_64_5$fuel», «$block_measure_x86_64_7$fuel», «$block_measure_x86_64_8$fuel», «$block_measure_x86_64_10$fuel», «$block_measure_x86_64_11$fuel», «$block_measure_x86_64_13$fuel», «$block_measure_x86_64_14$fuel», «$block_measure_x86_64_16$fuel», «$block_measure_x86_64_19$fuel», «$block_measure_x86_64_21$fuel», «$block_measure_x86_64_23$fuel», «$block_measure_x86_64_25$fuel», «$block_measure_x86_64_26$fuel», «$block_measure_x86_64_28$fuel», «$block_measure_x86_64_30$fuel», «$block_measure_x86_64_32$fuel», «$block_measure_x86_64_33$fuel», «$block_measure_x86_64_35$fuel», «$block_measure_x86_64_37$fuel», «$block_measure_x86_64_38$fuel», «$block_measure_x86_64_40$fuel», «$block_measure_x86_64_50$fuel», «$block_measure_x86_64_52$fuel», «$block_measure_x86_64_53$fuel», «$block_measure_x86_64_55$fuel», «$block_measure_x86_64_56$fuel», «$block_measure_x86_64_58$fuel», «$block_measure_x86_64_59$fuel», «$block_measure_x86_64_62$fuel», «$block_measure_x86_64_2$fuel», h, hr, hw, h0, h1, h2, hi, large,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, pure, bind]
  rfl

def measuredWords (m : Measured) : Array UInt64 :=
  #[m.call_push,m.frame_record,m.clobber,m.sp_sub]

def replayFuel : Nat := 3000

def observe (arm : Bool) (bs : Array UInt8) : Option (Array UInt64) := do
  let code ← «pack$fuel» (m := Option) replayFuel bs
  let m ← if arm then «measure_aarch64$fuel» (m := Option) replayFuel code 0 bs.size.toUInt64
    else «measure_x86_64$fuel» (m := Option) replayFuel code 0 bs.size.toUInt64
  pure (measuredWords m)

def xelf_leafObs := observe false #[0x48,0x83,0xec,0x28,0x31,0xc0]
theorem xelf_leaf_control : xelf_leafObs = some #[8,0,0,40] := by decide +kernel

def xelf_mainObs := observe false #[0x48,0x83,0xec,0x18,0xb8,0x01,0x00,0x00,0x00]
theorem xelf_main_control : xelf_mainObs = some #[8,0,0,24] := by decide +kernel

def xelf_stackObs := observe false #[0x48,0x81,0xec,0x68,0x04,0x00,0x00,0x48,0x89,0x9c,0x24,0x38,0x04,0x00,0x00,0x4c,0x89,0xa4,0x24,0x40,0x04,0x00,0x00,0x4c,0x89,0xac,0x24,0x48,0x04,0x00,0x00,0x4c,0x89,0xb4,0x24,0x50,0x04,0x00,0x00,0x4c,0x89,0xbc,0x24,0x58,0x04,0x00,0x00,0x48,0x8d,0x44,0x24,0x30]
theorem xelf_stack_control : xelf_stackObs = some #[8,0,0,1128] := by decide +kernel

def aelf_leafObs := observe true #[0xff,0x83,0x00,0xd1,0x02,0x00,0x80,0xd2]
theorem aelf_leaf_control : aelf_leafObs = some #[0,0,0,32] := by decide +kernel

def aelf_mainObs := observe true #[0xff,0x43,0x02,0xd1,0xfe,0x03,0x00,0xf9]
theorem aelf_main_control : aelf_mainObs = some #[0,0,0,144] := by decide +kernel

def aelf_stackObs := observe true #[0xff,0x03,0x13,0xd1,0xfe,0x8b,0x01,0xf9]
theorem aelf_stack_control : aelf_stackObs = some #[0,0,0,1216] := by decide +kernel

def x_frameObs := observe false #[0xf3,0x0f,0x1e,0xfa,0x55,0x48,0x89,0xe5,0x48,0x89,0x5c,0x24,0x08,0x48,0x83,0xec,0x20]
theorem x_frame_control : x_frameObs = some #[8,8,0,32] := by decide +kernel

def x_imm8_maxObs := observe false #[0x48,0x83,0xec,0x7f]
theorem x_imm8_max_control : x_imm8_maxObs = some #[8,0,0,127] := by decide +kernel

def x_imm8_negativeObs := observe false #[0x48,0x83,0xec,0x80]
theorem x_imm8_negative_control : x_imm8_negativeObs = some #[8,0,0,0] := by decide +kernel

def x_imm8_cutObs := observe false #[0x48,0x83,0xec]
theorem x_imm8_cut_control : x_imm8_cutObs = some #[8,0,0,0] := by decide +kernel

def x_imm32Obs := observe false #[0x48,0x81,0xec,0x00,0x10,0x00,0x00]
theorem x_imm32_control : x_imm32Obs = some #[8,0,0,4096] := by decide +kernel

def x_imm32_negativeObs := observe false #[0x48,0x81,0xec,0x00,0x00,0x00,0x80]
theorem x_imm32_negative_control : x_imm32_negativeObs = some #[8,0,0,0] := by decide +kernel

def x_imm32_cutObs := observe false #[0x48,0x81,0xec,0x00,0x10]
theorem x_imm32_cut_control : x_imm32_cutObs = some #[8,0,0,0] := by decide +kernel

def x_loop_probeObs := observe false #[0x49,0x89,0xe3,0x41,0xba,0x09,0x00,0x00,0x00,0x49,0x81,0xeb,0x00,0x10,0x00,0x00,0x49,0x89,0x03,0x49,0x83,0xea,0x01,0x75,0xf0,0x48,0x83,0xec,0x20]
theorem x_loop_probe_control : x_loop_probeObs = some #[8,0,0,32] := by decide +kernel

def x_probe_badObs := observe false #[0x49,0x89,0xe3,0x41,0xba,0x09,0x00,0x00,0x00,0x49,0x81,0xeb,0x00,0x10,0x00,0x00,0x49,0x89,0x03,0x49,0x83,0xea,0x01,0x75,0xf1,0x48,0x83,0xec,0x20]
theorem x_probe_bad_control : x_probe_badObs = some #[8,0,0,0] := by decide +kernel

def x_saturateObs := observe false #[0x48,0x81,0xec,0xff,0xff,0xff,0x7f,0x48,0x81,0xec,0xff,0xff,0xff,0x7f,0x48,0x83,0xec,0x7f]
theorem x_saturate_control : x_saturateObs = some #[8,0,0,4294967295] := by decide +kernel

def a_frameObs := observe true #[0xfd,0x7b,0xbf,0xa9,0xfd,0x03,0x00,0x91,0xf3,0x53,0xbf,0xa9,0xf3,0x0f,0x1f,0xf8,0xff,0x03,0x01,0xd1]
theorem a_frame_control : a_frameObs = some #[0,16,32,64] := by decide +kernel

def a_shiftObs := observe true #[0xff,0x07,0x40,0xd1]
theorem a_shift_control : a_shiftObs = some #[0,0,0,4096] := by decide +kernel

def a_x16Obs := observe true #[0x10,0x71,0x82,0xd2,0xff,0x63,0x30,0xcb]
theorem a_x16_control : a_x16Obs = some #[0,0,0,5000] := by decide +kernel

def a_x16_staleObs := observe true #[0x10,0x71,0x82,0xd2,0xff,0x63,0x30,0xcb,0xff,0x63,0x30,0xcb]
theorem a_x16_stale_control : a_x16_staleObs = some #[0,0,0,5000] := by decide +kernel

def a_x16_unknownObs := observe true #[0xff,0x63,0x30,0xcb]
theorem a_x16_unknown_control : a_x16_unknownObs = some #[0,0,0,0] := by decide +kernel

def a_x16_movk_unknownObs := observe true #[0x10,0x00,0xa0,0xf2,0xff,0x63,0x30,0xcb]
theorem a_x16_movk_unknown_control : a_x16_movk_unknownObs = some #[0,0,0,0] := by decide +kernel

def a_x16_movkObs := observe true #[0xb0,0x79,0x95,0xd2,0x10,0x00,0xa0,0xf2,0xff,0x63,0x30,0xcb]
theorem a_x16_movk_control : a_x16_movkObs = some #[0,0,0,43981] := by decide +kernel

def a_truncatedObs := observe true #[0xff,0x07,0x40]
theorem a_truncated_control : a_truncatedObs = some #[0,0,0,0] := by decide +kernel

def a_nonspObs := observe true #[0xf3,0x53,0xbf,0xa8,0xff,0x03,0x01,0xd1]
theorem a_nonsp_control : a_nonspObs = some #[0,0,0,0] := by decide +kernel

#print axioms byte_shape
#print axioms byte_outside
#print axioms sat32_nat
#print axioms arm_stop
#print axioms arm_record
#print axioms arm_x16_commit
#print axioms arm_x16_stale
#print axioms arm_x16_too_big
#print axioms arm_movz5000
#print axioms arm_records
#print axioms arm_all_records
#print axioms x86_sub8
#print axioms x86_negative8
#print axioms x86_sub32
#print axioms x86_negative32
#print axioms xelf_leaf_control
#print axioms xelf_main_control
#print axioms xelf_stack_control
#print axioms aelf_leaf_control
#print axioms aelf_main_control
#print axioms aelf_stack_control
#print axioms x_frame_control
#print axioms x_imm8_max_control
#print axioms x_imm8_negative_control
#print axioms x_imm8_cut_control
#print axioms x_imm32_control
#print axioms x_imm32_negative_control
#print axioms x_imm32_cut_control
#print axioms x_loop_probe_control
#print axioms x_probe_bad_control
#print axioms x_saturate_control
#print axioms a_frame_control
#print axioms a_shift_control
#print axioms a_x16_control
#print axioms a_x16_stale_control
#print axioms a_x16_unknown_control
#print axioms a_x16_movk_unknown_control
#print axioms a_x16_movk_control
#print axioms a_truncated_control
#print axioms a_nonsp_control
end PrologueMeasurementProof
