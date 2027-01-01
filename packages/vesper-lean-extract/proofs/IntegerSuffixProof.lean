import IntegerSuffixExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def packStep (src : Array UInt8) (pos i : UInt64) (acc : UInt64) : UInt64 :=
  acc ||| shl (UInt64.ofInt (Int.ofNat (byte src (add pos i)).toNat)) (narrow (shl i 3))

def packRun (src : Array UInt8) (pos : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n+1, i, acc => packRun src pos n (i+1) (packStep src pos i acc)

theorem slow_loop (n extra : Nat) (i bound acc pos : UInt64) (src : Array UInt8)
    (hr : i.toNat+n=bound.toNat) :
    «$block_word_slow_1$fuel» (m := Option) (extra+2+3*n) i bound acc pos src =
      some (packRun src pos n i acc) := by
  induction n generalizing i acc with
  | zero =>
    have h : ¬i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_word_slow_1$fuel»,h,«$block_word_slow_3$fuel»,packRun]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+2+3*(n+1) = (extra+2+3*n)+3 by omega]
    simp [«$block_word_slow_1$fuel»,h,«$block_word_slow_2$fuel»,«$block_word_slow_4$fuel»,
      ih (i+1) _ hi,packRun,packStep]

theorem slow_entry (fuel : Nat) (src : Array UInt8) (pos len : UInt64)
    (hf : 4+3*len.toNat ≤ fuel) :
    «word_slow$fuel» (m := Option) fuel src pos len = some (packRun src pos len.toNat 0 0) := by
  let extra := fuel-(4+3*len.toNat)
  rw [show fuel = (extra+2+3*len.toNat)+2 by dsimp [extra]; omega]
  simp only [«word_slow$fuel»,«$block_word_slow_0$fuel»]
  exact slow_loop len.toNat extra 0 len 0 pos src (by simp)

def wordModel (src : Array UInt8) (pos len : UInt64) : UInt64 :=
  if pos.toNat+8 ≤ src.size then
    (ByteArray.mk (src.extract pos.toNat (pos.toNat+8))).toUInt64LE! &&&
      (shl 1 (narrow (shl len 3))-1)
  else packRun src pos len.toNat 0 0

theorem word_entry (fuel : Nat) (src : Array UInt8) (pos len : UInt64)
    (hl : len < 8) (hf : 9+3*len.toNat ≤ fuel) :
    «word_at$fuel» (m := Option) fuel src pos len = some (wordModel src pos len) := by
  let extra := fuel-(9+3*len.toNat)
  have h : ¬8 ≤ len := UInt64.not_le.mpr hl
  rw [show fuel = (extra+3*len.toNat)+9 by dsimp [extra]; omega]
  simp only [«word_at$fuel»,«$block_word_at_0$fuel»,ge_iff_le,h,decide_false,Bool.false_eq_true,ite_false,
    «$block_word_at_2$fuel»,«$block_word_at_3$fuel»,wordModel]
  by_cases hb : pos.toNat+8 ≤ src.size
  · simp only [hb,decide_true,ite_true,«$block_word_at_9$fuel»,«$block_word_at_8$fuel»]
    rfl
  · simp only [hb,decide_false,Bool.false_eq_true,ite_false,«$block_word_at_10$fuel»]
    rw [slow_entry ((extra+3*len.toNat)+4) src pos len (by omega)]
    simp [Bind.bind,Option.bind,«$block_word_at_8$fuel»]

#print axioms slow_loop
#print axioms slow_entry
#print axioms word_entry
def packed2 (a b : UInt8) : UInt64 := a.toUInt64 ||| (b.toUInt64 <<< 8)
def packed3 (a b c : UInt8) : UInt64 := packed2 a b ||| (c.toUInt64 <<< 16)
def packed4 (a b c d : UInt8) : UInt64 := packed3 a b c ||| (d.toUInt64 <<< 24)
def packed8 (a b c d e f g h : UInt8) : UInt64 :=
  (h.toUInt64 <<< 56) ||| (g.toUInt64 <<< 48) ||| (f.toUInt64 <<< 40) |||
    (e.toUInt64 <<< 32) ||| (d.toUInt64 <<< 24) ||| (c.toUInt64 <<< 16) ||| (b.toUInt64 <<< 8) ||| a.toUInt64

theorem byte_widen (b : UInt8) : UInt64.ofInt (Int.ofNat b.toNat) = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hb := b.toNat_lt
  change ((Int.ofNat b.toNat % 18446744073709551616).toNat) % 18446744073709551616 = b.toNat
  have hm : Int.ofNat b.toNat % (18446744073709551616 : Int) = Int.ofNat b.toNat :=
    Int.emod_eq_of_lt (Int.natCast_nonneg b.toNat) (Int.ofNat_lt.mpr (show b.toNat < 18446744073709551616 by omega))
  rw [hm]; change b.toNat % 18446744073709551616 = b.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem byte_read (src : Array UInt8) (i : UInt64) :
    byte src i = src[i.toNat]?.getD 0 := by
  cases h : src[i.toNat]? <;> simp [byte,«$block_byte_0»,h,«$block_byte_3»]

theorem shift_step0 (x : UInt64) : shl x (narrow (shl 0 3)) = x := by
  have h : narrow (shl 0 3) = 0 := by decide
  rw [h]
  change x <<< UInt64.ofInt (Int.ofNat (0 : UInt32).toNat % 64) = x
  rw [show UInt64.ofInt (Int.ofNat (0 : UInt32).toNat % 64) = 0 by decide, UInt64.shiftLeft_zero]
theorem shift_step1 (x : UInt64) : shl x (narrow (shl 1 3)) = x <<< 8 := by
  rfl
theorem shift_step2 (x : UInt64) : shl x (narrow (shl 2 3)) = x <<< 16 := by
  rfl
theorem shift_step3 (x : UInt64) : shl x (narrow (shl 3 3)) = x <<< 24 := by
  rfl
theorem add_exact (a b : UInt64) : add a b = a+b := rfl

theorem pack2_exact (src : Array UInt8) (pos : UInt64) :
    packRun src pos 2 0 0 = packed2 (byte src pos) (byte src (pos+1)) := by
  simp only [packRun,packStep,byte_widen,packed2]
  simp [add_exact,shift_step0,shift_step1]

theorem pack3_exact (src : Array UInt8) (pos : UInt64) :
    packRun src pos 3 0 0 = packed3 (byte src pos) (byte src (pos+1)) (byte src (pos+2)) := by
  simp only [packRun,packStep,byte_widen,packed2,packed3]
  simp [add_exact,shift_step0,shift_step1,shift_step2]

theorem pack4_exact (src : Array UInt8) (pos : UInt64) :
    packRun src pos 4 0 0 = packed4 (byte src pos) (byte src (pos+1)) (byte src (pos+2)) (byte src (pos+3)) := by
  simp only [packRun,packStep,byte_widen,packed2,packed3,packed4]
  simp [add_exact,shift_step0,shift_step1,shift_step2,shift_step3]

theorem mask2 (a b c d e f g h : UInt8) :
    packed8 a b c d e f g h &&& 65535 = packed2 a b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (65535 : UInt64).toBitVec.getLsbD i = decide (i < 16) := by
    have all : ∀ j : Fin 64, (65535 : UInt64).toBitVec.getLsbD j.val = decide (j.val < 16) := by decide +kernel
    exact all ⟨i,hi⟩
  simp only [packed8,packed2,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or, hm]
  simp only [show (56 : UInt64).toBitVec % 64 = 56 by decide, show (48 : UInt64).toBitVec % 64 = 48 by decide,
    show (40 : UInt64).toBitVec % 64 = 40 by decide, show (32 : UInt64).toBitVec % 64 = 32 by decide,
    show (24 : UInt64).toBitVec % 64 = 24 by decide, show (16 : UInt64).toBitVec % 64 = 16 by decide,
    show (8 : UInt64).toBitVec % 64 = 8 by decide,UInt8.toBitVec_toUInt64]
  simp [hi]
  by_cases h16 : i < 16
  · simp [h16,show i<24 by omega,show i<32 by omega,show i<40 by omega,show i<48 by omega,show i<56 by omega, Bool.or_comm]
  · simp [h16,BitVec.getLsbD_of_ge a.toBitVec i (by omega),BitVec.getLsbD_of_ge b.toBitVec (i-8) (by omega)]

theorem mask3 (a b c d e f g h : UInt8) :
    packed8 a b c d e f g h &&& 16777215 = packed3 a b c := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (16777215 : UInt64).toBitVec.getLsbD i = decide (i < 24) := by
    have all : ∀ j : Fin 64, (16777215 : UInt64).toBitVec.getLsbD j.val = decide (j.val < 24) := by decide +kernel
    exact all ⟨i,hi⟩
  simp only [packed8,packed3,packed2,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or, hm]
  simp only [show (56 : UInt64).toBitVec % 64 = 56 by decide, show (48 : UInt64).toBitVec % 64 = 48 by decide,
    show (40 : UInt64).toBitVec % 64 = 40 by decide, show (32 : UInt64).toBitVec % 64 = 32 by decide,
    show (24 : UInt64).toBitVec % 64 = 24 by decide, show (16 : UInt64).toBitVec % 64 = 16 by decide,
    show (8 : UInt64).toBitVec % 64 = 8 by decide,UInt8.toBitVec_toUInt64]
  simp [hi]
  by_cases h24 : i < 24
  · simp [h24,show i<32 by omega,show i<40 by omega,show i<48 by omega,show i<56 by omega, Bool.or_comm,Bool.or_assoc]
  · simp [h24,BitVec.getLsbD_of_ge a.toBitVec i (by omega),BitVec.getLsbD_of_ge b.toBitVec (i-8) (by omega),BitVec.getLsbD_of_ge c.toBitVec (i-16) (by omega)]

theorem mask4 (a b c d e f g h : UInt8) :
    packed8 a b c d e f g h &&& 4294967295 = packed4 a b c d := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (4294967295 : UInt64).toBitVec.getLsbD i = decide (i < 32) := by
    have all : ∀ j : Fin 64, (4294967295 : UInt64).toBitVec.getLsbD j.val = decide (j.val < 32) := by decide +kernel
    exact all ⟨i,hi⟩
  simp only [packed8,packed4,packed3,packed2,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or, hm]
  simp only [show (56 : UInt64).toBitVec % 64 = 56 by decide, show (48 : UInt64).toBitVec % 64 = 48 by decide,
    show (40 : UInt64).toBitVec % 64 = 40 by decide, show (32 : UInt64).toBitVec % 64 = 32 by decide,
    show (24 : UInt64).toBitVec % 64 = 24 by decide, show (16 : UInt64).toBitVec % 64 = 16 by decide,
    show (8 : UInt64).toBitVec % 64 = 8 by decide,UInt8.toBitVec_toUInt64]
  simp [hi]
  by_cases h32 : i < 32
  · simp [h32,show i<40 by omega,show i<48 by omega,show i<56 by omega, Bool.or_comm,Bool.or_assoc]
  · simp [h32,BitVec.getLsbD_of_ge a.toBitVec i (by omega),BitVec.getLsbD_of_ge b.toBitVec (i-8) (by omega),BitVec.getLsbD_of_ge c.toBitVec (i-16) (by omega),BitVec.getLsbD_of_ge d.toBitVec (i-24) (by omega)]
#print axioms byte_widen
#print axioms byte_read
#print axioms pack2_exact
#print axioms pack3_exact
#print axioms pack4_exact
#print axioms mask2
#print axioms mask3
#print axioms mask4

theorem fast_byte (src : Array UInt8) (pos : UInt64) (i : Nat)
    (hf : pos.toNat+8 ≤ src.size) (hs : pos.toNat+8 < 18446744073709551616)
    (hi : i<8) :
    (ByteArray.mk (src.extract pos.toNat (pos.toNat+8))).get! i =
      byte src (pos+UInt64.ofNat i) := by
  have hlen : (src.extract pos.toNat (pos.toNat+8)).size = 8 := by simp [Array.size_extract, Nat.min_eq_left hf]
  have hn : (pos+UInt64.ofNat i).toNat = pos.toNat+i := by
    rw [UInt64.toNat_add]
    have h : (UInt64.ofNat i).toNat = i := by change i % 18446744073709551616 = i; exact Nat.mod_eq_of_lt (by omega)
    rw [h,Nat.mod_eq_of_lt (by omega)]
  simp only [ByteArray.get!,byte_read,hn,Array.getElem?_eq_getElem (by omega : pos.toNat+i < src.size),Option.getD_some]
  rw [getElem!_pos (src.extract pos.toNat (pos.toNat+8)) i (by omega),Array.getElem_extract]

theorem fast_pack (src : Array UInt8) (pos : UInt64)
    (hf : pos.toNat+8 ≤ src.size) (hs : pos.toNat+8 < 18446744073709551616) :
    (ByteArray.mk (src.extract pos.toNat (pos.toNat+8))).toUInt64LE! =
      packed8 (byte src pos) (byte src (pos+1)) (byte src (pos+2)) (byte src (pos+3))
        (byte src (pos+4)) (byte src (pos+5)) (byte src (pos+6)) (byte src (pos+7)) := by
  have hlen : (src.extract pos.toNat (pos.toNat+8)).size = 8 := by simp [Array.size_extract, Nat.min_eq_left hf]
  unfold ByteArray.toUInt64LE!
  have hb : (ByteArray.mk (src.extract pos.toNat (pos.toNat+8))).size = 8 := hlen
  simp only [hb,beq_self_eq_true,ite_true,packed8]
  rw [fast_byte src pos 0 hf hs (by decide),fast_byte src pos 1 hf hs (by decide),
      fast_byte src pos 2 hf hs (by decide),fast_byte src pos 3 hf hs (by decide),
      fast_byte src pos 4 hf hs (by decide),fast_byte src pos 5 hf hs (by decide),
      fast_byte src pos 6 hf hs (by decide),fast_byte src pos 7 hf hs (by decide)]
  simp

theorem word2 (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+8 < 18446744073709551616) (hf : 15 ≤ fuel) :
    «word_at$fuel» (m := Option) fuel src pos 2 = some (packed2 (byte src pos) (byte src (pos+1))) := by
  rw [word_entry fuel src pos 2 (by decide) (by exact hf)]
  unfold wordModel
  by_cases h : pos.toNat+8 ≤ src.size
  · rw [ite_eq_left h,fast_pack src pos h hs]
    rw [show shl 1 (narrow (shl 2 3))-1 = 65535 by decide,mask2]
  · simp [h,pack2_exact]

theorem word3 (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+8 < 18446744073709551616) (hf : 18 ≤ fuel) :
    «word_at$fuel» (m := Option) fuel src pos 3 = some (packed3 (byte src pos) (byte src (pos+1)) (byte src (pos+2))) := by
  rw [word_entry fuel src pos 3 (by decide) (by exact hf)]
  unfold wordModel
  by_cases h : pos.toNat+8 ≤ src.size
  · rw [ite_eq_left h,fast_pack src pos h hs]
    rw [show shl 1 (narrow (shl 3 3))-1 = 16777215 by decide,mask3]
  · simp [h,pack3_exact]

theorem word4 (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+8 < 18446744073709551616) (hf : 21 ≤ fuel) :
    «word_at$fuel» (m := Option) fuel src pos 4 = some (packed4 (byte src pos) (byte src (pos+1)) (byte src (pos+2)) (byte src (pos+3))) := by
  rw [word_entry fuel src pos 4 (by decide) (by exact hf)]
  unfold wordModel
  by_cases h : pos.toNat+8 ≤ src.size
  · rw [ite_eq_left h,fast_pack src pos h hs]
    rw [show shl 1 (narrow (shl 4 3))-1 = 4294967295 by decide,mask4]
  · simp [h,pack4_exact]

#print axioms fast_byte
#print axioms fast_pack
#print axioms word2
#print axioms word3
#print axioms word4

def suffixLen (src : Array UInt8) (pos : UInt64) : UInt64 :=
  if byte src pos != 105 && byte src pos != 117 then 0
  else if byte src (pos+1) == 56 then 2
  else if (byte src (pos+1) == 54 && byte src (pos+2) == 52) ||
          (byte src (pos+1) == 51 && byte src (pos+2) == 50) ||
          (byte src (pos+1) == 49 && byte src (pos+2) == 54) then 3
  else if byte src (pos+1) == 49 && byte src (pos+2) == 50 && byte src (pos+3) == 56 then 4
  else if byte src (pos+1) == 115 && byte src (pos+2) == 105 &&
          byte src (pos+3) == 122 && byte src (pos+4) == 101 then 5
  else 0

-- Equality to packed constants is resolved by extracting the individual byte
-- lanes, using only bit-vector theorem lemmas and finite constant checks.
theorem packed2_eq (a b x y : UInt8) :
    packed2 a b = packed2 x y ↔ a=x ∧ b=y := by
  constructor
  · intro h
    have hh := congrArg UInt64.toBitVec h
    simp only [packed2,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt8.toBitVec_toUInt64,
      show (8:UInt64).toBitVec % 64 = 8 by decide] at hh
    constructor
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun z : BitVec 64 => z.getLsbD i) hh
      simpa [BitVec.getLsbD_or,hi,show i<64 by omega] using hbit
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun z : BitVec 64 => z.getLsbD (i+8)) hh
      simpa [BitVec.getLsbD_or,show i+8<64 by omega,show ¬i+8<8 by omega,
        BitVec.getLsbD_of_ge a.toBitVec (i+8) (by omega),BitVec.getLsbD_of_ge x.toBitVec (i+8) (by omega)] using hbit
  · rintro ⟨rfl,rfl⟩; rfl

theorem suffix_end_packed (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+9 < 18446744073709551616) (hf : 64 ≤ fuel) :
    «integer_suffix_end$fuel» (m := Option) fuel src pos =
      some (pos + if byte src pos != 105 && byte src pos != 117 then 0
        else if byte src (pos+1) == 56 then 2
        else if packed2 (byte src (pos+1)) (byte src (pos+1+1)) == 13366 ||
          packed2 (byte src (pos+1)) (byte src (pos+1+1)) == 12851 ||
          packed2 (byte src (pos+1)) (byte src (pos+1+1)) == 13873 then 3
        else if packed3 (byte src (pos+1)) (byte src (pos+1+1)) (byte src (pos+1+2)) == 3682865 then 4
        else if packed4 (byte src (pos+1)) (byte src (pos+1+1)) (byte src (pos+1+2)) (byte src (pos+1+3)) == 1702521203 then 5
        else 0) := by
  let extra := fuel-64
  rw [show fuel = extra+64 by dsimp [extra]; omega]
  have hn : (pos+1).toNat+8 < 18446744073709551616 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [«integer_suffix_end$fuel»,«$block_integer_suffix_end_0$fuel»,«$block_integer_suffix_end_1$fuel»,«$block_integer_suffix_end_2$fuel»,
    «$block_integer_suffix_end_3$fuel»,«$block_integer_suffix_end_4$fuel»,«$block_integer_suffix_end_5$fuel»,«$block_integer_suffix_end_6$fuel»,
    «$block_integer_suffix_end_8$fuel»,«$block_integer_suffix_end_9$fuel»,«$block_integer_suffix_end_10$fuel»,
    «$block_integer_suffix_end_12$fuel»,«$block_integer_suffix_end_13$fuel»,«$block_integer_suffix_end_14$fuel»,
    «$block_integer_suffix_end_15$fuel»,«$block_integer_suffix_end_16$fuel»,«$block_integer_suffix_end_17$fuel»,
    «$block_integer_suffix_end_18$fuel»,«$block_integer_suffix_end_19$fuel»,«$block_integer_suffix_end_20$fuel»,
    «$block_integer_suffix_end_22$fuel»,«$block_integer_suffix_end_23$fuel»,«$block_integer_suffix_end_24$fuel»,
    «$block_integer_suffix_end_26$fuel»,«$block_integer_suffix_end_27$fuel»,«$block_integer_suffix_end_28$fuel»,
    inc,add_exact,«$block_inc_0»]
  simp [Bind.bind,Option.bind,word2 (extra+56) src (pos+1) hn (by omega),
    word3 (extra+50) src (pos+1) hn (by omega),word4 (extra+48) src (pos+1) hn (by omega)]
  by_cases h1 : byte src pos = 105 <;> by_cases h2 : byte src pos = 117 <;> simp [h1,h2]
  all_goals
    by_cases h3 : byte src (pos+1) = 56 <;> simp [h3]
  all_goals
    by_cases h4 : packed2 (byte src (pos+1)) (byte src (pos+1+1)) = 13366 <;> simp [h4]
  all_goals
    by_cases h5 : packed2 (byte src (pos+1)) (byte src (pos+1+1)) = 12851 <;> simp [h5]
  all_goals
    by_cases h6 : packed2 (byte src (pos+1)) (byte src (pos+1+1)) = 13873 <;> simp [h6]
  all_goals
    by_cases h7 : packed3 (byte src (pos+1)) (byte src (pos+1+1)) (byte src (pos+1+2)) = 3682865 <;> simp [h7]
  all_goals
    by_cases h8 : packed4 (byte src (pos+1)) (byte src (pos+1+1)) (byte src (pos+1+2)) (byte src (pos+1+3)) = 1702521203 <;> simp [h8]

#print axioms packed2_eq
#print axioms suffix_end_packed

theorem packed3_eq (a b c x y z : UInt8) :
    packed3 a b c = packed3 x y z ↔ a=x ∧ b=y ∧ c=z := by
  constructor
  · intro h
    have hh := congrArg UInt64.toBitVec h
    simp only [packed2,packed3,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt8.toBitVec_toUInt64,
      show (8:UInt64).toBitVec % 64 = 8 by decide,show (16:UInt64).toBitVec % 64 = 16 by decide] at hh
    have h0 : a = x := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+0)) hh
      simpa [BitVec.getLsbD_or,show j<64 by omega,hj,show j<16 by omega] using hbit
    have h1 : b = y := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+8)) hh
      simpa [BitVec.getLsbD_or,show j+8<64 by omega,show ¬j+8<8 by omega,show j+8<16 by omega,BitVec.getLsbD_of_ge a.toBitVec (j+8) (by omega),BitVec.getLsbD_of_ge x.toBitVec (j+8) (by omega)] using hbit
    have h2 : c = z := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+16)) hh
      simpa [BitVec.getLsbD_or,show j+16<64 by omega,show ¬j+16<8 by omega,show ¬j+16<16 by omega,BitVec.getLsbD_of_ge a.toBitVec (j+16) (by omega),BitVec.getLsbD_of_ge x.toBitVec (j+16) (by omega),BitVec.getLsbD_of_ge b.toBitVec (j+16-8) (by omega),BitVec.getLsbD_of_ge y.toBitVec (j+16-8) (by omega)] using hbit
    exact ⟨h0,h1,h2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem packed4_eq (a b c d x y z v : UInt8) :
    packed4 a b c d = packed4 x y z v ↔ a=x ∧ b=y ∧ c=z ∧ d=v := by
  constructor
  · intro h
    have hh := congrArg UInt64.toBitVec h
    simp only [packed2,packed3,packed4,UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt8.toBitVec_toUInt64,
      show (8:UInt64).toBitVec % 64 = 8 by decide,show (16:UInt64).toBitVec % 64 = 16 by decide,show (24:UInt64).toBitVec % 64 = 24 by decide] at hh
    have h0 : a = x := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+0)) hh
      simpa [BitVec.getLsbD_or,show j<64 by omega,hj,show j<16 by omega,show j<24 by omega] using hbit
    have h1 : b = y := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+8)) hh
      simpa [BitVec.getLsbD_or,show j+8<64 by omega,show ¬j+8<8 by omega,show j+8<16 by omega,show j+8<24 by omega,BitVec.getLsbD_of_ge a.toBitVec (j+8) (by omega),BitVec.getLsbD_of_ge x.toBitVec (j+8) (by omega)] using hbit
    have h2 : c = z := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+16)) hh
      simpa [BitVec.getLsbD_or,show j+16<64 by omega,show ¬j+16<8 by omega,show ¬j+16<16 by omega,show j+16<24 by omega,BitVec.getLsbD_of_ge a.toBitVec (j+16) (by omega),BitVec.getLsbD_of_ge x.toBitVec (j+16) (by omega),BitVec.getLsbD_of_ge b.toBitVec (j+16-8) (by omega),BitVec.getLsbD_of_ge y.toBitVec (j+16-8) (by omega)] using hbit
    have h3 : d = v := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun q : BitVec 64 => q.getLsbD (j+24)) hh
      simpa [BitVec.getLsbD_or,show j+24<64 by omega,show ¬j+24<8 by omega,show ¬j+24<16 by omega,show ¬j+24<24 by omega,BitVec.getLsbD_of_ge a.toBitVec (j+24) (by omega),BitVec.getLsbD_of_ge x.toBitVec (j+24) (by omega),BitVec.getLsbD_of_ge b.toBitVec (j+24-8) (by omega),BitVec.getLsbD_of_ge y.toBitVec (j+24-8) (by omega),BitVec.getLsbD_of_ge c.toBitVec (j+24-16) (by omega),BitVec.getLsbD_of_ge z.toBitVec (j+24-16) (by omega)] using hbit
    exact ⟨h0,h1,h2,h3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

theorem suffix_end_exact (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+9 < 18446744073709551616) (hf : 64 ≤ fuel) :
    «integer_suffix_end$fuel» (m := Option) fuel src pos = some (pos+suffixLen src pos) := by
  rw [suffix_end_packed fuel src pos hs hf]
  have h64 : packed2 54 52 = 13366 := by decide
  have h32 : packed2 51 50 = 12851 := by decide
  have h16 : packed2 49 54 = 13873 := by decide
  have h128 : packed3 49 50 56 = 3682865 := by decide
  have hsize : packed4 115 105 122 101 = 1702521203 := by decide
  simp [suffixLen,← h64,← h32,← h16,← h128,← hsize,packed2_eq,packed3_eq,packed4_eq,
    Bool.and_eq_true,Bool.or_eq_true,and_assoc,UInt64.add_assoc]

#print axioms packed3_eq
#print axioms packed4_eq
#print axioms suffix_end_exact

def firstSuffix (src : Array UInt8) (last : UInt64) : Nat → UInt64 → UInt64
  | 0, _ => last
  | n+1, i => if i+suffixLen src i = last then i else firstSuffix src last n (i+1)

theorem suffix_start_loop (n extra : Nat) (i last : UInt64) (src : Array UInt8)
    (hr : i.toNat+n=last.toNat) (hs : last.toNat+9 < 18446744073709551616) :
    «$block_integer_suffix_start_4$fuel» (m := Option) (extra+66+5*n) i last last src =
      some (firstSuffix src last n i) := by
  induction n generalizing i with
  | zero =>
    have h : ¬i < last := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_integer_suffix_start_4$fuel»,h,«$block_integer_suffix_start_6$fuel»,firstSuffix]
  | succ n ih =>
    have h : i < last := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n=last.toNat := by
      rw [UInt64.toNat_add]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show extra+66+5*(n+1) = (extra+66+5*n)+5 by omega]
    simp only [«$block_integer_suffix_start_4$fuel»,h,decide_true,ite_true,«$block_integer_suffix_start_5$fuel»,firstSuffix]
    rw [suffix_end_exact (extra+66+5*n+3) src i (by omega) (by omega)]
    simp only [Bind.bind,Option.bind]
    by_cases he : i+suffixLen src i = last
    · simp [he,«$block_integer_suffix_start_7$fuel»]
    · simp [he,«$block_integer_suffix_start_8$fuel»,«$block_integer_suffix_start_9$fuel»,«$block_integer_suffix_start_11$fuel»,ih (i+1) hi]

def suffixWindow (start last : UInt64) : UInt64 :=
  if last < start+5 then start else last-5

theorem suffix_start_entry (extra : Nat) (src : Array UInt8) (start last : UInt64)
    (hs : last.toNat+9 < 18446744073709551616) (hstart : start ≤ last) :
    «integer_suffix_start$fuel» (m := Option)
      (extra+70+5*(last.toNat-(suffixWindow start last).toNat)) src start last =
      some (firstSuffix src last (last.toNat-(suffixWindow start last).toNat) (suffixWindow start last)) := by
  have hb : start.toNat ≤ last.toNat := UInt64.le_iff_toNat_le.mp hstart
  have ha : (start+5).toNat = start.toNat+5 := by
    rw [UInt64.toNat_add]; change (start.toNat+5) % 18446744073709551616 = start.toNat+5
    exact Nat.mod_eq_of_lt (by omega)
  rw [show extra+70+5*(last.toNat-(suffixWindow start last).toNat) =
    (extra+66+5*(last.toNat-(suffixWindow start last).toNat))+4 by omega]
  simp only [«integer_suffix_start$fuel»,«$block_integer_suffix_start_0$fuel»,add_exact,suffixWindow]
  by_cases h : last < start+5
  · simp only [h,decide_true,ite_true,«$block_integer_suffix_start_1$fuel»,«$block_integer_suffix_start_3$fuel»]
    exact suffix_start_loop (last.toNat-start.toNat) extra start last src (by omega) hs
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,«$block_integer_suffix_start_2$fuel»,«$block_integer_suffix_start_3$fuel»]
    have hlast : 5 ≤ last.toNat := by rw [UInt64.lt_iff_toNat_lt,ha] at h; omega
    have hd : (last-5).toNat=last.toNat-5 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (5:UInt64).toNat ≤ last.toNat from hlast))]; rfl
    exact suffix_start_loop (last.toNat-(last-5).toNat) extra (last-5) last src (by omega) hs

theorem first_suffix_minimum (src : Array UInt8) (last i : UInt64) (n : Nat)
    (hr : i.toNat+n=last.toNat) :
    let r := firstSuffix src last n i
    i.toNat ≤ r.toNat ∧ r.toNat ≤ last.toNat ∧
      (r ≠ last → r+suffixLen src r = last) ∧
      ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < r.toNat → j+suffixLen src j ≠ last := by
  induction n generalizing i with
  | zero =>
    have he : i.toNat = last.toNat := by omega
    simp [firstSuffix,he]; intro j hj hj'; omega
  | succ n ih =>
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      have hb := last.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [firstSuffix]
    by_cases h : i+suffixLen src i=last
    · simp [h]
      refine ⟨by omega, ?_⟩
      intro j hj hj'; omega
    · simp only [h,ite_false]
      obtain ⟨h1,h2,h3,h4⟩ := ih (i+1) (by omega)
      refine ⟨by omega,h2,h3,?_⟩
      intro j hj hj'
      by_cases he : j=i
      · simpa [he] using h
      · apply h4 j
        · have hne : j.toNat ≠ i.toNat := fun h' => he (UInt64.toNat_inj.mp h')
          omega
        · exact hj'

#print axioms suffix_start_loop
#print axioms suffix_start_entry
#print axioms first_suffix_minimum

def suffixWidth (src : Array UInt8) (pos : UInt64) : UInt64 :=
  if byte src (pos+1) == 56 then 8
  else if byte src (pos+1) == 49 && byte src (pos+2) == 54 then 16
  else if byte src (pos+1) == 51 && byte src (pos+2) == 50 then 32
  else if byte src (pos+1) == 49 && byte src (pos+2) == 50 && byte src (pos+3) == 56 then 128
  else 64

theorem kind_bits_exact (src : Array UInt8) (pos last : UInt64) :
    integer_kind_bits src pos last =
      if last-pos = 2 then 8
      else if last-pos = 3 then
        if byte src (pos+1) = 49 then 16 else if byte src (pos+1) = 51 then 32 else 64
      else if last-pos = 4 then 128 else 64 := by
  simp [integer_kind_bits,inc,«$block_integer_kind_bits_1»,«$block_integer_kind_bits_7»,«$block_integer_kind_bits_10»,
    «$block_integer_kind_bits_11»,«$block_integer_kind_bits_13»,«$block_integer_kind_bits_14»]
  by_cases h2 : last-pos=2 <;> simp [h2]
  by_cases h3 : last-pos=3 <;> simp [h3]
  · by_cases h1 : byte src (pos+1)=49 <;> by_cases h5 : byte src (pos+1)=51 <;> simp [h1,h5]
  · by_cases h4 : last-pos=4 <;> simp [h4]

theorem suffix_kind (src : Array UInt8) (pos : UInt64) (h : suffixLen src pos ≠ 0) :
    (byte src pos = 105 ∨ byte src pos = 117) ∧
      integer_kind_bits src pos (pos+suffixLen src pos) = suffixWidth src pos := by
  rw [kind_bits_exact]
  rw [UInt64.add_comm pos (suffixLen src pos),UInt64.add_sub_cancel]
  by_cases h1 : byte src pos = 105 <;> by_cases h2 : byte src pos = 117 <;>
    simp [suffixLen,suffixWidth,h1,h2] at h ⊢
  all_goals
    by_cases he : byte src (pos+1) = 56 <;> simp [he] at h ⊢
  all_goals
    by_cases h6 : byte src (pos+1) = 54 <;> by_cases h3 : byte src (pos+1) = 51 <;>
      by_cases hOne : byte src (pos+1) = 49 <;> simp_all
  all_goals
    by_cases h4 : byte src (pos+2) = 52 <;> by_cases h0 : byte src (pos+2) = 50 <;>
      by_cases hSix : byte src (pos+2) = 54 <;> simp_all
  all_goals
    by_cases h128 : byte src (pos+3) = 56 <;> simp_all
  all_goals
    by_cases hSize : byte src (pos+1) = 115 ∧ byte src (pos+2) = 105 ∧
      byte src (pos+3) = 122 ∧ byte src (pos+4) = 101 <;> simp_all

theorem suffix_width_choices (src : Array UInt8) (pos : UInt64) :
    suffixWidth src pos = 8 ∨ suffixWidth src pos = 16 ∨ suffixWidth src pos = 32 ∨
      suffixWidth src pos = 64 ∨ suffixWidth src pos = 128 := by
  unfold suffixWidth
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem suffix_window_bound (start last : UInt64)
    (hs : last.toNat+9 < 18446744073709551616) (hstart : start ≤ last) :
    (suffixWindow start last).toNat ≤ last.toNat ∧
      start.toNat ≤ (suffixWindow start last).toNat ∧
      last.toNat-(suffixWindow start last).toNat ≤ 5 := by
  have hb : start.toNat ≤ last.toNat := UInt64.le_iff_toNat_le.mp hstart
  have ha : (start+5).toNat = start.toNat+5 := by
    rw [UInt64.toNat_add]; change (start.toNat+5) % 18446744073709551616 = start.toNat+5
    exact Nat.mod_eq_of_lt (by omega)
  unfold suffixWindow
  by_cases h : last < start+5
  · have hn := UInt64.lt_iff_toNat_lt.mp h
    rw [ha] at hn
    simp [h]; omega
  · have hlast : 5 ≤ last.toNat := by rw [UInt64.lt_iff_toNat_lt,ha] at h; omega
    have hnat : ¬last.toNat < start.toNat+5 := by simpa only [UInt64.lt_iff_toNat_lt,ha] using h
    have hd : (last-5).toNat = last.toNat-5 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (5:UInt64).toNat ≤ last.toNat from hlast))]; rfl
    simp only [h,ite_false,hd]; omega

theorem suffix_chain (extra : Nat) (src : Array UInt8) (start last : UInt64)
    (hs : last.toNat+9 < 18446744073709551616) (hstart : start ≤ last) :
    ∃ found : UInt64,
      «integer_suffix_start$fuel» (m := Option)
        (extra+70+5*(last.toNat-(suffixWindow start last).toNat)) src start last = some found ∧
      start.toNat ≤ found.toNat ∧ found.toNat ≤ last.toNat ∧
      (∀ j : UInt64, (suffixWindow start last).toNat ≤ j.toNat → j.toNat < found.toNat → j+suffixLen src j ≠ last) ∧
      (found ≠ last → found+suffixLen src found=last ∧
        (byte src found = 105 ∨ byte src found = 117) ∧
        integer_kind_bits src found last = suffixWidth src found) := by
  obtain ⟨hw,hws,_⟩ := suffix_window_bound start last hs hstart
  let n := last.toNat-(suffixWindow start last).toNat
  let found := firstSuffix src last n (suffixWindow start last)
  obtain ⟨h1,h2,h3,h4⟩ := first_suffix_minimum src last (suffixWindow start last) n (by dsimp [n]; omega)
  refine ⟨found, suffix_start_entry extra src start last hs hstart, by dsimp [found]; omega,h2,h4,?_⟩
  intro he
  have he' := h3 he
  change found+suffixLen src found=last at he'
  have hn : suffixLen src found ≠ 0 := by
    intro hz
    apply he
    simpa [hz] using he'
  obtain ⟨hp,hkind⟩ := suffix_kind src found hn
  exact ⟨he',hp,by rw [← he']; exact hkind⟩

#print axioms kind_bits_exact
#print axioms suffix_kind
#print axioms suffix_width_choices
#print axioms suffix_window_bound
#print axioms suffix_chain

theorem float_suffix_exact (fuel : Nat) (src : Array UInt8) (pos : UInt64)
    (hs : pos.toNat+8 < 18446744073709551616) (hf : 19 ≤ fuel) :
    «float_suffix_end$fuel» (m := Option) fuel src pos =
      some (if (byte src pos = 102 ∧ byte src (pos+1) = 51 ∧ byte src (pos+2) = 50) ∨
          (byte src pos = 102 ∧ byte src (pos+1) = 54 ∧ byte src (pos+2) = 52) then pos+3 else pos) := by
  let extra := fuel-19
  rw [show fuel = (extra+18)+1 by dsimp [extra]; omega]
  simp only [«float_suffix_end$fuel»]
  rw [word3 (extra+18) src pos hs (by omega)]
  have h32 : packed3 102 51 50 = 3289958 := by decide
  have h64 : packed3 102 54 52 = 3421798 := by decide
  simp [Bind.bind,Option.bind,← h32,← h64,packed3_eq,add_exact]
  split <;> simp_all

#print axioms float_suffix_exact

def obs (src : Array UInt8) (start last : UInt64) : Option (UInt64 × UInt64 × Bool) := do
  let pos ← «integer_suffix_start$fuel» (m := Option) 180 src start last
  pure (pos, integer_kind_bits src pos last, byte src pos == 105)

theorem unsigned8 : obs #[50,53,53,117,56] 0 5 = some (3,8,false) := by decide
theorem signed8 : obs #[49,50,56,105,56] 0 5 = some (3,8,true) := by decide
theorem unsigned16 : obs #[49,117,49,54] 0 4 = some (1,16,false) := by decide
theorem signed32 : obs #[49,105,51,50] 0 4 = some (1,32,true) := by decide
theorem unsigned64 : obs #[49,117,54,52] 0 4 = some (1,64,false) := by decide
theorem signed128 : obs #[49,105,49,50,56] 0 5 = some (1,128,true) := by decide
theorem unsigned_size : obs #[49,117,115,105,122,101] 0 6 = some (1,64,false) := by decide
theorem signed_size : obs #[49,105,115,105,122,101] 0 6 = some (1,64,true) := by decide
theorem hex_suffix : obs #[48,120,102,102,117,56] 0 6 = some (4,8,false) := by decide
theorem long_token : obs #[49,50,51,52,53,54,55,56,57,105,49,54] 0 12 = some (9,16,true) := by decide
theorem invalid_suffix : obs #[49,117,51,51] 0 4 = some (4,64,false) := by decide
theorem fast_suffix : «integer_suffix_end$fuel» (m := Option) 100 #[117,49,50,56,77,78,79,80,81,82] 0 = some 4 := by decide
theorem float32 : «float_suffix_end$fuel» (m := Option) 100 #[49,102,51,50] 1 = some 4 := by decide
theorem float64 : «float_suffix_end$fuel» (m := Option) 100 #[49,102,54,52] 1 = some 4 := by decide
theorem float_not_int : «integer_suffix_end$fuel» (m := Option) 100 #[49,102,51,50] 1 = some 1 := by decide
#print axioms unsigned8
#print axioms signed8
#print axioms unsigned16
#print axioms signed32
#print axioms unsigned64
#print axioms signed128
#print axioms unsigned_size
#print axioms signed_size
#print axioms hex_suffix
#print axioms long_token
#print axioms invalid_suffix
#print axioms fast_suffix
#print axioms float32
#print axioms float64
#print axioms float_not_int

end Vesper

