import ElfDecoderExtract
open Vesper
namespace ElfDecoderProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def replayFuel : Nat := 800

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem read_empty (n : Nat) (bytes : Array UInt8) (pos : UInt64) :
    «read$fuel» (m := Option) (n+5) bytes pos 0 = some 0 := by
  rfl

theorem read_done (n : Nat) (value k pos : UInt64) (bytes : Array UInt8) (h : ¬ 0 < k) :
    «$block_read_1$fuel» (m := Option) (n+3) value k pos bytes = some value := by
  simp only [«$block_read_1$fuel», «$block_read_4$fuel», «$block_read_2$fuel», Nat.add_succ,Nat.add_zero,h,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem read_step (n : Nat) (value k pos : UInt64) (bytes : Array UInt8) (h : 0 < k) :
    «$block_read_1$fuel» (m := Option) (n+3) value k pos bytes =
    «$block_read_1$fuel» (m := Option) n
      ((value <<< (8 : UInt64)) ||| UInt64.ofInt (Int.ofNat («Option::unwrap_or» bytes[(pos+(k-1)).toNat]? (0:UInt8)).toNat))
      (k-1) pos bytes := by
  simp only [«$block_read_1$fuel», «$block_read_3$fuel», «$block_read_5$fuel», Nat.add_succ,Nat.add_zero,h,decide_true,ite_true]
  rfl

theorem name_limit (n : Nat) (bytes : Array UInt8) (pos limit : UInt64) (h : ¬ pos < limit) :
    «$block_name_end_1$fuel» (m := Option) (n+5) pos bytes limit = some pos := by
  simp only [«$block_name_end_1$fuel», «$block_name_end_4$fuel», «$block_name_end_5$fuel», «$block_name_end_7$fuel», «$block_name_end_2$fuel», Nat.add_succ,Nat.add_zero,h,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem name_byte (n : Nat) (bytes : Array UInt8) (pos limit : UInt64) (h : pos < limit) :
    «$block_name_end_1$fuel» (m := Option) (n+5) pos bytes limit =
    (if («Option::unwrap_or» bytes[pos.toNat]? (0:UInt8) != 0) then
      «$block_name_end_1$fuel» (m := Option) n (pos+1) bytes limit else some pos) := by
  cases hb : («Option::unwrap_or» bytes[pos.toNat]? (0:UInt8) != 0) <;>
    simp only [«$block_name_end_1$fuel», «$block_name_end_3$fuel», «$block_name_end_5$fuel», «$block_name_end_6$fuel», «$block_name_end_7$fuel», «$block_name_end_8$fuel», «$block_name_end_2$fuel», Nat.add_succ,Nat.add_zero,h,decide_true,ite_true,hb,Bool.false_eq_true,ite_false] <;> rfl

theorem value_branch (n : Nat) (k kbound s sbound table stride strings stringSize : UInt64) (rows : Array UInt64) (stringEnd : UInt64) (symbol home homeSize value : UInt64) (arch sections size entry count : UInt64) (object : Array UInt8) (selection : Symbols)
    (h : «read$fuel» (m := Option) (n+1) object (symbol+8) 8 = some value) :
    «$block_elf_symbols_75$fuel» (m := Option) (n+2) k kbound s sbound table stride strings stringSize rows stringEnd symbol home homeSize arch sections size entry count object selection =
      (if value > homeSize then «$block_elf_symbols_97$fuel» (m := Option) n k kbound s sbound table stride strings stringSize rows stringEnd arch sections size entry count object selection
      else «$block_elf_symbols_79$fuel» (m := Option) n k kbound s sbound table stride strings stringSize rows stringEnd symbol home homeSize value arch sections size entry count object selection) := by
  by_cases hv : value > homeSize <;>
    simp only [«$block_elf_symbols_75$fuel», «$block_elf_symbols_77$fuel», «$block_elf_symbols_78$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some,hv,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem actual_end (n : Nat) (k kbound s sbound table stride strings stringSize : UInt64) (rows : Array UInt64) (stringEnd : UInt64) (symbol home homeSize value symSize : UInt64) (arch sections size entry count : UInt64) (object : Array UInt8) (selection : Symbols)
    (h : «read$fuel» (m := Option) (n+3) object (symbol+16) 8 = some symSize) :
    «$block_elf_symbols_79$fuel» (m := Option) (n+4) k kbound s sbound table stride strings stringSize rows stringEnd symbol home homeSize value arch sections size entry count object selection =
      «$block_elf_symbols_86$fuel» (m := Option) n k kbound s sbound table stride strings stringSize rows stringEnd symbol (home+value) arch sections size entry count object selection
        (if (symSize == 0) || decide (symSize > homeSize-value) then home+homeSize else home+value+symSize) := by
  cases hz : (symSize == 0) <;> by_cases hr : symSize > homeSize-value <;>
    simp only [«$block_elf_symbols_79$fuel», «$block_elf_symbols_81$fuel», «$block_elf_symbols_82$fuel», «$block_elf_symbols_83$fuel», «$block_elf_symbols_84$fuel», «$block_elf_symbols_85$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some,hz,hr,decide_true,decide_false,Bool.false_eq_true,Bool.true_or,Bool.false_or,ite_true,ite_false] <;> rfl

theorem actual_row_admission (n : Nat) (k kbound s sbound table stride strings stringSize : UInt64) (rows : Array UInt64) (stringEnd : UInt64) (symbol start finish nameOff : UInt64) (arch sections size entry count : UInt64) (object : Array UInt8) (selection : Symbols)
    (h : «read$fuel» (m := Option) (n+5) object (symbol+0) 4 = some nameOff) :
    «$block_elf_symbols_86$fuel» (m := Option) (n+6) k kbound s sbound table stride strings stringSize rows stringEnd symbol start arch sections size entry count object selection finish =
      (if start > finish ∨ finish > size ∨ nameOff ≥ stringSize then
        «$block_elf_symbols_97$fuel» (m := Option) n k kbound s sbound table stride strings stringSize rows stringEnd arch sections size entry count object selection
      else «$block_elf_symbols_95$fuel» (m := Option) n k kbound s sbound table stride strings stringSize rows stringEnd start finish nameOff arch sections size entry count object selection) := by
  by_cases h0 : start > finish <;> by_cases h1 : finish > size <;> by_cases h2 : nameOff ≥ stringSize <;>
    simp only [«$block_elf_symbols_86$fuel», «$block_elf_symbols_87$fuel», «$block_elf_symbols_88$fuel», «$block_elf_symbols_89$fuel», «$block_elf_symbols_90$fuel», «$block_elf_symbols_91$fuel», «$block_elf_symbols_92$fuel», «$block_elf_symbols_93$fuel», «$block_elf_symbols_94$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some,h0,h1,h2,decide_true,decide_false,Bool.false_eq_true,true_or,false_or,ite_true,ite_false] <;> rfl

theorem actual_row_append (n : Nat) (k kbound s sbound table stride strings stringSize : UInt64) (rows : Array UInt64) (stringEnd : UInt64) (start finish nameOff nameStop : UInt64) (arch sections size entry count : UInt64) (object : Array UInt8) (selection : Symbols)
    (h : «name_end$fuel» (m := Option) n object (strings+nameOff) stringEnd = some nameStop) :
    «$block_elf_symbols_95$fuel» (m := Option) (n+1) k kbound s sbound table stride strings stringSize rows stringEnd start finish nameOff arch sections size entry count object selection =
      «$block_elf_symbols_97$fuel» (m := Option) n k kbound s sbound table stride strings stringSize
        (((((rows.push arch).push (strings+nameOff)).push nameStop).push start).push finish) stringEnd arch sections size entry count object selection := by
  simp only [«$block_elf_symbols_95$fuel», Nat.add_succ,Nat.add_zero,h]
  rfl

theorem header_case_0 : «header_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel

#print axioms read_empty
#print axioms read_done
#print axioms read_step
#print axioms name_limit
#print axioms name_byte
#print axioms value_branch
#print axioms actual_end
#print axioms actual_row_admission
#print axioms actual_row_append
#print axioms header_case_0
end ElfDecoderProof
