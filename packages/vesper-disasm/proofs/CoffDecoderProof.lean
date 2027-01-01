import CoffDecoderExtract

open Vesper
namespace CoffDecoderProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem aux_advance (n : Nat) (aux : UInt64) (rows : Array UInt64) (arch sectionCount sections table count size strings k : UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_coff_symbols_28$fuel» (m := Option) (n+2) aux rows arch sectionCount sections table count size strings k object selection =
      «$block_coff_symbols_15$fuel» (m := Option) n rows arch sectionCount sections table count size strings (k+(1+aux)) object selection := by
  rfl

theorem scan_begin (n : Nat) (aux number header : UInt64) (rows : Array UInt64)
    (arch sectionCount sections table count size strings k symbol raw rawSize value : UInt64)
    (object : Array UInt8) (selection : Symbols)
    (hraw : «read$fuel» (m := Option) (n+2) object (header+20) 4 = some raw)
    (hsize : «read$fuel» (m := Option) (n+2) object (header+16) 4 = some rawSize)
    (hvalue : «read$fuel» (m := Option) (n+2) object (symbol+8) 4 = some value) :
    «$block_coff_symbols_29$fuel» (m := Option) (n+3) aux number header rows arch sectionCount sections table count size strings k symbol object selection =
      «$block_coff_symbols_35$fuel» (m := Option) n 0 (if selection == Symbols.ObjectFunctions then count else 0)
        aux number raw value rawSize rows arch sectionCount sections table count size strings k symbol object selection := by
  cases selection <;>
    simp only [«$block_coff_symbols_29$fuel», «$block_coff_symbols_32$fuel», «$block_coff_symbols_33$fuel», «$block_coff_symbols_34$fuel», Nat.add_succ,Nat.add_zero,hraw,hsize,hvalue,option_bind_some] <;> rfl

theorem next_step (n : Nat) (j bound aux number raw value next : UInt64) (rows : Array UInt64) (arch sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) (otherValue otherSection : UInt64)
    (hv : «read$fuel» (m := Option) (n+7) object (table+j*18+8) 4 = some otherValue)
    (hs : «read$fuel» (m := Option) (n+7) object (table+j*18+12) 2 = some otherSection) :
    «$block_coff_symbols_36$fuel» (m := Option) (n+8) j bound aux number raw value next rows arch sectionCount sections table count size strings k symbol object selection =
      «$block_coff_symbols_35$fuel» (m := Option) n (j+1) bound aux number raw value
        (if (otherSection == number) && decide (otherValue > value) && decide (otherValue < next) then otherValue else next)
        rows arch sectionCount sections table count size strings k symbol object selection := by
  cases he : (otherSection == number) <;> by_cases h0 : otherValue > value <;> by_cases h1 : otherValue < next <;>
    simp only [«$block_coff_symbols_36$fuel», «$block_coff_symbols_38$fuel», «$block_coff_symbols_39$fuel», «$block_coff_symbols_40$fuel», «$block_coff_symbols_41$fuel», «$block_coff_symbols_42$fuel», «$block_coff_symbols_43$fuel», «$block_coff_symbols_44$fuel», «$block_coff_symbols_45$fuel», «$block_coff_symbols_46$fuel», «$block_coff_symbols_47$fuel», Nat.add_succ,Nat.add_zero,hv,hs,option_bind_some,he,h0,h1,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false]

theorem scan_done (n : Nat) (j bound aux number raw value next : UInt64) (rows : Array UInt64) (arch sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) (h : ¬ j < bound) :
    «$block_coff_symbols_35$fuel» (m := Option) (n+1) j bound aux number raw value next rows arch sectionCount sections table count size strings k symbol object selection =
      «$block_coff_symbols_37$fuel» (m := Option) n aux raw value next rows arch sectionCount sections table count size strings k symbol object selection := by
  simp only [«$block_coff_symbols_35$fuel», Nat.add_succ,Nat.add_zero,h,decide_false,Bool.false_eq_true,ite_false]

theorem range_gate (n : Nat) (aux raw value next : UInt64) (rows : Array UInt64) (arch sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_coff_symbols_37$fuel» (m := Option) (n+5) aux raw value next rows arch sectionCount sections table count size strings k symbol object selection =
      (if raw ≤ size ∧ value ≤ next ∧ next ≤ size-raw then
        «$block_coff_symbols_54$fuel» (m := Option) n aux raw value next rows arch sectionCount sections table count size strings k symbol object selection
       else «$block_coff_symbols_55$fuel» (m := Option) n aux rows arch sectionCount sections table count size strings k object selection) := by
  by_cases h0 : raw ≤ size <;> by_cases h1 : value ≤ next <;> by_cases h2 : next ≤ size-raw <;>
    simp only [«$block_coff_symbols_37$fuel», «$block_coff_symbols_48$fuel», «$block_coff_symbols_49$fuel», «$block_coff_symbols_50$fuel», «$block_coff_symbols_51$fuel», «$block_coff_symbols_52$fuel», «$block_coff_symbols_53$fuel», Nat.add_succ,Nat.add_zero,h0,h1,h2,decide_true,decide_false,
      Bool.false_eq_true,true_and,false_and,and_false,and_true,ite_true,ite_false]

theorem name_kind (n : Nat) (aux raw value next : UInt64) (rows : Array UInt64) (arch sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) (nameWord : UInt64)
    (h : «read$fuel» (m := Option) n object symbol 4 = some nameWord) :
    «$block_coff_symbols_54$fuel» (m := Option) (n+1) aux raw value next rows arch sectionCount sections table count size strings k symbol object selection =
      (if nameWord == 0 then
        «$block_coff_symbols_57$fuel» (m := Option) n aux rows arch (raw+value) (raw+next) sectionCount sections table count size strings k symbol object selection
       else «$block_coff_symbols_58$fuel» (m := Option) n aux rows arch (raw+value) (raw+next) sectionCount sections table count size strings k symbol object selection) := by
  simp only [«$block_coff_symbols_54$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some]

theorem long_offset (n : Nat) (aux : UInt64) (rows : Array UInt64) (arch start finish sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) (nameOff : UInt64)
    (h : «read$fuel» (m := Option) n object (symbol+4) 4 = some nameOff) :
    «$block_coff_symbols_57$fuel» (m := Option) (n+1) aux rows arch start finish sectionCount sections table count size strings k symbol object selection =
      (if span_in_bounds strings nameOff size then
        «$block_coff_symbols_60$fuel» (m := Option) n aux rows arch start finish nameOff sectionCount sections table count size strings k object selection
       else «$block_coff_symbols_61$fuel» (m := Option) n aux rows arch sectionCount sections table count size strings k object selection) := by
  simp only [«$block_coff_symbols_57$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some]

theorem short_limit (n : Nat) (aux : UInt64) (rows : Array UInt64) (arch start finish sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_coff_symbols_58$fuel» (m := Option) (n+2) aux rows arch start finish sectionCount sections table count size strings k symbol object selection =
      «$block_coff_symbols_77$fuel» (m := Option) n aux rows arch start finish sectionCount sections table count size strings k symbol object selection (if size-symbol < 8 then size else symbol+8) := by
  by_cases h : size-symbol < 8 <;>
    simp only [«$block_coff_symbols_58$fuel», «$block_coff_symbols_75$fuel», «$block_coff_symbols_76$fuel», Nat.add_succ,Nat.add_zero,h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]

theorem long_row (n : Nat) (aux : UInt64) (rows : Array UInt64)
    (arch start finish nameOff stop sectionCount sections table count size strings k : UInt64)
    (object : Array UInt8) (selection : Symbols)
    (h : «name_end$fuel» (m := Option) (n+7) object (strings+nameOff) size = some stop) :
    «$block_coff_symbols_60$fuel» (m := Option) (n+8) aux rows arch start finish nameOff sectionCount sections table count size strings k object selection =
      «$block_coff_symbols_74$fuel» (m := Option) n aux
        (if strings+nameOff ≤ stop ∧ stop ≤ size ∧ start ≤ finish ∧ finish ≤ size then
          (((((rows.push arch).push (strings+nameOff)).push stop).push start).push finish)
        else rows) arch sectionCount sections table count size strings k object selection := by
  by_cases h0 : strings+nameOff ≤ stop <;> by_cases h1 : stop ≤ size <;>
    by_cases h2 : start ≤ finish <;> by_cases h3 : finish ≤ size <;>
    simp only [«$block_coff_symbols_60$fuel», «$block_coff_symbols_63$fuel», «$block_coff_symbols_64$fuel», «$block_coff_symbols_65$fuel», «$block_coff_symbols_66$fuel», «$block_coff_symbols_67$fuel», «$block_coff_symbols_68$fuel», «$block_coff_symbols_69$fuel», «$block_coff_symbols_70$fuel», «$block_coff_symbols_71$fuel», «$block_coff_symbols_72$fuel», «$block_coff_symbols_73$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some,
      h0,h1,h2,h3,decide_true,decide_false,Bool.false_eq_true,true_and,false_and,and_true,and_false,ite_true,ite_false] <;> rfl

theorem short_row (n : Nat) (aux : UInt64) (rows : Array UInt64) (arch start finish sectionCount sections table count size strings k symbol : UInt64) (object : Array UInt8) (selection : Symbols) (limit stop : UInt64)
    (h : «name_end$fuel» (m := Option) (n+7) object symbol limit = some stop) :
    «$block_coff_symbols_77$fuel» (m := Option) (n+8) aux rows arch start finish sectionCount sections table count size strings k symbol object selection limit =
      «$block_coff_symbols_89$fuel» (m := Option) n aux
        (if symbol ≤ stop ∧ stop ≤ size ∧ start ≤ finish ∧ finish ≤ size then
          (((((rows.push arch).push symbol).push stop).push start).push finish)
        else rows) arch sectionCount sections table count size strings k object selection := by
  by_cases h0 : symbol ≤ stop <;> by_cases h1 : stop ≤ size <;>
    by_cases h2 : start ≤ finish <;> by_cases h3 : finish ≤ size <;>
    simp only [«$block_coff_symbols_77$fuel», «$block_coff_symbols_78$fuel», «$block_coff_symbols_79$fuel», «$block_coff_symbols_80$fuel», «$block_coff_symbols_81$fuel», «$block_coff_symbols_82$fuel», «$block_coff_symbols_83$fuel», «$block_coff_symbols_84$fuel», «$block_coff_symbols_85$fuel», «$block_coff_symbols_86$fuel», «$block_coff_symbols_87$fuel», «$block_coff_symbols_88$fuel», Nat.add_succ,Nat.add_zero,h,option_bind_some,
      h0,h1,h2,h3,decide_true,decide_false,Bool.false_eq_true,true_and,false_and,and_true,and_false,ite_true,ite_false] <;> rfl


#print axioms aux_advance
#print axioms scan_begin
#print axioms next_step
#print axioms scan_done
#print axioms range_gate
#print axioms name_kind
#print axioms long_offset
#print axioms short_limit
#print axioms long_row
#print axioms short_row
end CoffDecoderProof
