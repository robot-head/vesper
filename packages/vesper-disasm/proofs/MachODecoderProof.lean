import MachODecoderExtract
open Vesper
namespace MachODecoderProof
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem compaction_finish (n : Nat) (rows : Array UInt64) (len : UInt64) (object : Array UInt8) :
    «$block_macho_symbols_119$fuel» (m := Option) (n+1) rows len object =
      some (rows.extract 0 len.toNat) := by rfl

theorem compaction_step (n : Nat) (i bound sections len : UInt64) (rows : Array UInt64)
    (object : Array UInt8) :
    «$block_macho_symbols_118$fuel» (m := Option) (n+2) i bound rows sections len object =
      «$block_macho_symbols_117$fuel» (m := Option) n (i+1) bound
        (rows.setIfInBounds i.toNat («Option::unwrap_or» rows[(sections+i).toNat]? 0)) sections len object := by rfl

theorem section_scan_begin (n : Nat) (i bound arch table count strings command size commandSize secCount : UInt64)
    (rows : Array UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_macho_symbols_34$fuel» (m := Option) (n+1) i bound rows arch table count strings command size commandSize object selection secCount =
      «$block_macho_symbols_35$fuel» (m := Option) n 0 secCount i bound rows arch table count strings command size commandSize object selection := by rfl

theorem section_scan_cap (n : Nat) (k cap i bound arch table count strings command size commandSize : UInt64)
    (rows : Array UInt64) (object : Array UInt8) (selection : Symbols)
    (h : rows.size.toUInt64 ≥ 255) :
    «$block_macho_symbols_36$fuel» (m := Option) (n+1) k cap i bound rows arch table count strings command size commandSize object selection =
      «$block_macho_symbols_38$fuel» (m := Option) n i bound rows arch table count strings command size commandSize object selection := by
  simp only [«$block_macho_symbols_36$fuel», Nat.add_succ, Nat.add_zero, h, decide_true, ite_true]

theorem section_scan_append (n : Nat) (k cap i bound arch table count strings command size commandSize : UInt64)
    (rows : Array UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_macho_symbols_40$fuel» (m := Option) (n+2) k cap i bound k rows arch table count strings command size commandSize object selection =
      «$block_macho_symbols_35$fuel» (m := Option) n (k+1) cap i bound
        (rows.push ((command+72)+(k*80))) arch table count strings command size commandSize object selection := by rfl

theorem scan_min_step (n : Nat) (i bound j scan sections symbol number header address value arch next table other count strings size : UInt64)
    (rows : Array UInt64) (object : Array UInt8) (selection : Symbols) :
    «$block_macho_symbols_87$fuel» (m := Option) (n+5) i bound j scan rows sections symbol number header address value arch next table other count strings size object selection =
      «$block_macho_symbols_81$fuel» (m := Option) n i bound (j+1) scan rows sections symbol number header address value arch
        (if other < next then other else next) table count strings size object selection := by
  by_cases h : other < next <;>
    simp only [«$block_macho_symbols_87$fuel», «$block_macho_symbols_89$fuel», «$block_macho_symbols_90$fuel», «$block_macho_symbols_91$fuel», «$block_macho_symbols_92$fuel», «$block_macho_symbols_93$fuel», Nat.add_succ, Nat.add_zero, h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]

#print axioms compaction_finish
#print axioms compaction_step
#print axioms section_scan_begin
#print axioms section_scan_cap
#print axioms section_scan_append
#print axioms scan_min_step
end MachODecoderProof
