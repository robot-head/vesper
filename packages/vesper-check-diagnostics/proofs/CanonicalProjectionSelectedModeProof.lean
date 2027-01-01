import OuterScan
import ModeAppend
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def firstModeModel (modes : ReadModes) (operands : UInt64) (i : Nat) : Nat → UInt64
  | 0 => absent
  | n+1 => match modes.reads[i]? with
    | some row => if row.operands == operands then row.first else firstModeModel modes operands (i+1) n
    | Option.none => firstModeModel modes operands (i+1) n

theorem first_mode_scan (modes : ReadModes) (operands : UInt64)
    (i n extra : Nat) (fit : i+n < 2^64) (bound : i+n ≤ modes.reads.size) :
    «$block_first_mode_1$fuel» (m := Option) (extra+7*n+2)
      i.toUInt64 (i+n).toUInt64 modes operands =
    some (firstModeModel modes operands i n) := by
  induction n generalizing i with
  | zero => simp [firstModeModel,absent,«$block_first_mode_1$fuel»,«$block_first_mode_3$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    have hb : i+1+n ≤ modes.reads.size := by omega
    have fEq : extra+7*(n+1)+2 = (extra+7*n+2)+7 := by omega
    rw [fEq,«$block_first_mode_1$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_first_mode_2$fuel»]
    dsimp only
    have iNat : i.toUInt64.toNat = i := by simp [Nat.mod_eq_of_lt hi]
    rw [iNat]
    have hrow : i < modes.reads.size := by omega
    simp only [Array.getElem?_eq_getElem hrow]
    rw [«$block_first_mode_5$fuel»]
    by_cases h : modes.reads[i].operands = operands
    · simp only [h,beq_self_eq_true,ite_true]
      rw [«$block_first_mode_7$fuel»]
      simp [firstModeModel,Array.getElem?_eq_getElem hrow,h]
    · simp only [show (modes.reads[i].operands == operands) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
      rw [«$block_first_mode_8$fuel»,«$block_first_mode_9$fuel»,«$block_first_mode_4$fuel»,«$block_first_mode_11$fuel»]
      change «$block_first_mode_1$fuel» (m := Option) (extra+7*n+2)
        (i.toUInt64+1) (i+(n+1)).toUInt64 modes operands = _
      rw [step,next,ih (i+1) hf hb]
      simp [firstModeModel,Array.getElem?_eq_getElem hrow,h]

theorem first_mode_at_fuel (modes : ReadModes) (operands : UInt64) (fuel : Nat)
    (fit : modes.reads.size < 2^64) (enough : 7*modes.reads.size+4 ≤ fuel) :
    «first_mode$fuel» (m := Option) fuel modes operands =
      some (firstModeModel modes operands 0 modes.reads.size) := by
  have eq : fuel = ((fuel-(7*modes.reads.size+4))+7*modes.reads.size+2)+2 := by omega
  rw [eq,«first_mode$fuel»,«$block_first_mode_0$fuel»]
  simpa using first_mode_scan modes operands 0 modes.reads.size
    (fuel-(7*modes.reads.size+4)) (by simpa using fit) (by simp)

theorem first_mode_model_absent (modes : ReadModes) (operands : UInt64) (i n : Nat)
    (valid : ∀ k ∈ List.range' i n, ∀ row, modes.reads[k]? = some row → row.first ≠ absent) :
    firstModeModel modes operands i n = absent ↔
      ∀ k ∈ List.range' i n, ∀ row, modes.reads[k]? = some row → row.operands ≠ operands := by
  induction n generalizing i with
  | zero => simp [firstModeModel]
  | succ n ih =>
    have hv : ∀ k ∈ List.range' (i+1) n, ∀ row, modes.reads[k]? = some row → row.first ≠ absent := by
      intro k hk row he
      exact valid k (by simp [List.range'_succ,hk]) row he
    cases h : modes.reads[i]? with
    | none => simp [firstModeModel,h,List.range'_succ,ih (i+1) hv]
    | some row =>
      have hn := valid i (by simp [List.range'_succ]) row h
      by_cases eq : row.operands = operands
      · simp [firstModeModel,h,eq,hn,List.range'_succ]
      · simp [firstModeModel,h,eq,List.range'_succ,ih (i+1) hv]

def selectedArgument (ck : Ck) (call : Ex) (index : UInt64) : Ex :=
  «Ck::ex» ck (actual_arg ck call index).expr

def selectedOperand (ck : Ck) (call : Ex) (index : UInt64) (l : L)
    (proj : Projections) (parameter : UInt64) : UInt64 :=
  let arg := selectedArgument ck call index
  readScan l.program proj parameter l.ctx.nmap arg.start arg.end 0 l.program.insts.size absent

def addSelected (modes : ReadModes) (proj : Projections) (parameter operand : UInt64) : ReadModes :=
  { reads := modes.reads.push ⟨operand,modes.passes.size.toUInt64⟩,
    passes := appendPasses proj parameter 0 (path_count proj parameter).toNat modes.passes }

theorem selected_mode_output (ck : Ck) (l : L) (proj : Projections) (parameter : UInt64)
    (oi ob ai ab id index : UInt64) (call : Ex) (modes : ReadModes) (tail : Nat)
    (fit : l.program.insts.size < 2^64)
    (readFit : modes.reads.size < 2^64)
    (enoughRead : readScanCost l.program proj parameter l.ctx.nmap
       (selectedArgument ck call index).start (selectedArgument ck call index).end 0 l.program.insts.size + 2 ≤
       tail+3*(path_count proj parameter).toNat+5)
    (enoughFirst : 7*modes.reads.size+4 ≤ tail+3*(path_count proj parameter).toNat+4)
    (enoughPaths : ∀ k ∈ List.range' 0 (path_count proj parameter).toNat,
      3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤
       tail+3*(path_count proj parameter).toNat+5 -
       (readScanCost l.program proj parameter l.ctx.nmap
        (selectedArgument ck call index).start (selectedArgument ck call index).end 0 l.program.insts.size+2)) :
    «$block_read_modes_43$fuel» (m := Option)
      (tail+3*(path_count proj parameter).toNat+6) oi ob ai ab modes proj id call index parameter
      (path_count proj parameter) ck l =
    if selectedOperand ck call index l proj parameter == absent ||
      firstModeModel modes (selectedOperand ck call index l proj parameter) 0 modes.reads.size != absent
    then some (Option.none,ck)
    else «$block_read_modes_54$fuel» (m := Option) tail oi ob ai ab
      (addSelected modes proj parameter (selectedOperand ck call index l proj parameter)) proj id call ck l := by
  let count := (path_count proj parameter).toNat
  let arg := selectedArgument ck call index
  let operand := selectedOperand ck call index l proj parameter
  let f := tail+3*count+5
  let rc := readScanCost l.program proj parameter l.ctx.nmap arg.start arg.end 0 l.program.insts.size
  have fe : f = ((f-(rc+2))+rc)+2 := by dsimp [f,rc,count,arg]; omega
  have read : «projected_read$fuel» (m := Option) f l.program l.ctx.nmap arg.start arg.end proj parameter = some operand := by
    rw [fe]
    exact projected_read_replay l.program proj parameter l.ctx.nmap arg.start arg.end (f-(rc+2)) fit enoughPaths
  rw [show tail+3*(path_count proj parameter).toNat+6 = f+1 from rfl,«$block_read_modes_43$fuel»]
  -- Actual read argument is the checker expression selected by actual_arg.
  simp only [show «Ck::ex» ck (actual_arg ck call index).expr = arg from rfl,read]
  change (if operand == (18446744073709551615 : UInt64) then _ else _) = (if operand == absent || firstModeModel modes operand 0 modes.reads.size != absent then some (Option.none,ck) else «$block_read_modes_54$fuel» (m := Option) tail oi ob ai ab (addSelected modes proj parameter operand) proj id call ck l)
  by_cases ha : operand = absent
  · simp only [ha,absent,beq_self_eq_true,ite_true,Bool.true_or]
    rw [«$block_read_modes_45$fuel»,«$block_read_modes_47$fuel»,«$block_read_modes_48$fuel»]
    rfl
  · simp only [show (operand == (18446744073709551615 : UInt64)) = false from beq_eq_false_iff_ne.mpr ha,
      Bool.false_eq_true,ite_false]
    rw [«$block_read_modes_46$fuel»]
    have first := first_mode_at_fuel modes operand (tail+3*count+4) readFit enoughFirst
    simp only [first]
    change «$block_read_modes_47$fuel» (m := Option) (tail+3*count+4) oi ob ai ab modes operand proj id call parameter (path_count proj parameter) ck l (firstModeModel modes operand 0 modes.reads.size != (18446744073709551615 : UInt64)) = _
    by_cases hd : firstModeModel modes operand 0 modes.reads.size = absent
    · simp only [hd,absent,bne_self_eq_false]
      rw [«$block_read_modes_47$fuel»,«$block_read_modes_49$fuel»]
      have cf : count.toUInt64 = path_count proj parameter := by
        apply UInt64.toNat_inj.mp; simp [count]
      have cnt : count < 2^64 := (path_count proj parameter).toNat_lt
      have fuelEq : tail+3*count+2 = 3*count+2+tail := by omega
      change «$block_read_modes_50$fuel» (m := Option) (tail+3*count+2)
        oi ob ai ab modes operand proj id call parameter (path_count proj parameter) ck l = _
      rw [fuelEq,← cf,append_selected_modes proj parameter count tail cnt]
      have ha' : selectedOperand ck call index l proj parameter ≠ (18446744073709551615 : UInt64) := ha
      simp [addSelected,count,operand,ha']
    · simp only [show (firstModeModel modes operand 0 modes.reads.size != (18446744073709551615 : UInt64)) = true from bne_iff_ne.mpr hd]
      rw [«$block_read_modes_47$fuel»,«$block_read_modes_48$fuel»]
      have hd' : firstModeModel modes (selectedOperand ck call index l proj parameter) 0 modes.reads.size ≠ (18446744073709551615 : UInt64) := hd
      simp [operand,hd',absent]

theorem selected_mode_order (modes : ReadModes) (proj : Projections) (parameter operand : UInt64) :
    (addSelected modes proj parameter operand).passes.toList =
    modes.passes.toList ++
      (List.range' 0 (path_count proj parameter).toNat).map (fun j => path_pass proj parameter j.toUInt64) := by
  exact append_passes_order proj parameter 0 (path_count proj parameter).toNat modes.passes

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.first_mode_scan
#print axioms Vesper.CanonicalProjection.first_mode_at_fuel
#print axioms Vesper.CanonicalProjection.first_mode_model_absent
#print axioms Vesper.CanonicalProjection.selected_mode_output
#print axioms Vesper.CanonicalProjection.selected_mode_order
