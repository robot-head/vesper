import Classify
import ProjectedAt
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

theorem projected_read_unique_exact (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop : UInt64) (extra : Nat)
    (fit : p.insts.size < 2^64)
    (enough : ∀ k ∈ List.range' 0 (path_count proj parameter).toNat,
      3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤ extra)
    (validOffset : ∀ k ∈ List.range' 0 p.insts.size,
      («Program::inst» p k.toUInt64).a ≠ absent) :
    «projected_read$fuel» (m := Option)
      ((extra+readScanCost p proj parameter nmap start stop 0 p.insts.size)+2)
      p nmap start stop proj parameter =
    some (match matchingRows p start stop 0 p.insts.size with
      | [k] => if candidateGood p proj parameter («Program::inst» p k.toUInt64) nmap
        then («Program::inst» p k.toUInt64).a else absent
      | _ => absent) := by
  rw [projected_read_replay p proj parameter nmap start stop extra fit enough,
    read_scan_unique p proj parameter nmap start stop 0 p.insts.size validOffset]
  rfl

theorem selected_mode_count (modes : ReadModes) (proj : Projections) (parameter operand : UInt64) :
    (addSelected modes proj parameter operand).reads.toList =
      modes.reads.toList ++ [⟨operand,modes.passes.size.toUInt64⟩] ∧
    (addSelected modes proj parameter operand).passes.size =
      modes.passes.size + (path_count proj parameter).toNat := by
  constructor
  · simp [addSelected]
  · have h := congrArg List.length (selected_mode_order modes proj parameter operand)
    simpa using h

theorem selected_mixed_mode_composed (ck : Ck) (l : L) (proj : Projections) (parameter : UInt64)
    (oi ob ai ab id index : UInt64) (call : Ex) (modes : ReadModes) (tail : Nat)
    (mixed : classifyModes proj parameter 0 (path_count proj parameter).toNat false false = some (true,true))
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
    «$block_read_modes_25$fuel» (m := Option)
      (((tail+3*(path_count proj parameter).toNat+6)+4)+
        classifyCost proj parameter 0 (path_count proj parameter).toNat+1)
      oi ob ai ab modes proj id call index parameter ck l =
    if selectedOperand ck call index l proj parameter == absent ||
      firstModeModel modes (selectedOperand ck call index l proj parameter) 0 modes.reads.size != absent
    then some (Option.none,ck)
    else «$block_read_modes_54$fuel» (m := Option) tail oi ob ai ab
      (addSelected modes proj parameter (selectedOperand ck call index l proj parameter)) proj id call ck l := by
  rw [classify_modes_start proj parameter oi ob ai ab id index modes call ck l
      (tail+3*(path_count proj parameter).toNat+6), mixed]
  exact selected_mode_output ck l proj parameter oi ob ai ab id index call modes tail fit readFit enoughRead enoughFirst enoughPaths

theorem selected_argument_mixed_composed (ck : Ck) (l : L) (proj : Projections) (parameter : UInt64)
    (oi ob ai ab id : UInt64) (call : Ex) (modes : ReadModes) (tail : Nat)
    (selected : «argument_projection$fuel» (m := Option)
      ((((tail+3*(path_count proj parameter).toNat+6)+4)+
        classifyCost proj parameter 0 (path_count proj parameter).toNat+1)+1)
      ck proj (n32 id) ai = some parameter)
    (present : parameter ≠ absent)
    (mixed : classifyModes proj parameter 0 (path_count proj parameter).toNat false false = some (true,true))
    (fit : l.program.insts.size < 2^64)
    (readFit : modes.reads.size < 2^64)
    (enoughRead : readScanCost l.program proj parameter l.ctx.nmap
       (selectedArgument ck call ai).start (selectedArgument ck call ai).end 0 l.program.insts.size + 2 ≤
       tail+3*(path_count proj parameter).toNat+5)
    (enoughFirst : 7*modes.reads.size+4 ≤ tail+3*(path_count proj parameter).toNat+4)
    (enoughPaths : ∀ k ∈ List.range' 0 (path_count proj parameter).toNat,
      3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤
       tail+3*(path_count proj parameter).toNat+5 -
       (readScanCost l.program proj parameter l.ctx.nmap
        (selectedArgument ck call ai).start (selectedArgument ck call ai).end 0 l.program.insts.size+2)) :
    «$block_read_modes_21$fuel» (m := Option)
      ((((tail+3*(path_count proj parameter).toNat+6)+4)+
        classifyCost proj parameter 0 (path_count proj parameter).toNat+1)+2)
      oi ob ai ab modes proj id call ck l =
    if selectedOperand ck call ai l proj parameter == absent ||
      firstModeModel modes (selectedOperand ck call ai l proj parameter) 0 modes.reads.size != absent
    then some (Option.none,ck)
    else «$block_read_modes_54$fuel» (m := Option) tail oi ob ai ab
      (addSelected modes proj parameter (selectedOperand ck call ai l proj parameter)) proj id call ck l := by
  rw [argument_projection_continuation proj oi ob ai ab id modes call ck l
     (((tail+3*(path_count proj parameter).toNat+6)+4)+
        classifyCost proj parameter 0 (path_count proj parameter).toNat+1) parameter selected]
  simp only [show (parameter == absent) = false from beq_eq_false_iff_ne.mpr present,Bool.false_eq_true,ite_false]
  exact selected_mixed_mode_composed ck l proj parameter oi ob ai ab id ai call modes tail mixed fit readFit enoughRead enoughFirst enoughPaths

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.projected_read_unique_exact
#print axioms Vesper.CanonicalProjection.selected_mode_count
#print axioms Vesper.CanonicalProjection.selected_mixed_mode_composed
#print axioms Vesper.CanonicalProjection.selected_argument_mixed_composed
