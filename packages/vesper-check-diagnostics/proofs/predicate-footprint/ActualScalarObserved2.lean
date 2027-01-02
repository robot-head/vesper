import ObservedOrdinaryMetadata2
import ActualScalarForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def scalarObserved2_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved2_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=64},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved2_0_value : Val := ⟨1,64,0⟩
theorem scalarObserved2_0_option :
    «option_payload$fuel» (m:=Option) 321 sourceAst2 (normalizedTy sourceAst2 0)=some none := rfl
theorem scalarObserved2_0_result :
    «result_type$fuel» (m:=Option) 315 sourceAst2 (normalizedTy sourceAst2 0)=some false := rfl
theorem scalarObserved2_0_fresh :
    «fresh_typed$fuel» (m:=Option) 323 sourceAst2 scalarObserved2_0_before 0 0 =
      some (scalarObserved2_0_value,scalarObserved2_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(64:UInt64).toNat) sourceAst2 scalarObserved2_0_before 0 0 = some (scalarObserved2_0_value,scalarObserved2_0_after)
  rw [ordinary_unsigned_forward 96 sourceAst2 scalarObserved2_0_before 0 0 64 rfl
      scalarObserved2_0_option rfl rfl scalarObserved2_0_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved2_0_realizes :
    ∃ s, RealizesOrdinary scalarObserved2_0_after s scalarObserved2_0_value ∧ StoredAligned scalarObserved2_0_after := by
  exact ordinary_actual_realization_bounded 323 sourceAst2 0 0 scalarObserved2_0_before scalarObserved2_0_value scalarObserved2_0_after
    domain2_0 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved2_0_fresh (by decide +kernel)
#print axioms scalarObserved2_0_option
#print axioms scalarObserved2_0_result
#print axioms scalarObserved2_0_fresh
#print axioms scalarObserved2_0_realizes

def scalarObserved2_1_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=64},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved2_1_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=128},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved2_1_value : Val := ⟨1,64,64⟩
theorem scalarObserved2_1_option :
    «option_payload$fuel» (m:=Option) 321 sourceAst2 (normalizedTy sourceAst2 6)=some none := rfl
theorem scalarObserved2_1_result :
    «result_type$fuel» (m:=Option) 315 sourceAst2 (normalizedTy sourceAst2 6)=some false := rfl
theorem scalarObserved2_1_fresh :
    «fresh_typed$fuel» (m:=Option) 323 sourceAst2 scalarObserved2_1_before 6 0 =
      some (scalarObserved2_1_value,scalarObserved2_1_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(64:UInt64).toNat) sourceAst2 scalarObserved2_1_before 6 0 = some (scalarObserved2_1_value,scalarObserved2_1_after)
  rw [ordinary_unsigned_forward 96 sourceAst2 scalarObserved2_1_before 6 0 64 rfl
      scalarObserved2_1_option rfl rfl scalarObserved2_1_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved2_1_realizes :
    ∃ s, RealizesOrdinary scalarObserved2_1_after s scalarObserved2_1_value ∧ StoredAligned scalarObserved2_1_after := by
  exact ordinary_actual_realization_bounded 323 sourceAst2 6 0 scalarObserved2_1_before scalarObserved2_1_value scalarObserved2_1_after
    domain2_6 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved2_1_fresh (by decide +kernel)
#print axioms scalarObserved2_1_option
#print axioms scalarObserved2_1_result
#print axioms scalarObserved2_1_fresh
#print axioms scalarObserved2_1_realizes

end Vesper
