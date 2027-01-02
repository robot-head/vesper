import ObservedOrdinaryMetadata11
import ActualScalarForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def scalarObserved11_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved11_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved11_0_value : Val := ⟨1,8,0⟩
theorem scalarObserved11_0_option :
    «option_payload$fuel» (m:=Option) 153 sourceAst11 (normalizedTy sourceAst11 2)=some none := rfl
theorem scalarObserved11_0_result :
    «result_type$fuel» (m:=Option) 147 sourceAst11 (normalizedTy sourceAst11 2)=some false := rfl
theorem scalarObserved11_0_fresh :
    «fresh_typed$fuel» (m:=Option) 155 sourceAst11 scalarObserved11_0_before 2 0 =
      some (scalarObserved11_0_value,scalarObserved11_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(8:UInt64).toNat) sourceAst11 scalarObserved11_0_before 2 0 = some (scalarObserved11_0_value,scalarObserved11_0_after)
  rw [ordinary_unsigned_forward 96 sourceAst11 scalarObserved11_0_before 2 0 8 rfl
      scalarObserved11_0_option rfl rfl scalarObserved11_0_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved11_0_realizes :
    ∃ s, RealizesOrdinary scalarObserved11_0_after s scalarObserved11_0_value ∧ StoredAligned scalarObserved11_0_after := by
  exact ordinary_actual_realization_bounded 155 sourceAst11 2 0 scalarObserved11_0_before scalarObserved11_0_value scalarObserved11_0_after
    domain11_2 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved11_0_fresh (by decide +kernel)
#print axioms scalarObserved11_0_option
#print axioms scalarObserved11_0_result
#print axioms scalarObserved11_0_fresh
#print axioms scalarObserved11_0_realizes

def scalarObserved11_1_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved11_1_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=16},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved11_1_value : Val := ⟨1,8,8⟩
theorem scalarObserved11_1_option :
    «option_payload$fuel» (m:=Option) 153 sourceAst11 (normalizedTy sourceAst11 8)=some none := rfl
theorem scalarObserved11_1_result :
    «result_type$fuel» (m:=Option) 147 sourceAst11 (normalizedTy sourceAst11 8)=some false := rfl
theorem scalarObserved11_1_fresh :
    «fresh_typed$fuel» (m:=Option) 155 sourceAst11 scalarObserved11_1_before 8 0 =
      some (scalarObserved11_1_value,scalarObserved11_1_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(8:UInt64).toNat) sourceAst11 scalarObserved11_1_before 8 0 = some (scalarObserved11_1_value,scalarObserved11_1_after)
  rw [ordinary_unsigned_forward 96 sourceAst11 scalarObserved11_1_before 8 0 8 rfl
      scalarObserved11_1_option rfl rfl scalarObserved11_1_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved11_1_realizes :
    ∃ s, RealizesOrdinary scalarObserved11_1_after s scalarObserved11_1_value ∧ StoredAligned scalarObserved11_1_after := by
  exact ordinary_actual_realization_bounded 155 sourceAst11 8 0 scalarObserved11_1_before scalarObserved11_1_value scalarObserved11_1_after
    domain11_8 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved11_1_fresh (by decide +kernel)
#print axioms scalarObserved11_1_option
#print axioms scalarObserved11_1_result
#print axioms scalarObserved11_1_fresh
#print axioms scalarObserved11_1_realizes

end Vesper
