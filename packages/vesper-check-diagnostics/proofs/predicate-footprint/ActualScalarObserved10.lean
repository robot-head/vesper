import ObservedOrdinaryMetadata10
import ActualScalarForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def scalarObserved10_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved10_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved10_0_value : Val := ⟨1,8,0⟩
theorem scalarObserved10_0_option :
    «option_payload$fuel» (m:=Option) 153 sourceAst10 (normalizedTy sourceAst10 0)=some none := rfl
theorem scalarObserved10_0_result :
    «result_type$fuel» (m:=Option) 147 sourceAst10 (normalizedTy sourceAst10 0)=some false := rfl
theorem scalarObserved10_0_fresh :
    «fresh_typed$fuel» (m:=Option) 155 sourceAst10 scalarObserved10_0_before 0 0 =
      some (scalarObserved10_0_value,scalarObserved10_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(8:UInt64).toNat) sourceAst10 scalarObserved10_0_before 0 0 = some (scalarObserved10_0_value,scalarObserved10_0_after)
  rw [ordinary_unsigned_forward 96 sourceAst10 scalarObserved10_0_before 0 0 8 rfl
      scalarObserved10_0_option rfl rfl scalarObserved10_0_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved10_0_realizes :
    ∃ s, RealizesOrdinary scalarObserved10_0_after s scalarObserved10_0_value ∧ StoredAligned scalarObserved10_0_after := by
  exact ordinary_actual_realization_bounded 155 sourceAst10 0 0 scalarObserved10_0_before scalarObserved10_0_value scalarObserved10_0_after
    domain10_0 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved10_0_fresh (by decide +kernel)
#print axioms scalarObserved10_0_option
#print axioms scalarObserved10_0_result
#print axioms scalarObserved10_0_fresh
#print axioms scalarObserved10_0_realizes

def scalarObserved10_1_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved10_1_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=16},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def scalarObserved10_1_value : Val := ⟨1,8,8⟩
theorem scalarObserved10_1_option :
    «option_payload$fuel» (m:=Option) 153 sourceAst10 (normalizedTy sourceAst10 6)=some none := rfl
theorem scalarObserved10_1_result :
    «result_type$fuel» (m:=Option) 147 sourceAst10 (normalizedTy sourceAst10 6)=some false := rfl
theorem scalarObserved10_1_fresh :
    «fresh_typed$fuel» (m:=Option) 155 sourceAst10 scalarObserved10_1_before 6 0 =
      some (scalarObserved10_1_value,scalarObserved10_1_after) := by
  change «fresh_typed$fuel» (m:=Option) (96+35+3*(8:UInt64).toNat) sourceAst10 scalarObserved10_1_before 6 0 = some (scalarObserved10_1_value,scalarObserved10_1_after)
  rw [ordinary_unsigned_forward 96 sourceAst10 scalarObserved10_1_before 6 0 8 rfl
      scalarObserved10_1_option rfl rfl scalarObserved10_1_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
theorem scalarObserved10_1_realizes :
    ∃ s, RealizesOrdinary scalarObserved10_1_after s scalarObserved10_1_value ∧ StoredAligned scalarObserved10_1_after := by
  exact ordinary_actual_realization_bounded 155 sourceAst10 6 0 scalarObserved10_1_before scalarObserved10_1_value scalarObserved10_1_after
    domain10_6 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) scalarObserved10_1_fresh (by decide +kernel)
#print axioms scalarObserved10_1_option
#print axioms scalarObserved10_1_result
#print axioms scalarObserved10_1_fresh
#print axioms scalarObserved10_1_realizes

end Vesper
