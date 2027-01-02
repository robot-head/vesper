import ObservedOrdinaryMetadata20
import OrdinaryNestedForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def nestedObserved20_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}

def nestedObserved20_0_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}

def nestedObserved20_0_0_0_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=0},wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}

def nestedObserved20_0_0_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[]}
def nestedObserved20_0_0_0_value : Val := ⟨1,8,0⟩
theorem nestedObserved20_0_0_0_option :
    «option_payload$fuel» (m:=Option) 162 sourceAst20 (normalizedTy sourceAst20 0)=some none := rfl
theorem nestedObserved20_0_0_0_result :
    «result_type$fuel» (m:=Option) 156 sourceAst20 (normalizedTy sourceAst20 0)=some false := rfl
theorem nestedObserved20_0_0_0_fresh :
    «fresh_typed$fuel» (m:=Option) 164 sourceAst20 nestedObserved20_0_0_0_before 0 2 =
      some (nestedObserved20_0_0_0_value,nestedObserved20_0_0_0_after) := by
  change «fresh_typed$fuel» (m:=Option) (105+35+3*(8:UInt64).toNat) sourceAst20 nestedObserved20_0_0_0_before 0 2 = some (nestedObserved20_0_0_0_value,nestedObserved20_0_0_0_after)
  rw [ordinary_unsigned_forward 105 sourceAst20 nestedObserved20_0_0_0_before 0 2 8 rfl
      nestedObserved20_0_0_0_option rfl rfl nestedObserved20_0_0_0_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
#print axioms nestedObserved20_0_0_0_option
#print axioms nestedObserved20_0_0_0_result
#print axioms nestedObserved20_0_0_0_fresh

def nestedObserved20_0_0_1_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=8},wires:=#[2,4,6,8,10,12,14,16],kids:=#[],labels:=#[],pending_kids:=#[⟨1,8,0⟩],pending_labels:=#[22]}

def nestedObserved20_0_0_1_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=24},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],kids:=#[],labels:=#[],pending_kids:=#[⟨1,8,0⟩],pending_labels:=#[22]}
def nestedObserved20_0_0_1_value : Val := ⟨1,16,8⟩
theorem nestedObserved20_0_0_1_option :
    «option_payload$fuel» (m:=Option) 157 sourceAst20 (normalizedTy sourceAst20 1)=some none := rfl
theorem nestedObserved20_0_0_1_result :
    «result_type$fuel» (m:=Option) 151 sourceAst20 (normalizedTy sourceAst20 1)=some false := rfl
theorem nestedObserved20_0_0_1_fresh :
    «fresh_typed$fuel» (m:=Option) 159 sourceAst20 nestedObserved20_0_0_1_before 1 2 =
      some (nestedObserved20_0_0_1_value,nestedObserved20_0_0_1_after) := by
  change «fresh_typed$fuel» (m:=Option) (76+35+3*(16:UInt64).toNat) sourceAst20 nestedObserved20_0_0_1_before 1 2 = some (nestedObserved20_0_0_1_value,nestedObserved20_0_0_1_after)
  rw [ordinary_unsigned_forward 76 sourceAst20 nestedObserved20_0_0_1_before 1 2 16 rfl
      nestedObserved20_0_0_1_option rfl rfl nestedObserved20_0_0_1_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
#print axioms nestedObserved20_0_0_1_option
#print axioms nestedObserved20_0_0_1_result
#print axioms nestedObserved20_0_0_1_fresh

def nestedObserved20_0_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=24},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],kids:=#[⟨1,8,0⟩,⟨1,16,8⟩],labels:=#[22,24],pending_kids:=#[],pending_labels:=#[]}
def nestedObserved20_0_0_value : Val := ⟨7,2,0⟩
theorem nestedObserved20_0_0_type0 : element_type sourceAst20 2 0=0 := rfl
theorem nestedObserved20_0_0_type1 : element_type sourceAst20 2 1=1 := rfl
theorem nestedObserved20_0_0_label0 : element_label sourceAst20 2 0=22 := rfl
theorem nestedObserved20_0_0_label1 : element_label sourceAst20 2 1=24 := rfl
theorem nestedObserved20_0_0_option :
    «option_payload$fuel» (m:=Option) 180 sourceAst20 2=some none := rfl
theorem nestedObserved20_0_0_result :
    «result_type$fuel» (m:=Option) 174 sourceAst20 2=some false := rfl
theorem nestedObserved20_0_0_child0 :
    «fresh_typed$fuel» (m:=Option) 164 sourceAst20 nestedObserved20_0_0_before (element_type sourceAst20 2 0) (1+1) =
      some (nestedObserved20_0_0_0_value,nestedObserved20_0_0_0_after) := by
  rw [nestedObserved20_0_0_type0]
  exact nestedObserved20_0_0_0_fresh
theorem nestedObserved20_0_0_child1 :
    «fresh_typed$fuel» (m:=Option) 159 sourceAst20
      (appendChild nestedObserved20_0_0_0_after nestedObserved20_0_0_0_value (element_label sourceAst20 2 0)) (element_type sourceAst20 2 1) (1+1) =
      some (nestedObserved20_0_0_1_value,nestedObserved20_0_0_1_after) := by
  rw [nestedObserved20_0_0_type1,nestedObserved20_0_0_label0]
  exact nestedObserved20_0_0_1_fresh
theorem nestedObserved20_0_0_fresh :
    «fresh_typed$fuel» (m:=Option) 182 sourceAst20 nestedObserved20_0_0_before 2 1 =
      some (nestedObserved20_0_0_value,nestedObserved20_0_0_after) := by
  rw [show 182=154+28 by rfl,
    ordinary_two_forward 154 sourceAst20 nestedObserved20_0_0_before nestedObserved20_0_0_0_after nestedObserved20_0_0_1_after 2 2 1 ⟨7,0⟩
      nestedObserved20_0_0_0_value nestedObserved20_0_0_1_value rfl rfl nestedObserved20_0_0_option rfl rfl nestedObserved20_0_0_result rfl rfl
      (by decide) rfl nestedObserved20_0_0_child0 (by decide) nestedObserved20_0_0_child1 (by decide)]
  rw [nestedObserved20_0_0_label1]
  rfl
#print axioms nestedObserved20_0_0_type0
#print axioms nestedObserved20_0_0_type1
#print axioms nestedObserved20_0_0_label0
#print axioms nestedObserved20_0_0_label1
#print axioms nestedObserved20_0_0_option
#print axioms nestedObserved20_0_0_result
#print axioms nestedObserved20_0_0_child0
#print axioms nestedObserved20_0_0_child1
#print axioms nestedObserved20_0_0_fresh

def nestedObserved20_0_1_before : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=24},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],kids:=#[⟨1,8,0⟩,⟨1,16,8⟩],labels:=#[22,24],pending_kids:=#[⟨7,2,0⟩],pending_labels:=#[27]}

def nestedObserved20_0_1_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=56},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112],kids:=#[⟨1,8,0⟩,⟨1,16,8⟩],labels:=#[22,24],pending_kids:=#[⟨7,2,0⟩],pending_labels:=#[27]}
def nestedObserved20_0_1_value : Val := ⟨1,32,24⟩
theorem nestedObserved20_0_1_option :
    «option_payload$fuel» (m:=Option) 175 sourceAst20 (normalizedTy sourceAst20 3)=some none := rfl
theorem nestedObserved20_0_1_result :
    «result_type$fuel» (m:=Option) 169 sourceAst20 (normalizedTy sourceAst20 3)=some false := rfl
theorem nestedObserved20_0_1_fresh :
    «fresh_typed$fuel» (m:=Option) 177 sourceAst20 nestedObserved20_0_1_before 3 1 =
      some (nestedObserved20_0_1_value,nestedObserved20_0_1_after) := by
  change «fresh_typed$fuel» (m:=Option) (46+35+3*(32:UInt64).toNat) sourceAst20 nestedObserved20_0_1_before 3 1 = some (nestedObserved20_0_1_value,nestedObserved20_0_1_after)
  rw [ordinary_unsigned_forward 46 sourceAst20 nestedObserved20_0_1_before 3 1 32 rfl
      nestedObserved20_0_1_option rfl rfl nestedObserved20_0_1_result (by unfold FreshAllowed freshWires; decide +kernel)]
  rfl
#print axioms nestedObserved20_0_1_option
#print axioms nestedObserved20_0_1_result
#print axioms nestedObserved20_0_1_fresh

def nestedObserved20_0_after : Prover := { (default : Prover) with ctx:={ (default : Context) with falsity:=8194,g:=⟨4096⟩,next:=56},wires:=#[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112],kids:=#[⟨1,8,0⟩,⟨1,16,8⟩,⟨7,2,0⟩,⟨1,32,24⟩],labels:=#[22,24,27,28],pending_kids:=#[],pending_labels:=#[]}
def nestedObserved20_0_value : Val := ⟨7,2,2⟩
theorem nestedObserved20_0_type0 : element_type sourceAst20 4 0=2 := rfl
theorem nestedObserved20_0_type1 : element_type sourceAst20 4 1=3 := rfl
theorem nestedObserved20_0_label0 : element_label sourceAst20 4 0=27 := rfl
theorem nestedObserved20_0_label1 : element_label sourceAst20 4 1=28 := rfl
theorem nestedObserved20_0_option :
    «option_payload$fuel» (m:=Option) 198 sourceAst20 4=some none := rfl
theorem nestedObserved20_0_result :
    «result_type$fuel» (m:=Option) 192 sourceAst20 4=some false := rfl
theorem nestedObserved20_0_child0 :
    «fresh_typed$fuel» (m:=Option) 182 sourceAst20 nestedObserved20_0_before (element_type sourceAst20 4 0) (0+1) =
      some (nestedObserved20_0_0_value,nestedObserved20_0_0_after) := by
  rw [nestedObserved20_0_type0]
  exact nestedObserved20_0_0_fresh
theorem nestedObserved20_0_child1 :
    «fresh_typed$fuel» (m:=Option) 177 sourceAst20
      (appendChild nestedObserved20_0_0_after nestedObserved20_0_0_value (element_label sourceAst20 4 0)) (element_type sourceAst20 4 1) (0+1) =
      some (nestedObserved20_0_1_value,nestedObserved20_0_1_after) := by
  rw [nestedObserved20_0_type1,nestedObserved20_0_label0]
  exact nestedObserved20_0_1_fresh
theorem nestedObserved20_0_fresh :
    «fresh_typed$fuel» (m:=Option) 200 sourceAst20 nestedObserved20_0_before 4 0 =
      some (nestedObserved20_0_value,nestedObserved20_0_after) := by
  rw [show 200=172+28 by rfl,
    ordinary_two_forward 172 sourceAst20 nestedObserved20_0_before nestedObserved20_0_0_after nestedObserved20_0_1_after 4 4 0 ⟨7,0⟩
      nestedObserved20_0_0_value nestedObserved20_0_1_value rfl rfl nestedObserved20_0_option rfl rfl nestedObserved20_0_result rfl rfl
      (by decide) rfl nestedObserved20_0_child0 (by decide) nestedObserved20_0_child1 (by decide)]
  rw [nestedObserved20_0_label1]
  rfl
#print axioms nestedObserved20_0_type0
#print axioms nestedObserved20_0_type1
#print axioms nestedObserved20_0_label0
#print axioms nestedObserved20_0_label1
#print axioms nestedObserved20_0_option
#print axioms nestedObserved20_0_result
#print axioms nestedObserved20_0_child0
#print axioms nestedObserved20_0_child1
#print axioms nestedObserved20_0_fresh

theorem nestedObserved20_0_realizes :
    ∃ s, RealizesOrdinary nestedObserved20_0_after s nestedObserved20_0_value ∧ StoredAligned nestedObserved20_0_after := by
  exact ordinary_actual_realization_bounded 200 sourceAst20 4 0 nestedObserved20_0_before nestedObserved20_0_value nestedObserved20_0_after
    domain20_4 (by unfold PendingBudget PendingShape; decide +kernel)
    (by unfold OrdinaryAllocBound;decide +kernel) (by unfold OrdinaryAllocBound;decide +kernel)
    (by unfold StoredAligned;decide +kernel) nestedObserved20_0_fresh (by decide +kernel)
#print axioms nestedObserved20_0_realizes

end Vesper
