import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst20 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,20,4294967295,23,4294967295,4294967295,4294967295,24,4294967295,4294967295,4294967295,4294967295,28,4294967295,4294967295],type_names:=#[23,25,21,29,26,23,32,4294967295,36,34,26],shapes:=#[⟨1,8⟩,⟨1,16⟩,⟨7,0⟩,⟨1,32⟩,⟨7,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨2,32⟩,⟨7,0⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,25,0,0,0⟩,⟨1,21,0,0,0⟩,⟨1,29,0,0,0⟩,⟨1,26,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,32,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,36,6,0,0⟩,⟨1,34,0,0,0⟩,⟨1,26,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,2⟩,⟨2,1⟩,⟨3,2⟩,⟨5,1⟩,⟨6,1⟩,⟨7,3⟩,⟨10,4⟩,⟨14,4⟩,⟨18,1⟩,⟨19,1⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,2⟩,⟨22,2⟩,⟨24,0⟩,⟨24,0⟩,⟨24,2⟩,⟨26,2⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,0⟩,⟨28,2⟩,⟨30,2⟩],pool:=#[0,1,0,2,3,1,0,5,6,7,24,9,22,11,28,7,27,12,0,0,0,1,22,24,2,3,27,28,2,3,27,28],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,11,12⟩,⟨1,1,false,false,4294967295,13,14⟩,⟨2,2,true,false,4294967295,15,16⟩,⟨3,3,false,false,4294967295,17,18⟩,⟨4,4,true,false,4294967295,19,20⟩,⟨5,5,false,false,4294967295,21,22⟩,⟨6,6,false,false,4294967295,23,24⟩,⟨7,7,false,false,4294967295,25,26⟩,⟨8,5,false,false,4294967295,27,28⟩,⟨9,9,false,false,4294967295,29,30⟩,⟨10,10,true,false,4294967295,31,32⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row20_4_4_0 : PlainTableRow sourceAst20 4 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨4,4,true,false,4294967295,19,20⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row20_2_2_1 : PlainTableRow sourceAst20 2 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨2,2,true,false,4294967295,15,16⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row20_0_0_2 : PlainTableRow sourceAst20 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,11,12⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree20_0_2 : OrdinaryRawTableTree sourceAst20 0 2 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row20_0_0_2

#print axioms tree20_0_2

theorem row20_1_1_2 : PlainTableRow sourceAst20 1 ⟨1,16⟩ := by
  refine ⟨?_,rfl,⟨⟨1,1,false,false,4294967295,13,14⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree20_1_2 : OrdinaryRawTableTree sourceAst20 1 2 := by
  apply OrdinaryRawTableTree.unsigned (width:=16)
  exact row20_1_1_2

#print axioms tree20_1_2

theorem raw20_2_2_1 : ProjectedProductRows sourceAst20 2 [0,1] [22,24] := by
  refine ⟨⟨⟨2,2,true,false,4294967295,15,16⟩,rfl,⟨20,2⟩,⟨22,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree20_2_1 : OrdinaryRawTableTree sourceAst20 2 1 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[0,1]) (labels:=[22,24]) row20_2_2_1 ?_ ?_ raw20_2_2_1 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree20_0_2
    · exact tree20_1_2

#print axioms tree20_2_1

theorem row20_3_3_1 : PlainTableRow sourceAst20 3 ⟨1,32⟩ := by
  refine ⟨?_,rfl,⟨⟨3,3,false,false,4294967295,17,18⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree20_3_1 : OrdinaryRawTableTree sourceAst20 3 1 := by
  apply OrdinaryRawTableTree.unsigned (width:=32)
  exact row20_3_3_1

#print axioms tree20_3_1

theorem raw20_4_4_0 : ProjectedProductRows sourceAst20 4 [2,3] [27,28] := by
  refine ⟨⟨⟨4,4,true,false,4294967295,19,20⟩,rfl,⟨24,2⟩,⟨26,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree20_4_0 : OrdinaryRawTableTree sourceAst20 4 0 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[2,3]) (labels:=[27,28]) row20_4_4_0 ?_ ?_ raw20_4_4_0 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree20_2_1
    · exact tree20_3_1

#print axioms tree20_4_0

theorem domain20_4 : OrdinaryDomain sourceAst20 4 0 := ordinary_domain_from_raw_table tree20_4_0
#print axioms domain20_4

theorem row20_10_10_0 : PlainTableRow sourceAst20 10 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨10,10,true,false,4294967295,31,32⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem raw20_10_10_0 : ProjectedProductRows sourceAst20 10 [2,3] [27,28] := by
  refine ⟨⟨⟨10,10,true,false,4294967295,31,32⟩,rfl,⟨28,2⟩,⟨30,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree20_10_0 : OrdinaryRawTableTree sourceAst20 10 0 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[2,3]) (labels:=[27,28]) row20_10_10_0 ?_ ?_ raw20_10_10_0 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree20_2_1
    · exact tree20_3_1

#print axioms tree20_10_0

theorem domain20_10 : OrdinaryDomain sourceAst20 10 0 := ordinary_domain_from_raw_table tree20_10_0
#print axioms domain20_10

def observedInit20_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit20_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit20_0 p) ∧ PendingBudget (observedInit20_0 p) fuel ∧
    (observedInit20_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit20_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit20_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit20_0_room

def observedInit20_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit20_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit20_1 p) ∧ PendingBudget (observedInit20_1 p) fuel ∧
    (observedInit20_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit20_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit20_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit20_1_room
end Vesper
