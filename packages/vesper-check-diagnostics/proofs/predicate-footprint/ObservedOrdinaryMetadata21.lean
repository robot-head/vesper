import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst21 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,20,4294967295,23,4294967295,4294967295,24,4294967295,4294967295,28,4294967295,4294967295],type_names:=#[23,25,21,28,4294967295,23,29,4294967295,33,31,21,28,4294967295],shapes:=#[⟨1,8⟩,⟨1,16⟩,⟨7,0⟩,⟨1,32⟩,⟨7,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨2,32⟩,⟨7,0⟩,⟨1,32⟩,⟨7,0⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,25,0,0,0⟩,⟨1,21,0,0,0⟩,⟨1,28,0,0,0⟩,⟨2,3,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,29,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,33,5,0,0⟩,⟨1,31,0,0,0⟩,⟨1,21,0,0,0⟩,⟨1,28,0,0,0⟩,⟨2,6,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,2⟩,⟨2,1⟩,⟨3,2⟩,⟨5,1⟩,⟨6,3⟩,⟨9,2⟩,⟨11,4⟩,⟨15,2⟩,⟨17,1⟩,⟨18,1⟩,⟨19,0⟩,⟨19,0⟩,⟨19,0⟩,⟨19,0⟩,⟨19,2⟩,⟨21,2⟩,⟨23,0⟩,⟨23,0⟩,⟨23,2⟩,⟨25,2⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,0⟩,⟨27,2⟩,⟨29,2⟩,⟨31,0⟩,⟨31,0⟩,⟨31,2⟩,⟨33,2⟩],pool:=#[0,1,0,2,3,0,5,6,7,10,11,22,7,24,9,10,12,0,0,0,1,22,24,2,3,4294967295,4294967295,0,1,22,24,10,11,4294967295,4294967295],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,11,12⟩,⟨1,1,false,false,4294967295,13,14⟩,⟨2,2,true,false,4294967295,15,16⟩,⟨3,3,false,false,4294967295,17,18⟩,⟨4,4,false,false,4294967295,19,20⟩,⟨5,5,false,false,4294967295,21,22⟩,⟨6,6,false,false,4294967295,23,24⟩,⟨7,7,false,false,4294967295,25,26⟩,⟨8,5,false,false,4294967295,27,28⟩,⟨9,9,false,false,4294967295,29,30⟩,⟨10,10,true,false,4294967295,31,32⟩,⟨11,11,false,false,4294967295,33,34⟩,⟨12,12,false,false,4294967295,35,36⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row21_4_4_0 : PlainTableRow sourceAst21 4 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨4,4,false,false,4294967295,19,20⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row21_2_2_1 : PlainTableRow sourceAst21 2 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨2,2,true,false,4294967295,15,16⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row21_0_0_2 : PlainTableRow sourceAst21 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,11,12⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree21_0_2 : OrdinaryRawTableTree sourceAst21 0 2 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row21_0_0_2

#print axioms tree21_0_2

theorem row21_1_1_2 : PlainTableRow sourceAst21 1 ⟨1,16⟩ := by
  refine ⟨?_,rfl,⟨⟨1,1,false,false,4294967295,13,14⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree21_1_2 : OrdinaryRawTableTree sourceAst21 1 2 := by
  apply OrdinaryRawTableTree.unsigned (width:=16)
  exact row21_1_1_2

#print axioms tree21_1_2

theorem raw21_2_2_1 : ProjectedProductRows sourceAst21 2 [0,1] [22,24] := by
  refine ⟨⟨⟨2,2,true,false,4294967295,15,16⟩,rfl,⟨19,2⟩,⟨21,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree21_2_1 : OrdinaryRawTableTree sourceAst21 2 1 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[0,1]) (labels:=[22,24]) row21_2_2_1 ?_ ?_ raw21_2_2_1 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree21_0_2
    · exact tree21_1_2

#print axioms tree21_2_1

theorem row21_3_3_1 : PlainTableRow sourceAst21 3 ⟨1,32⟩ := by
  refine ⟨?_,rfl,⟨⟨3,3,false,false,4294967295,17,18⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree21_3_1 : OrdinaryRawTableTree sourceAst21 3 1 := by
  apply OrdinaryRawTableTree.unsigned (width:=32)
  exact row21_3_3_1

#print axioms tree21_3_1

theorem raw21_4_4_0 : ProjectedProductRows sourceAst21 4 [2,3] [4294967295,4294967295] := by
  refine ⟨⟨⟨4,4,false,false,4294967295,19,20⟩,rfl,⟨23,2⟩,⟨25,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree21_4_0 : OrdinaryRawTableTree sourceAst21 4 0 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[2,3]) (labels:=[4294967295,4294967295]) row21_4_4_0 ?_ ?_ raw21_4_4_0 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree21_2_1
    · exact tree21_3_1

#print axioms tree21_4_0

theorem domain21_4 : OrdinaryDomain sourceAst21 4 0 := ordinary_domain_from_raw_table tree21_4_0
#print axioms domain21_4

theorem row21_12_12_0 : PlainTableRow sourceAst21 12 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨12,12,false,false,4294967295,35,36⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row21_10_10_1 : PlainTableRow sourceAst21 10 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨10,10,true,false,4294967295,31,32⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem raw21_10_10_1 : ProjectedProductRows sourceAst21 10 [0,1] [22,24] := by
  refine ⟨⟨⟨10,10,true,false,4294967295,31,32⟩,rfl,⟨27,2⟩,⟨29,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree21_10_1 : OrdinaryRawTableTree sourceAst21 10 1 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[0,1]) (labels:=[22,24]) row21_10_10_1 ?_ ?_ raw21_10_10_1 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree21_0_2
    · exact tree21_1_2

#print axioms tree21_10_1

theorem row21_11_11_1 : PlainTableRow sourceAst21 11 ⟨1,32⟩ := by
  refine ⟨?_,rfl,⟨⟨11,11,false,false,4294967295,33,34⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree21_11_1 : OrdinaryRawTableTree sourceAst21 11 1 := by
  apply OrdinaryRawTableTree.unsigned (width:=32)
  exact row21_11_11_1

#print axioms tree21_11_1

theorem raw21_12_12_0 : ProjectedProductRows sourceAst21 12 [10,11] [4294967295,4294967295] := by
  refine ⟨⟨⟨12,12,false,false,4294967295,35,36⟩,rfl,⟨31,2⟩,⟨33,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree21_12_0 : OrdinaryRawTableTree sourceAst21 12 0 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[10,11]) (labels:=[4294967295,4294967295]) row21_12_12_0 ?_ ?_ raw21_12_12_0 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree21_10_1
    · exact tree21_11_1

#print axioms tree21_12_0

theorem domain21_12 : OrdinaryDomain sourceAst21 12 0 := ordinary_domain_from_raw_table tree21_12_0
#print axioms domain21_12

def observedInit21_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit21_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit21_0 p) ∧ PendingBudget (observedInit21_0 p) fuel ∧
    (observedInit21_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit21_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit21_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit21_0_room

def observedInit21_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit21_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit21_1 p) ∧ PendingBudget (observedInit21_1 p) fuel ∧
    (observedInit21_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit21_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit21_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit21_1_room
end Vesper
