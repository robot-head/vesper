import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst11 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,20,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295],type_names:=#[23,23,23,23,27,4294967295,35,36,23,23,27,4294967295,35,36,4294967295,4294967295,23,31,4294967295,35,21],shapes:=#[⟨1,8⟩,⟨1,8⟩,⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨7,0⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,27,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,35,3,0,0⟩,⟨1,36,4,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,27,0,0,0⟩,⟨7,5,0,0,0⟩,⟨1,35,5,0,0⟩,⟨1,36,6,0,0⟩,⟨2,0,0,0,0⟩,⟨5,0,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,31,0,0,0⟩,⟨7,16,0,0,0⟩,⟨1,35,9,0,0⟩,⟨1,21,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,2⟩,⟨2,1⟩,⟨3,3⟩,⟨6,2⟩,⟨8,3⟩,⟨11,2⟩,⟨13,2⟩,⟨15,3⟩,⟨18,3⟩,⟨21,4⟩,⟨25,2⟩,⟨27,2⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,0⟩,⟨29,2⟩,⟨31,2⟩],pool:=#[0,1,0,3,4,5,2,6,9,10,11,8,12,0,1,0,1,2,16,17,18,22,17,24,18,0,1,3,4,0,1,22,24],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,13,14⟩,⟨1,1,false,false,4294967295,15,16⟩,⟨2,2,false,false,4294967295,17,18⟩,⟨3,3,false,false,4294967295,19,20⟩,⟨4,4,false,false,4294967295,21,22⟩,⟨5,5,false,false,4294967295,23,24⟩,⟨6,3,false,false,4294967295,25,26⟩,⟨7,7,false,false,4294967295,27,28⟩,⟨8,8,false,false,4294967295,29,30⟩,⟨9,9,false,false,4294967295,31,32⟩,⟨10,10,false,false,4294967295,33,34⟩,⟨11,11,false,false,4294967295,35,36⟩,⟨12,9,false,false,4294967295,37,38⟩,⟨13,13,false,false,4294967295,39,40⟩,⟨14,14,false,false,4294967295,41,42⟩,⟨15,15,false,false,4294967295,43,44⟩,⟨16,16,false,false,4294967295,45,46⟩,⟨17,17,false,false,4294967295,47,48⟩,⟨18,18,false,false,4294967295,49,50⟩,⟨19,16,false,false,4294967295,51,52⟩,⟨20,20,true,false,4294967295,53,54⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row11_2_2_0 : PlainTableRow sourceAst11 2 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨2,2,false,false,4294967295,17,18⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree11_2_0 : OrdinaryRawTableTree sourceAst11 2 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row11_2_2_0

#print axioms tree11_2_0

theorem domain11_2 : OrdinaryDomain sourceAst11 2 0 := ordinary_domain_from_raw_table tree11_2_0
#print axioms domain11_2

theorem row11_8_8_0 : PlainTableRow sourceAst11 8 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨8,8,false,false,4294967295,29,30⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree11_8_0 : OrdinaryRawTableTree sourceAst11 8 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row11_8_8_0

#print axioms tree11_8_0

theorem domain11_8 : OrdinaryDomain sourceAst11 8 0 := ordinary_domain_from_raw_table tree11_8_0
#print axioms domain11_8

theorem row11_20_20_0 : PlainTableRow sourceAst11 20 ⟨7,0⟩ := by
  refine ⟨?_,rfl,⟨⟨20,20,true,false,4294967295,53,54⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem row11_0_0_1 : PlainTableRow sourceAst11 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,13,14⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree11_0_1 : OrdinaryRawTableTree sourceAst11 0 1 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row11_0_0_1

#print axioms tree11_0_1

theorem row11_1_1_1 : PlainTableRow sourceAst11 1 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨1,1,false,false,4294967295,15,16⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree11_1_1 : OrdinaryRawTableTree sourceAst11 1 1 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row11_1_1_1

#print axioms tree11_1_1

theorem raw11_20_20_0 : ProjectedProductRows sourceAst11 20 [0,1] [22,24] := by
  refine ⟨⟨⟨20,20,true,false,4294967295,53,54⟩,rfl,⟨29,2⟩,⟨31,2⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl <;> rfl

theorem tree11_20_0 : OrdinaryRawTableTree sourceAst11 20 0 := by
  refine OrdinaryRawTableTree.product (s:=⟨7,0⟩) (types:=[0,1]) (labels:=[22,24]) row11_20_20_0 ?_ ?_ raw11_20_20_0 ?_
  · decide +kernel
  · rfl
  · intro i hi
    have hc : i=0 ∨ i=1 := by simp at hi; omega
    rcases hc with rfl|rfl
    · exact tree11_0_1
    · exact tree11_1_1

#print axioms tree11_20_0

theorem domain11_20 : OrdinaryDomain sourceAst11 20 0 := ordinary_domain_from_raw_table tree11_20_0
#print axioms domain11_20

def observedInit11_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit11_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit11_0 p) ∧ PendingBudget (observedInit11_0 p) fuel ∧
    (observedInit11_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit11_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit11_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit11_0_room

def observedInit11_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit11_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit11_1 p) ∧ PendingBudget (observedInit11_1 p) fuel ∧
    (observedInit11_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit11_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit11_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit11_1_room
end Vesper
