import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst2 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,25,4294967295,4294967295,4294967295,4294967295,28,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295],type_names:=#[23,23,24,4294967295,33,34,23,23,24,4294967295,33,34,4294967295,4294967295,28,4294967295,4294967295],shapes:=#[⟨1,64⟩,⟨1,64⟩,⟨5,0⟩,⟨5,0⟩,⟨1,64⟩,⟨5,0⟩,⟨1,64⟩,⟨1,64⟩,⟨5,0⟩,⟨5,0⟩,⟨1,64⟩,⟨5,0⟩,⟨5,0⟩,⟨5,0⟩,⟨2,32⟩,⟨5,0⟩,⟨5,0⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,24,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,33,1,0,0⟩,⟨1,34,2,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,24,0,0,0⟩,⟨7,5,0,0,0⟩,⟨1,33,3,0,0⟩,⟨1,34,4,0,0⟩,⟨2,0,0,0,0⟩,⟨5,0,0,0,0⟩,⟨1,28,0,0,0⟩,⟨5,0,0,0,0⟩,⟨5,0,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,3⟩,⟨3,2⟩,⟨5,3⟩,⟨8,2⟩,⟨10,2⟩,⟨12,3⟩,⟨15,2⟩,⟨17,3⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩],pool:=#[1,2,3,0,4,7,8,9,6,10,0,1,0,1,2,0,1,3,4,5],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,9,10⟩,⟨1,1,false,false,4294967295,11,12⟩,⟨2,2,false,false,4294967295,13,14⟩,⟨3,3,false,false,4294967295,15,16⟩,⟨4,1,false,false,4294967295,17,18⟩,⟨5,5,false,false,4294967295,19,20⟩,⟨6,6,false,false,4294967295,21,22⟩,⟨7,7,false,false,4294967295,23,24⟩,⟨8,8,false,false,4294967295,25,26⟩,⟨9,9,false,false,4294967295,27,28⟩,⟨10,7,false,false,4294967295,29,30⟩,⟨11,11,false,false,4294967295,31,32⟩,⟨12,12,false,false,4294967295,33,34⟩,⟨13,13,false,false,4294967295,35,36⟩,⟨14,14,false,false,4294967295,37,38⟩,⟨15,15,false,false,4294967295,39,40⟩,⟨16,16,false,false,4294967295,41,42⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row2_0_0_0 : PlainTableRow sourceAst2 0 ⟨1,64⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,9,10⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree2_0_0 : OrdinaryRawTableTree sourceAst2 0 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=64)
  exact row2_0_0_0

#print axioms tree2_0_0

theorem domain2_0 : OrdinaryDomain sourceAst2 0 0 := ordinary_domain_from_raw_table tree2_0_0
#print axioms domain2_0

theorem row2_6_6_0 : PlainTableRow sourceAst2 6 ⟨1,64⟩ := by
  refine ⟨?_,rfl,⟨⟨6,6,false,false,4294967295,21,22⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree2_6_0 : OrdinaryRawTableTree sourceAst2 6 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=64)
  exact row2_6_6_0

#print axioms tree2_6_0

theorem domain2_6 : OrdinaryDomain sourceAst2 6 0 := ordinary_domain_from_raw_table tree2_6_0
#print axioms domain2_6

def observedInit2_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit2_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit2_0 p) ∧ PendingBudget (observedInit2_0 p) fuel ∧
    (observedInit2_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit2_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit2_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit2_0_room

def observedInit2_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit2_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit2_1 p) ∧ PendingBudget (observedInit2_1 p) fuel ∧
    (observedInit2_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit2_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit2_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit2_1_room
end Vesper
