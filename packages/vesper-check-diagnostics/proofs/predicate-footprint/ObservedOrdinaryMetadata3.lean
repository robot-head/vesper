import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst3 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,20,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,28,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295],type_names:=#[23,22,23,26,4294967295,35,36,22,23,26,4294967295,35,36,4294967295,4294967295,30,4294967295,4294967295],shapes:=#[⟨1,8⟩,⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨5,0⟩,⟨2,32⟩,⟨5,0⟩,⟨5,0⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,22,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,26,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,35,1,0,0⟩,⟨1,36,2,0,0⟩,⟨1,22,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,26,0,0,0⟩,⟨7,5,0,0,0⟩,⟨1,35,3,0,0⟩,⟨1,36,4,0,0⟩,⟨2,0,0,0,0⟩,⟨5,0,0,0,0⟩,⟨1,30,0,0,0⟩,⟨5,0,0,0,0⟩,⟨5,0,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,3⟩,⟨3,2⟩,⟨5,3⟩,⟨8,2⟩,⟨10,2⟩,⟨12,3⟩,⟨15,2⟩,⟨17,3⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩,⟨20,0⟩],pool:=#[2,3,4,1,5,8,9,10,7,11,0,1,0,1,2,0,1,3,4,5],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,9,10⟩,⟨0,1,false,false,4294967295,11,12⟩,⟨2,2,false,false,4294967295,13,14⟩,⟨3,3,false,false,4294967295,15,16⟩,⟨4,4,false,false,4294967295,17,18⟩,⟨5,2,false,false,4294967295,19,20⟩,⟨6,6,false,false,4294967295,21,22⟩,⟨0,7,false,false,4294967295,23,24⟩,⟨8,8,false,false,4294967295,25,26⟩,⟨9,9,false,false,4294967295,27,28⟩,⟨10,10,false,false,4294967295,29,30⟩,⟨11,8,false,false,4294967295,31,32⟩,⟨12,12,false,false,4294967295,33,34⟩,⟨13,13,false,false,4294967295,35,36⟩,⟨14,14,false,false,4294967295,37,38⟩,⟨15,15,false,false,4294967295,39,40⟩,⟨16,16,false,false,4294967295,41,42⟩,⟨17,17,false,false,4294967295,43,44⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row3_1_0_0 : PlainTableRow sourceAst3 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,9,10⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree3_1_0 : OrdinaryRawTableTree sourceAst3 1 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row3_1_0_0

#print axioms tree3_1_0

theorem domain3_1 : OrdinaryDomain sourceAst3 1 0 := ordinary_domain_from_raw_table tree3_1_0
#print axioms domain3_1

theorem row3_7_0_0 : PlainTableRow sourceAst3 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,9,10⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree3_7_0 : OrdinaryRawTableTree sourceAst3 7 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row3_7_0_0

#print axioms tree3_7_0

theorem domain3_7 : OrdinaryDomain sourceAst3 7 0 := ordinary_domain_from_raw_table tree3_7_0
#print axioms domain3_7

def observedInit3_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit3_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit3_0 p) ∧ PendingBudget (observedInit3_0 p) fuel ∧
    (observedInit3_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit3_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit3_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit3_0_room

def observedInit3_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit3_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit3_1 p) ∧ PendingBudget (observedInit3_1 p) fuel ∧
    (observedInit3_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit3_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit3_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit3_1_room
end Vesper
