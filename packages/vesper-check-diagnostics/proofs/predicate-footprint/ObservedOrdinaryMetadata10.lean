import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst10 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,20,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295],type_names:=#[23,23,24,4294967295,33,34,23,23,24,4294967295,33,34,4294967295,4294967295,23,28,4294967295,33,23,23],shapes:=#[⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨1,8⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨1,8⟩,⟨1,8⟩],places:=#[],types:=#[⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,24,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,33,1,0,0⟩,⟨1,34,2,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,24,0,0,0⟩,⟨7,5,0,0,0⟩,⟨1,33,3,0,0⟩,⟨1,34,4,0,0⟩,⟨2,0,0,0,0⟩,⟨5,0,0,0,0⟩,⟨1,23,0,0,0⟩,⟨1,28,0,0,0⟩,⟨7,16,0,0,0⟩,⟨1,33,7,0,0⟩,⟨1,23,0,0,0⟩,⟨1,23,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,3⟩,⟨3,2⟩,⟨5,3⟩,⟨8,2⟩,⟨10,2⟩,⟨12,3⟩,⟨15,3⟩,⟨18,2⟩,⟨20,3⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩,⟨23,0⟩],pool:=#[1,2,3,0,4,7,8,9,6,10,0,1,0,1,2,14,15,16,0,1,3,4,5],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,10,11⟩,⟨1,1,false,false,4294967295,12,13⟩,⟨2,2,false,false,4294967295,14,15⟩,⟨3,3,false,false,4294967295,16,17⟩,⟨4,1,false,false,4294967295,18,19⟩,⟨5,5,false,false,4294967295,20,21⟩,⟨6,6,false,false,4294967295,22,23⟩,⟨7,7,false,false,4294967295,24,25⟩,⟨8,8,false,false,4294967295,26,27⟩,⟨9,9,false,false,4294967295,28,29⟩,⟨10,7,false,false,4294967295,30,31⟩,⟨11,11,false,false,4294967295,32,33⟩,⟨12,12,false,false,4294967295,34,35⟩,⟨13,13,false,false,4294967295,36,37⟩,⟨14,14,false,false,4294967295,38,39⟩,⟨15,15,false,false,4294967295,40,41⟩,⟨16,16,false,false,4294967295,42,43⟩,⟨17,14,false,false,4294967295,44,45⟩,⟨18,18,false,false,4294967295,46,47⟩,⟨19,19,false,false,4294967295,48,49⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

theorem row10_0_0_0 : PlainTableRow sourceAst10 0 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨0,0,false,false,4294967295,10,11⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree10_0_0 : OrdinaryRawTableTree sourceAst10 0 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row10_0_0_0

#print axioms tree10_0_0

theorem domain10_0 : OrdinaryDomain sourceAst10 0 0 := ordinary_domain_from_raw_table tree10_0_0
#print axioms domain10_0

theorem row10_6_6_0 : PlainTableRow sourceAst10 6 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨6,6,false,false,4294967295,22,23⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree10_6_0 : OrdinaryRawTableTree sourceAst10 6 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row10_6_6_0

#print axioms tree10_6_0

theorem domain10_6 : OrdinaryDomain sourceAst10 6 0 := ordinary_domain_from_raw_table tree10_6_0
#print axioms domain10_6

theorem row10_18_18_0 : PlainTableRow sourceAst10 18 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨18,18,false,false,4294967295,46,47⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree10_18_0 : OrdinaryRawTableTree sourceAst10 18 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row10_18_18_0

#print axioms tree10_18_0

theorem domain10_18 : OrdinaryDomain sourceAst10 18 0 := ordinary_domain_from_raw_table tree10_18_0
#print axioms domain10_18

theorem row10_19_19_0 : PlainTableRow sourceAst10 19 ⟨1,8⟩ := by
  refine ⟨?_,rfl,⟨⟨19,19,false,false,4294967295,48,49⟩,rfl,rfl⟩,⟨⟨0,4294967295,4294967295⟩,rfl,rfl⟩⟩
  unfold PlainArguments
  decide +kernel

theorem tree10_19_0 : OrdinaryRawTableTree sourceAst10 19 0 := by
  apply OrdinaryRawTableTree.unsigned (width:=8)
  exact row10_19_19_0

#print axioms tree10_19_0

theorem domain10_19 : OrdinaryDomain sourceAst10 19 0 := ordinary_domain_from_raw_table tree10_19_0
#print axioms domain10_19

def observedInit10_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit10_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit10_0 p) ∧ PendingBudget (observedInit10_0 p) fuel ∧
    (observedInit10_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit10_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit10_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit10_0_room

def observedInit10_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit10_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit10_1 p) ∧ PendingBudget (observedInit10_1 p) fuel ∧
    (observedInit10_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit10_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit10_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit10_1_room
end Vesper
