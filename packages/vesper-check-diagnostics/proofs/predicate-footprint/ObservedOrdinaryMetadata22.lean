import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000

def sourceAst22 : Ast := {exprs:=#[],lits:=#[],constants:=#[],suffixes:=#[],names:=#[4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,42,20,4294967295,16,4294967295,28,4294967295,4294967295,4294967295,4294967295],type_names:=#[24,23,26,28,24,29,4294967295,32,28],shapes:=#[⟨1,8⟩,⟨7,0⟩,⟨0,1⟩,⟨2,32⟩,⟨1,8⟩,⟨5,0⟩,⟨5,0⟩,⟨1,8⟩,⟨2,32⟩],places:=#[],types:=#[⟨1,24,0,0,0⟩,⟨1,23,1,0,0⟩,⟨1,26,0,0,0⟩,⟨1,28,0,0,0⟩,⟨1,24,0,0,0⟩,⟨1,29,0,0,0⟩,⟨7,2,0,0,0⟩,⟨1,32,3,0,0⟩,⟨1,28,0,0,0⟩],lists:=#[⟨0,0⟩,⟨0,1⟩,⟨1,3⟩,⟨4,3⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩,⟨7,0⟩],pool:=#[0,0,1,2,4,5,6],fields:=⟨#[]⟩,adts:=#[],variants:=#[],metadata:=#[⟨0,0,false,false,4294967295,4,5⟩,⟨1,1,false,false,4294967295,6,7⟩,⟨2,2,false,false,4294967295,8,9⟩,⟨3,3,false,false,4294967295,10,11⟩,⟨4,4,false,false,4294967295,12,13⟩,⟨5,5,false,false,4294967295,14,15⟩,⟨6,6,false,false,4294967295,16,17⟩,⟨7,4,false,false,4294967295,18,19⟩,⟨8,8,false,false,4294967295,20,21⟩],enum_types:=#[⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩,⟨0,4294967295,4294967295⟩],generic_field_types:=#[]}

def observedInit22_0 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit22_0_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit22_0 p) ∧ PendingBudget (observedInit22_0 p) fuel ∧
    (observedInit22_0 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit22_0 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit22_0 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit22_0_room

def observedInit22_1 (p : Prover) : Prover :=
  { p with wires:=#[],kids:=#[],labels:=#[],pending_kids:=#[],pending_labels:=#[] }
-- Native observed original literal's exact selected empty fields. The
-- following fuel is Lean evaluator fuel, not observed checker work fuel.
theorem observedInit22_1_room (p : Prover) (fuel : Nat) (h : 3*fuel<2^64) :
    StoredAligned (observedInit22_1 p) ∧ PendingBudget (observedInit22_1 p) fuel ∧
    (observedInit22_1 p).wires.size+OrdinaryAllocBound 0≤2^64 ∧
    (observedInit22_1 p).kids.size+OrdinaryAllocBound 0<2^64 :=
  ordinary_empty_arena_room (observedInit22_1 p) fuel rfl rfl rfl rfl rfl h
#print axioms observedInit22_1_room
end Vesper
