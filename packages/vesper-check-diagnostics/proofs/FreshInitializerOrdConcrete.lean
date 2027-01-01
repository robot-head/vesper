import OrdinalBridge
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def threeAst : Ast :=
  let (_,a) := fixture_scalar fixture_empty_ast 0 1
  let (_,a) := fixture_scalar a 1 8
  let (_,a) := fixture_tuple a #[0,1,0]
  a

private theorem threeOrdinary (ty : UInt32)
    (hs : (type_meta threeAst (resolvedType threeAst ty)).special=0)
    (hop : option_payload threeAst (resolvedType threeAst ty)=none)
    (hseq : sequence_element threeAst (resolvedType threeAst ty)=none)
    (hres : result_type threeAst (resolvedType threeAst ty)=false)
    (hc : cell_type threeAst (resolvedType threeAst ty)=false)
    (hb : box_type threeAst (resolvedType threeAst ty)=false) :
    ordinary threeAst (resolvedType threeAst ty) := by
  refine ⟨hop,?_,hseq,hres,hc,hb⟩
  intro depth
  simp [enum_of_type_at,hs]

private theorem boolMetadata : InitMetadata threeAst 0 (.scalar 0 1) := by
  refine .atom (threeOrdinary 0 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> first | decide +kernel | rfl
private theorem wordMetadata : InitMetadata threeAst 1 (.scalar 1 8) := by
  refine .atom (threeOrdinary 1 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> first | decide +kernel | rfl

private def p0 := fixture_prover 4096 7 true true
private def atom0 := atomOutput p0 0 1
private def p1 := appendPending atom0.2 atom0.1 none
private def atom1 := atomOutput p1 1 8
private def p2 := appendPending atom1.2 atom1.1 none
private def atom2 := atomOutput p2 0 1
private def p3 := appendPending atom2.2 atom2.1 none

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hi with hi|hi|hi
  · exact Or.inl (Fin.ext hi)
  · exact Or.inr (Or.inl (Fin.ext hi))
  · exact Or.inr (Or.inr (Fin.ext hi))

private def threeData : OrdRowsData 3 where
  state i := if i=0 then p0 else if i=1 then p1 else if i=2 then p2 else p3
  output i := if i.val=0 then atom0.2 else if i.val=1 then atom1.2 else atom2.2
  value i := if i.val=0 then atom0.1 else if i.val=1 then atom1.1 else atom2.1
  label _ := none
  written i := if i.val=1 then 1 else 0
  pending i := by
    rcases fin3_cases i with hi|hi|hi <;> subst i <;> rfl

private def threeChildren (i : Fin 3) : OrdInitTree :=
  if i.val=1 then .atom 1 8 else .atom 0 1

private theorem threeMetadata : OrdRowsMetadata threeAst (resolvedType threeAst 2) 1000 3 threeData := by
  intro i
  rcases fin3_cases i with hi|hi|hi <;> subst i <;> decide +kernel

private theorem threeChildPlans (i : Fin 3) :
    OrdInitSchedule threeAst (threeData.written i) (threeChildren i) 1 (childFuel 1000 3 i.val)
      (threeData.state i.val) (threeData.value i) (threeData.output i) := by
  rcases fin3_cases i with hi|hi|hi
  · subst i
    exact .atom (n:=1004) boolMetadata (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)
  · subst i
    exact .atom (n:=999) wordMetadata (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)
  · subst i
    exact .atom (n:=994) boolMetadata (by unfold AtomCapacity; decide +kernel) (by unfold concreteAtomFuel; decide +kernel)

theorem three_source_schedule :
    OrdInitSchedule threeAst 2 (.product 3 threeData.label threeChildren) 0
      (rowFuel 1000 3+16) (threeData.state 0) (ordPublish threeData).1 (ordPublish threeData).2 := by
  refine .product (reserve:=1000) threeData
    (threeOrdinary 2 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ threeMetadata threeChildPlans ?_ ?_ ?_ ?_ <;>
      first | decide +kernel | rfl
#print axioms three_source_schedule

theorem three_actual_shape :
    «fresh_typed$fuel» (m:=Option) (rowFuel 1000 3+16) threeAst (threeData.state 0) 2 0=some (ordPublish threeData) ∧
    OrdInitShape (ordPublish threeData).2 (ordPublish threeData).1 (.product 3 threeData.label threeChildren) ∧
    InitPrefix (threeData.state 0) (ordPublish threeData).2 :=
  ordinal_recursive_initialization three_source_schedule
#print axioms three_actual_shape

theorem three_exact_state :
    (ordPublish threeData).1=⟨7,3,0⟩ ∧ (ordPublish threeData).2.ctx.next=17 ∧
    (ordPublish threeData).2.wires=#[100,102,16,18,20,22,24,26,28,30,32,34] ∧
    (ordPublish threeData).2.labels=#[none,none,none] ∧
    (ordPublish threeData).2.pending_labels=#[90] ∧
    (ordPublish threeData).2.kids[2]?.map Val.at=some 11 := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms three_exact_state

theorem three_ordinal_two_source :
    OrdInitShape (ordPublish threeData).2
      (actualOrdinalRead (ordPublish threeData).2 (ordPublish threeData).1 [2]) (.atom 0 1) ∧
    actualOrdinalRead (ordPublish threeData).2 (ordPublish threeData).1 [2]=⟨0,1,11⟩ := by
  exact ⟨actual_ordinal_path_shape three_actual_shape.2.1 (by rfl),rfl⟩
#print axioms three_ordinal_two_source

theorem three_ordinal_two_typed :
    (ordinalModelTy (.product 3 threeData.label threeChildren)).at [2]=some Vesper.OrdinalPlaces.Ty.nat := by rfl
#print axioms three_ordinal_two_typed

private def modelThreeValue : Vesper.OrdinalPlaces.Val :=
  .prod 3 (fun i => .nat (i.val+10))
private def modelThreeType : Vesper.OrdinalPlaces.Ty :=
  .prod 3 (fun _ => .nat)

theorem model_three_typed : Vesper.OrdinalPlaces.VT modelThreeValue modelThreeType := by
  exact .prod (fun i => .nat _)
#print axioms model_three_typed

theorem model_ordinal_two_update :
    Vesper.OrdinalPlaces.VT (modelThreeValue.set [2] (.nat 42)) modelThreeType ∧
    (modelThreeValue.set [2] (.nat 42)).at [2]=.nat 42 ∧
    (modelThreeValue.set [2] (.nat 42)).at [0]=.nat 10 ∧
    (modelThreeValue.set [2] (.nat 42)).at [1]=.nat 11 := by
  refine ⟨Vesper.OrdinalPlaces.typed_leaf_write model_three_typed (leaf:=.nat) (by rfl) (.nat 42),?_,?_,?_⟩
  · exact Vesper.OrdinalPlaces.typed_read_after_write model_three_typed (leaf:=.nat) (by rfl)
  · exact Vesper.OrdinalPlaces.ordinal_disjoint_read _ _ [2] [0] (by simp [Vesper.OrdinalPlaces.Ovl,Vesper.OrdinalPlaces.Pre])
  · exact Vesper.OrdinalPlaces.ordinal_disjoint_read _ _ [2] [1] (by simp [Vesper.OrdinalPlaces.Ovl,Vesper.OrdinalPlaces.Pre])
#print axioms model_ordinal_two_update
end Vesper
