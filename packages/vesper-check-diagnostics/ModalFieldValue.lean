namespace Vesper.ModalCorrespondence
open TableEquations
noncomputable section

variable (adts : Array AdtNode) (variants : Array VariantNode) (fields : Array FieldNode)
  (lists : Array ListRef) (pool : Array UInt32) (index : NameTables) (missing owner key : UInt32)

  (typed : UInt32 → Value) (annotation : UInt32 → UInt64)

def initialField (ty : UInt32) :=
  { typed ty with bits := (typed ty).bits ||| annotation ty }

def absentField : Value :=
  ⟨missing, missing, missing, missing, layout.external, missing, layout.pinned ||| layout.owned, missing⟩

def valueFieldDeclaration (start n : Nat) :=
  (((declaredRow adts variants fields lists pool missing owner key start n).map Prod.fst).map
    (initialField typed annotation)).getD (absentField missing)

/-- The modality of a field the scan does not find, as `field_value` spells it. -/
def absentModality : UInt64 := 512

theorem annotated_initial (ty : UInt32) :
    annotated typed annotation ty = initialField typed annotation ty := by
  simp [annotated, «$block_annotated_0», initialField, apply_type, apply_bits, Id.run, pure]

theorem plain_absent : plain missing absentModality = absentField missing := by
  simp [plain, absentModality, absentField, layout, Id.run, pure]
  exact ⟨rfl, rfl⟩

def fieldValueExec (cut : FieldResume) (k : VariantResume) (rest : AdtResume) :=
  match declaredExec adts variants fields lists pool index missing owner key cut k rest with
  | some (ty, _) => annotated typed annotation ty
  | none => plain missing absentModality

def valueEntryCost : Nat := 2

theorem field_value_exact (cut : FieldResume) (k : VariantResume) (rest : AdtResume)
    (extra : Nat) (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) :
    let answer := valueFieldDeclaration adts variants fields lists pool missing
      owner key typed annotation 0 adts.size
    fieldValueExec adts variants fields lists pool index missing owner key typed annotation cut k rest =
      answer ∧
    «field_value$fuel» (m := Option)
        (extra + declaredCost adts variants lists pool index missing owner + valueEntryCost)
        adts variants fields lists pool missing index.aliases index.count index.graph typed annotation
        owner key = some answer := by
  have found := declared_field_exact adts variants fields lists pool index missing owner key
    cut k rest extra fits tables
  have enough : ∃ n, extra + declaredCost adts variants lists pool index missing owner = n + 2 :=
    ⟨extra + declaredCost adts variants lists pool index missing owner - 2, by
      unfold declaredCost declaredEntryCost; dsimp only; omega⟩
  obtain ⟨n, cost⟩ := enough
  dsimp only at found ⊢
  refine ⟨?_, ?_⟩
  · rw [fieldValueExec, found.1, valueFieldDeclaration]
    cases declaredRow adts variants fields lists pool missing owner key 0 adts.size <;>
      simp [annotated_initial, plain_absent]
  · have run := found.2
    rw [cost] at run
    rw [valueEntryCost, cost, valueFieldDeclaration, ← annotated_initial typed annotation |> funext,
      ← plain_absent]
    cases hit : declaredRow adts variants fields lists pool missing owner key 0 adts.size <;>
      rw [hit] at run <;>
      simp [«field_value$fuel», «$block_field_value_0$fuel», «$block_field_value_1$fuel»,
        «$block_field_value_2$fuel», «$block_field_value_3$fuel», run, absentModality, Id.run, pure]

/-- Both readers select the same first row. A present row can itself contain
the absent type marker, so its initialization is distinct from a miss. -/
theorem field_initialization (cut : FieldResume) (k : VariantResume)
    (rest : AdtResume) (extra : Nat) (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) :
    let ty := fieldDeclaration adts variants fields lists pool missing owner key 0 adts.size
    let v := fieldValueExec adts variants fields lists pool index missing owner key typed annotation
      cut k rest
    v = initialField typed annotation ty ∨ (ty = missing ∧ v = absentField missing) := by
  dsimp only
  rw [(field_value_exact adts variants fields lists pool index missing owner key typed annotation
    cut k rest extra fits tables).1]
  unfold fieldDeclaration valueFieldDeclaration
  cases declaredRow adts variants fields lists pool missing owner key 0 adts.size
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl rfl

theorem field_projection_restriction (rows : Array GenericNode) (types : Array TypeNode)
    (base : UInt32 → UInt32) (mentions : UInt32 → UInt32 → Bool) (facts : UInt32 → UInt64)
    (value : Value) (paramsFor : UInt32 → UInt32) (project : ProjectionResume)
    (cut : FieldResume) (k : VariantResume) (rest : AdtResume)
    (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) (a : Axis) :
    let ty := fieldDeclaration adts variants fields lists pool missing value.name key 0 adts.size
    let read := fun o f => fieldValueExec adts variants fields lists pool index missing o f typed annotation cut k rest
    ty ≠ missing →
    (has (typed ty).bits (restriction a) = true ∨ has (annotation ty) (restriction a) = true) →
    has (projectionExec missing rows types lists pool base mentions typed facts
      value read paramsFor key project).bits (restriction a) = true := by
  intro ty read present required
  apply projection_restriction
  have init := field_initialization adts variants fields lists pool index missing value.name key
    typed annotation cut k rest 0 fits tables
  dsimp only at init
  unfold read
  rw [init.resolve_right (fun miss => present miss.1)]
  simpa [initialField, has, ty] using required

theorem initialized_place (rows : Array GenericNode) (types : Array TypeNode)
    (base : UInt32 → UInt32) (mentions : UInt32 → UInt32 → Bool) (facts : UInt32 → UInt64)
    (exprs : Array ExprNode) (locals : Array Local)
    (cut : FieldResume) (variant : VariantResume) (adt : AdtResume)
    (projectCut : ProjectionResume) (binderCut : BinderResume) (k : PlaceResume)
    (extra : Nat) (fits : adts.size < 2 ^ 64) (tables : index.Holds adts)
    {x root : ExprNode} {keys : List UInt32}
    (path : ReceiverPath (exprRead exprs) x keys root) :
    let read := fun o f =>
      fieldValueExec adts variants fields lists pool index missing o f typed annotation cut variant adt
    let project := fun v f =>
      projectionExec missing rows types lists pool base mentions typed facts v read
        (fun o => binderExec adts missing o binderCut) f projectCut
    let actual := fun v f =>
      projectedValue missing rows types lists pool base mentions typed facts v
        (fun o f => valueFieldDeclaration adts variants fields lists pool missing o f typed annotation 0 adts.size)
        (fun o => binderList adts missing o 0 adts.size) f
    let result := receiverPlace actual locals keys root
    placeSteps (keys.length + 1 + extra) k (receiver_expr exprs) project locals x = result ∧
    «place$fuel» (m := Option) (placeFuel keys.length + extra)
      (receiver_expr exprs) project locals x = some result := by
  have init (o f : UInt32) := (field_value_exact adts variants fields lists pool index missing
    o f typed annotation cut variant adt extra fits tables).1
  dsimp only
  rw [funext (fun o => funext (init o))]
  exact place_projection adts missing rows types lists pool base mentions typed facts _
    exprs locals projectCut binderCut k extra fits path

end
end Vesper.ModalCorrespondence
