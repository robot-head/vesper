import CheckCommonJoin
namespace Vesper
set_option maxRecDepth 32000

-- Only the original emitted row traversal is unfolded. The actual read-only
-- refined_option result is explicit at its exact remaining fuel; no name or
-- predicate semantics is fabricated.
theorem field_scan_missing (fuel : Nat) (i bound c r : UInt64)
    (declared : UInt32) (a : Ast) (label : UInt32)
    (hi : i < bound) (hr : «FieldRows::at» a.fields i = Option.none) :
    «$block_field_decl_1$fuel» (m:=Option) (fuel+5) i bound c r declared a label =
      «$block_field_decl_1$fuel» (m:=Option) fuel (i+1) bound c r declared a label := by
  rw [«$block_field_decl_1$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_field_decl_2$fuel»]
  simp only [hr]
  rfl

theorem field_scan_other_name (fuel : Nat) (i bound c r : UInt64)
    (declared : UInt32) (a : Ast) (label : UInt32) (f : FieldNode)
    (hi : i < bound) (hr : «FieldRows::at» a.fields i = some f) (hn : f.name ≠ label) :
    «$block_field_decl_1$fuel» (m:=Option) (fuel+7) i bound c r declared a label =
      «$block_field_decl_1$fuel» (m:=Option) fuel (i+1) bound c r declared a label := by
  rw [«$block_field_decl_1$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_field_decl_2$fuel»]
  simp only [hr]
  rw [«$block_field_decl_5$fuel»]
  simp only [beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,ite_false]
  rfl

theorem field_scan_refined_name (fuel : Nat) (i bound c r : UInt64)
    (declared : UInt32) (a : Ast) (label : UInt32) (f : FieldNode)
    (hi : i < bound) (hr : «FieldRows::at» a.fields i = some f)
    (hn : f.name = label) (ht : refined_type a f.ty = true) :
    «$block_field_decl_1$fuel» (m:=Option) (fuel+11) i bound c r declared a label =
      «$block_field_decl_1$fuel» (m:=Option) fuel (i+1) bound (c+1) (r+1) f.ty a label := by
  rw [«$block_field_decl_1$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_field_decl_2$fuel»]
  simp only [hr]
  rw [«$block_field_decl_5$fuel»]
  simp only [hn,beq_self_eq_true,ite_true]
  rw [«$block_field_decl_7$fuel»]
  simp only [ht,ite_true]
  rfl

theorem field_scan_option_name (fuel : Nat) (i bound c r : UInt64)
    (declared : UInt32) (a : Ast) (label : UInt32) (f : FieldNode)
    (hi : i < bound) (hr : «FieldRows::at» a.fields i = some f)
    (hn : f.name = label) (ht : refined_type a f.ty = false)
    (result : Bool) (ho : «refined_option$fuel» (m:=Option) (fuel+6) a f.ty = some result) :
    «$block_field_decl_1$fuel» (m:=Option) (fuel+11) i bound c r declared a label =
      «$block_field_decl_1$fuel» (m:=Option) fuel (i+1) bound (c+1)
        (if result then r+1 else r) f.ty a label := by
  rw [«$block_field_decl_1$fuel»]
  simp only [hi,decide_true,ite_true]
  rw [«$block_field_decl_2$fuel»]
  simp only [hr]
  rw [«$block_field_decl_5$fuel»]
  simp only [hn,beq_self_eq_true,ite_true]
  rw [«$block_field_decl_7$fuel»]
  simp only [ht,Bool.false_eq_true,ite_false]
  rw [«$block_field_decl_11$fuel»]
  simp only [ho,Bind.bind,Option.bind]
  cases result <;> rfl

theorem field_scan_terminal_dispatch (fuel : Nat) (i bound c r : UInt64)
    (declared : UInt32) (a : Ast) (label : UInt32)
    (hi : ¬ i < bound) :
    «$block_field_decl_1$fuel» (m:=Option) (fuel+1) i bound c r declared a label =
      «$block_field_decl_3$fuel» (m:=Option) fuel c r declared a := by
  rw [«$block_field_decl_1$fuel»]
  simp only [hi,decide_false,Bool.false_eq_true,ite_false]

end Vesper
#print axioms Vesper.field_scan_missing
#print axioms Vesper.field_scan_other_name
#print axioms Vesper.field_scan_refined_name
#print axioms Vesper.field_scan_option_name
#print axioms Vesper.field_scan_terminal_dispatch
