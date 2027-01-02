import EntryProjectionCuts
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

theorem entry_missing_row_refusal (fuel : Nat) (a : Ast) (p : Prover)
    (rows : Array Item7ParamRow) (i bound : UInt64) (entry : Array Local) (fr : Item7Frame)
    (hi : i<bound) (hrow : rows[i.toNat]?=Option.none) :
    «$block_item7_entry_prepare_1$fuel» (m:=Option) (fuel+3) i bound a entry fr p rows =
      some (false,p,entry,fr) := by
  rw [«$block_item7_entry_prepare_1$fuel»]
  simp [hi,«$block_item7_entry_prepare_2$fuel»,hrow]

theorem entry_unsupported_refusal (fuel : Nat) (a : Ast) (p : Prover)
    (row : Item7ParamRow) (entry : Array Local) (fr : Item7Frame)
    (herased : row.erased=false) (hsupport : supported (type_shape a row.before_ty)=false) :
    «item7_entry_step$fuel» (m:=Option) (fuel+9) a p row entry fr =
      some (false,p,entry,fr) := by
  simp [«item7_entry_step$fuel»,herased,hsupport]

theorem entry_unknown_child_refusal (n : Nat) (a : Ast) (p q : Prover)
    (row : Item7ParamRow) (entry : Array Local) (fr : Item7Frame) (v : Val)
    (herased : row.erased=false) (hpass : row.pm.pass=1)
    (hsupport : supported (type_shape a row.before_ty)=true)
    (hrefined : «item7_refined_update$fuel» (m:=Option) (n+5) a row.pm.ty row.before_ty row.after_ty=some false)
    (fresh : «fresh_typed$fuel» (m:=Option) (n+1) a p row.before_ty 0=some (v,q))
    (unknown : v.kind=5) :
    «item7_entry_step$fuel» (m:=Option) (n+17) a p row entry fr =
      some (false,q,entry,fr) := by
  simp only [«item7_entry_step$fuel»,«$block_item7_entry_step_0$fuel»,herased,
    Bool.false_eq_true,ite_false,«$block_item7_entry_step_2$fuel»,«$block_item7_entry_step_3$fuel»,hsupport,
    Bool.not_true,«$block_item7_entry_step_6$fuel»,hpass,
    «$block_item7_entry_step_8$fuel»,«$block_item7_entry_step_10$fuel»,«$block_item7_entry_step_12$fuel»,
    «$block_item7_entry_step_13$fuel»,«$block_item7_entry_step_7$fuel»,«$block_item7_entry_step_15$fuel»,
    «$block_item7_entry_step_17$fuel»,hrefined,Bind.bind,Option.bind,
    «$block_item7_entry_step_19$fuel»,«$block_item7_entry_step_16$fuel»,«$block_item7_entry_step_21$fuel»,
    «$block_item7_entry_step_22$fuel»,fresh,unknown,beq_self_eq_true,ite_true,«$block_item7_entry_step_24$fuel»]
  rfl
end Vesper
#print axioms Vesper.entry_missing_row_refusal
#print axioms Vesper.entry_unsupported_refusal
#print axioms Vesper.entry_unknown_child_refusal
