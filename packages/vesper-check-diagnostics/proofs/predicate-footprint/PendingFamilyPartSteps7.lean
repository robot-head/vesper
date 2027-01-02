import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_34 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_34$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_36 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_35 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_35$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_36 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_36 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value121» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_36$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p» «$value121») := by
  intro «$slot5_ty» «a» «depth» p «$value121» hb out q h
  simp only [«$block_fresh_typed_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_37 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_38 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_38 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_38$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_39 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_39 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_39$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro written a depth p hb
  change PendingExactOutcome p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (tag,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («result_arg$fuel» (m:=Option) fuel a written 0).bind fun ty0 =>
      («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
      («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
      («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
      if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2
      else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2)
  refine pending_tag_exact p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun tag p0 =>
    («result_arg$fuel» (m:=Option) fuel a written 0).bind fun ty0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) ?_
  intro tag q0
  let p0 := {p with ctx:=q0.ctx,wires:=q0.wires}
  have hb0 : PendingBudget p0 fuel := pending_budget_predecessor hb
  refine pending_readonly_exact p0 («result_arg$fuel» (m:=Option) fuel a written 0) (fun ty0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)).bind fun (ok,p1) =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) ?_
  intro ty0
  refine pending_bind_exact p0 («fresh_typed$fuel» (m:=Option) fuel a p0 ty0 (depth+1)) (fun ok p1 =>
    («result_arg$fuel» (m:=Option) fuel a written 1).bind fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) (ih.fresh_typed_Main a p0 ty0 (depth+1) hb0) ?_
  intro ok p1 h0
  have hb1 := pending_restored_budget h0 hb0
  refine pending_readonly_exact p1 («result_arg$fuel» (m:=Option) fuel a written 1) (fun ty1 =>
    («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)).bind fun (err,p2) =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) ?_
  intro ty1
  refine pending_bind_exact p1 («fresh_typed$fuel» (m:=Option) fuel a p1 ty1 (depth+1)) (fun err p2 =>
    if tag.kind == 5 then «$block_fresh_typed_41$fuel» (m:=Option) fuel tag ok err a p2 else «$block_fresh_typed_42$fuel» (m:=Option) fuel tag ok err a p2) (ih.fresh_typed_Main a p1 ty1 (depth+1) hb1) ?_
  intro err p2 h1
  have hb2 := pending_restored_budget h1 hb1
  by_cases h : tag.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.fresh_typed_41 tag ok err a p2 hb2
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.fresh_typed_42 tag ok err a p2 hb2

theorem PendingFamilyPart_next_fresh_typed_53 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_53$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_53$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_54 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_34
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_35
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_36
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_38
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_39
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_53
