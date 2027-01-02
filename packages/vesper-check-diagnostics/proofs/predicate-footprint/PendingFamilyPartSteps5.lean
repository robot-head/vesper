import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_5 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_5$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_6 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_6 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value24» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_6$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p» «$value24») := by
  intro «$slot15_payload» «a» «depth» p «$value24» hb out q h
  simp only [«$block_fresh_typed_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_7 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_8 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_8 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_8$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_9 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_9 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_9$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro payload a depth p hb
  change PendingExactOutcome p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (tag,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)).bind fun (item,p1) =>
      if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1
      else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1)
  refine pending_tag_exact p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun tag p0 =>
    («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)).bind fun (item,p1) =>
    if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1
    else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1) ?_
  intro tag q0
  let p0 := {p with ctx:=q0.ctx,wires:=q0.wires}
  have hb0 : PendingBudget p0 fuel := pending_budget_predecessor hb
  refine pending_bind_exact p0 («fresh_typed$fuel» (m:=Option) fuel a p0 payload (depth+1)) (fun item p1 =>
    if tag.kind == 5 then «$block_fresh_typed_11$fuel» (m:=Option) fuel tag item a p1
    else «$block_fresh_typed_12$fuel» (m:=Option) fuel tag item a p1) (ih.fresh_typed_Main a p0 payload (depth+1) hb0) ?_
  intro item p1 h0
  have hb1 := pending_restored_budget h0 hb0
  by_cases h : tag.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.fresh_typed_11 tag item a p1 hb1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.fresh_typed_12 tag item a p1 hb1

theorem PendingFamilyPart_next_fresh_typed_19 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_19$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_23 _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_24 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_20 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot78_info» : «EnumInfo») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_20$fuel» (m:=Option) (fuel+1) «$slot78_info» «a» «depth» «p») := by
  intro info a depth p hb out q h
  change ((«enum_fresh$fuel» (m:=Option) fuel a p info depth).bind fun (v,q) => some (v,q))=some (out,q) at h
  have h0 : «enum_fresh$fuel» (m:=Option) fuel a p info depth=some (out,q) := by
    cases he : «enum_fresh$fuel» (m:=Option) fuel a p info depth with
    | none => simp [he] at h
    | some row =>
      rcases row with ⟨v0,q0⟩
      simp only [he,Option.bind_some] at h
      exact h
  exact ih.enum_fresh_Main a p info depth (pending_budget_predecessor hb) out q h0

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_5
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_6
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_8
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_9
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_19
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_20
