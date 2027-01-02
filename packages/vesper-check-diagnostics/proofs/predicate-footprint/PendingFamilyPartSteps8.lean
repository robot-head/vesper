import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_54 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_54$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_54$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_56 _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_57 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_56 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_56$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_56$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_58 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_57 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_57$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_57$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_58 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_58 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value204» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_58$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p» «$value204») := by
  intro «$slot5_ty» «a» «depth» p «$value204» hb out q h
  simp only [«$block_fresh_typed_58$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_59 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_60 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_60 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_60$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_60$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_61 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_61 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_61$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro ty a depth p hb out q h
  change «$block_fresh_typed_63$fuel» (m:=Option) fuel 0 (element_count a ty) p.pending_kids.size.toUInt64 ty a depth p = some (out,q) at h
  have hm := (pending_budget_mark hb).1
  have h0 := ih.fresh_typed_63 0 (element_count a ty) p.pending_kids.size.toUInt64 ty a depth p (pending_budget_predecessor hb) (by rw [hm]; exact Nat.le_refl _) out q h
  exact pending_at_to_exact hb.1 h0 hm

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_54
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_56
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_57
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_58
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_60
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_61
