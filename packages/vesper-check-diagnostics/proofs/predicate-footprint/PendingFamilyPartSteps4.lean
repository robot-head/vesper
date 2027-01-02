import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_65 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot222_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_65$fuel» (m:=Option) (fuel+1) «$slot222_mark» «a» «p») := by
  intro mark a p hb hm out q h
  rw [fresh_terminal_projected] at h
  cases h
  exact pending_make_product_copy p mark

theorem PendingFamilyPart_next_fresh_typed_0 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («written» : _root_.«UInt32»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_0$fuel» (m:=Option) (fuel+1) «a» «depth» «p» «written») := by
  intro «a» «depth» p «written» hb out q h
  simp only [«$block_fresh_typed_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_1 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_2 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_1 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_1$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot15_payload» «a» «depth» «p») := by
  intro «$slot10_s» «$slot15_payload» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_4 _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_5 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_2 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_2$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_3 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_3 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_3$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_20 _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_21 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_4 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_4$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p hb out q h
  simp only [«$block_fresh_typed_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_6 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_65
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_0
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_1
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_2
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_3
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_4
