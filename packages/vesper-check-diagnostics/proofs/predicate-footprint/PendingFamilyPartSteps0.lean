import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_7 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_7$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_fresh_typed_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_14 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_fresh_typed_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_16 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_16$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro tag item a p hb out q h
  let z := option_pack p tag item
  change some (z.1,{p with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  exact pending_option_pack p tag item hb

theorem PendingFamilyPart_next_fresh_typed_15 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_15$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p hb out q h
  simp only [«$block_fresh_typed_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_16 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_13 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover») («$value54» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_13$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p» «$value54») := by
  intro «$slot40_tag» «$slot49_item» «a» p «$value54» hb out q h
  simp only [«$block_fresh_typed_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_14 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_15 _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_11 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_11$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p hb out q h
  simp only [«$block_fresh_typed_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_13 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_7
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_14
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_16
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_15
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_13
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_11
