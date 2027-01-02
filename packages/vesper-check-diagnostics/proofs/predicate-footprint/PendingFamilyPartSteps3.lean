import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_43 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value166» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_43$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value166») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value166» hb out q h
  simp only [«$block_fresh_typed_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_44 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_45 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_41 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_41$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p hb out q h
  simp only [«$block_fresh_typed_41$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_43 _ _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_42 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_42$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p hb out q h
  simp only [«$block_fresh_typed_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_43 _ _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_52 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot10_s» : «Shape») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_52$fuel» (m:=Option) (fuel+1) «$slot10_s» «a» «p») := by
  intro «$slot10_s» «a» p hb out q h
  simp only [«$block_fresh_typed_52$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_59 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_59$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_fresh_typed_59$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_66 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot222_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot222_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot222_mark» («$block_fresh_typed_66$fuel» (m:=Option) (fuel+1) «$slot222_mark» «a» «p») := by
  intro mark a p hb hm out q h
  rw [fresh_failed_projected] at h
  cases h
  exact pending_abandon_copy p mark

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_43
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_41
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_42
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_52
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_59
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_66
