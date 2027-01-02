import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_typed_47 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_47$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_fresh_typed_47$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_49 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_49$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro tag ok err a p hb out q h
  let z := result_pack p tag ok err
  change some (z.1,{p with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  exact pending_result_pack p tag ok err hb

theorem PendingFamilyPart_next_fresh_typed_48 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_48$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p hb out q h
  simp only [«$block_fresh_typed_48$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_49 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_46 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value171» : _root_.«Bool»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_46$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value171») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value171» hb out q h
  simp only [«$block_fresh_typed_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_47 _ _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_typed_48 _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_44 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_44$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p hb out q h
  simp only [«$block_fresh_typed_44$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_46 _ _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_typed_45 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_typed_45$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p hb out q h
  simp only [«$block_fresh_typed_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_typed_46 _ _ _ _ _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_47
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_49
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_48
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_46
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_44
#print axioms Vesper.PendingFamilyPart_next_fresh_typed_45
