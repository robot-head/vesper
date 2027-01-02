import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_enum_fresh_5 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_5$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_enum_fresh_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_12 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_12$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro mark a p hb hm out q h
  change some ((abandon_product p mark).1,{p with pending_kids:=(abandon_product p mark).2.pending_kids,pending_labels:=(abandon_product p mark).2.pending_labels}) = some (out,q) at h
  cases h
  exact pending_abandon_copy p mark

theorem PendingFamilyPart_next_enum_fresh_27 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_27$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro mark a p hb hm out q h
  change some ((abandon_product p mark).1,{p with pending_kids:=(abandon_product p mark).2.pending_kids,pending_labels:=(abandon_product p mark).2.pending_labels}) = some (out,q) at h
  cases h
  exact pending_abandon_copy p mark

theorem PendingFamilyPart_next_enum_fresh_25 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_25$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro mark a p hb hm out q h
  change some ((abandon_product p mark).1,{p with pending_kids:=(abandon_product p mark).2.pending_kids,pending_labels:=(abandon_product p mark).2.pending_labels}) = some (out,q) at h
  cases h
  exact pending_abandon_copy p mark

theorem PendingFamilyPart_next_enum_fresh_19 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_19$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro mark a p hb hm out q h
  rw [enum_terminal_projected] at h
  cases h
  exact pending_make_product_copy p mark

theorem PendingFamilyPart_next_enum_fresh_3 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_enum_fresh_3$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p hb out q h
  simp only [«$block_enum_fresh_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_5
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_12
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_27
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_25
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_19
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_3
