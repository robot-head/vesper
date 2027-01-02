import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_val_3 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_3$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» hb out q h
  simp only [«$block_fresh_val_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_5 _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_val_6 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_2 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_2$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» hb out q h
  simp only [«$block_fresh_val_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_3 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_0 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_0$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» hb out q h
  simp only [«$block_fresh_val_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_1 _ (pending_budget_predecessor hb) out q h) | (exact ih.fresh_val_2 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_Main (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («fresh_val$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» hb out q h
  simp only [«fresh_val$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_0 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_4 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_sequence_value_4$fuel» (m:=Option) (fuel+1) «p») := by
  intro p hb out q h
  simp only [«$block_sequence_value_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_6 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot2_mark».toNat = p.pending_kids.size → PendingExactOutcome p («$block_sequence_value_6$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro elements mark marker element p hb hm out q h
  let p0 := {p with pending_kids := Array.push (Array.push p.pending_kids marker) elements, pending_labels := Array.push (Array.push p.pending_labels 4294967291) element}
  let z := make_product p0 mark
  change some (z.1,{p0 with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  have he : p0=appendRows p #[marker,elements] #[4294967291,element] := by
    simp only [p0,appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  have h0 : PendingAt (appendRows p #[marker,elements] #[4294967291,element]) z.2 mark := by
    rw [←he]
    exact make_product_pending_at p0 mark
  have h1 := pending_at_append #[marker,elements] #[4294967291,element] (by rw [hm]; exact Nat.le_refl _) (by rw [hm,show p.pending_kids.size=p.pending_labels.size from hb.1]; exact Nat.le_refl _) h0
  exact pending_at_to_exact hb.1 h1 hm

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_val_3
#print axioms Vesper.PendingFamilyPart_next_fresh_val_2
#print axioms Vesper.PendingFamilyPart_next_fresh_val_0
#print axioms Vesper.PendingFamilyPart_next_fresh_val_Main
#print axioms Vesper.PendingFamilyPart_next_sequence_value_4
#print axioms Vesper.PendingFamilyPart_next_sequence_value_6
