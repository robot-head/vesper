import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_val_5 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («p» : «Prover»), FreshPreservesState p («$block_fresh_val_5$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_fresh_val_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_9 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («p» : «Prover») («$value22» : «Val»), FreshPreservesState p («$block_fresh_val_9$fuel» (m:=Option) (fuel+1) «p» «$value22») := by
  intro p «$value22» out q h
  simp only [«$block_fresh_val_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_10 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot23_t» : «Term») («p» : «Prover»), FreshPreservesState p («$block_fresh_val_10$fuel» (m:=Option) (fuel+1) «$slot23_t» «p») := by
  intro «$slot23_t» p out q h
  simp only [«$block_fresh_val_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_9; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_11 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover»), FreshPreservesState p («$block_fresh_val_11$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_fresh_val_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_9; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_7 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («$block_fresh_val_7$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_val_11; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_6 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («$block_fresh_val_6$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_7; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_val_5
#print axioms Vesper.FreshFamilyPart_next_fresh_val_9
#print axioms Vesper.FreshFamilyPart_next_fresh_val_10
#print axioms Vesper.FreshFamilyPart_next_fresh_val_11
#print axioms Vesper.FreshFamilyPart_next_fresh_val_7
#print axioms Vesper.FreshFamilyPart_next_fresh_val_6
