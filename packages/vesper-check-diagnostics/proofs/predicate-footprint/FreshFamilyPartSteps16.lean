import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_val_3 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («$block_fresh_val_3$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_5; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_val_6; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_2 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («$block_fresh_val_2$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_3; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_0 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («$block_fresh_val_0$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«$block_fresh_val_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_val_2; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_val_Main (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), FreshPreservesState p («fresh_val$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» out q h
  simp only [«fresh_val$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_0; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_4 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («p» : «Prover»), FreshPreservesState p («$block_sequence_value_4$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_sequence_value_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_6 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), FreshPreservesState p («$block_sequence_value_6$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_val_3
#print axioms Vesper.FreshFamilyPart_next_fresh_val_2
#print axioms Vesper.FreshFamilyPart_next_fresh_val_0
#print axioms Vesper.FreshFamilyPart_next_fresh_val_Main
#print axioms Vesper.FreshFamilyPart_next_sequence_value_4
#print axioms Vesper.FreshFamilyPart_next_sequence_value_6
