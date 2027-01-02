import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_sequence_value_5 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), FreshPreservesState p («$block_sequence_value_5$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.sequence_value_6; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_3 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover») («$value21» : _root_.«Bool»), FreshPreservesState p («$block_sequence_value_3$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p» «$value21») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p «$value21» out q h
  simp only [«$block_sequence_value_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.sequence_value_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.sequence_value_5; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_1 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), FreshPreservesState p («$block_sequence_value_1$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.sequence_value_3; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_2 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), FreshPreservesState p («$block_sequence_value_2$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.sequence_value_3; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_0 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («element» : _root_.«UInt32») («p» : «Prover»), FreshPreservesState p («$block_sequence_value_0$fuel» (m:=Option) (fuel+1) «element» «p») := by
  intro «element» p out q h
  simp only [«$block_sequence_value_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_val_Main; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.sequence_value_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.sequence_value_2; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_sequence_value_Main (fuel : Nat) (ih : FreshFamily fuel) : ∀ («p» : «Prover») («element» : _root_.«UInt32»), FreshPreservesState p («sequence_value$fuel» (m:=Option) (fuel+1) «p» «element») := by
  intro p «element» out q h
  simp only [«sequence_value$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.sequence_value_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_sequence_value_5
#print axioms Vesper.FreshFamilyPart_next_sequence_value_3
#print axioms Vesper.FreshFamilyPart_next_sequence_value_1
#print axioms Vesper.FreshFamilyPart_next_sequence_value_2
#print axioms Vesper.FreshFamilyPart_next_sequence_value_0
#print axioms Vesper.FreshFamilyPart_next_sequence_value_Main
