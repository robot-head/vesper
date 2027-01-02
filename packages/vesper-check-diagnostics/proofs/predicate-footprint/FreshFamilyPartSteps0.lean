import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_7 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_7$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_14 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_16 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_16$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_15 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_15$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_16; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_13 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover») («$value54» : _root_.«Bool»), FreshPreservesState p («$block_fresh_typed_13$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p» «$value54») := by
  intro «$slot40_tag» «$slot49_item» «a» p «$value54» out q h
  simp only [«$block_fresh_typed_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_14; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_15; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_11 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_11$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_13; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_7
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_14
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_16
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_15
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_13
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_11
