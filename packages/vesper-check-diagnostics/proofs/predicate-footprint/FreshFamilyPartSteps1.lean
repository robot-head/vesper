import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_12 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_12$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_13; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_26 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_26$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_28 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_28$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «p») := by
  intro «$slot5_ty» «a» p out q h
  simp only [«$block_fresh_typed_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply _ih.sequence_value_Main; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_27 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_27$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «p») := by
  intro «$slot5_ty» «a» p out q h
  simp only [«$block_fresh_typed_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_28; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_23 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_23$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» p out q h
  simp only [«$block_fresh_typed_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_26; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_27; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_37 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_37$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_12
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_26
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_28
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_27
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_23
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_37
