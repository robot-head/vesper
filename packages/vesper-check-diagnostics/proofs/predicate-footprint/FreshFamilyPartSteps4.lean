import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_65 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot222_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_65$fuel» (m:=Option) (fuel+1) «$slot222_mark» «a» «p») := by
  intro «$slot222_mark» «a» p out q h
  simp only [«$block_fresh_typed_65$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_0 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («written» : _root_.«UInt32»), FreshPreservesState p («$block_fresh_typed_0$fuel» (m:=Option) (fuel+1) «a» «depth» «p» «written») := by
  intro «a» «depth» p «written» out q h
  simp only [«$block_fresh_typed_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_2; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_1 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_1$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot15_payload» «a» «depth» «p») := by
  intro «$slot10_s» «$slot15_payload» «a» «depth» p out q h
  simp only [«$block_fresh_typed_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_5; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_2 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_2$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_3; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_3 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_3$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_20; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_21; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_4 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_4$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p out q h
  simp only [«$block_fresh_typed_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_6; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_65
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_0
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_1
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_2
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_3
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_4
