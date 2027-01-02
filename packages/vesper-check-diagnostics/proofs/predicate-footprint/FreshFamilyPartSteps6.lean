import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_21 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_21$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_19; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_24 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_24$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_25; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_25 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_25$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_31; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_32; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_31 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_31$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_34; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_35; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_32 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_32$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_33; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_33 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_33$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_52; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_53; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_21
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_24
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_25
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_31
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_32
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_33
