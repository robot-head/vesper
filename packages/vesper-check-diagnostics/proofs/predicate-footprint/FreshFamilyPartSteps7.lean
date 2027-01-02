import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_34 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_34$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_36; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_35 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_35$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_36; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_36 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value121» : _root_.«Bool»), FreshPreservesState p («$block_fresh_typed_36$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p» «$value121») := by
  intro «$slot5_ty» «a» «depth» p «$value121» out q h
  simp only [«$block_fresh_typed_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_37; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_38; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_38 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_38$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_39; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_39 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_39$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p
  exact fresh_result_children_succ fuel «$slot5_ty» «a» «depth» p ih.fresh_typed_Main ih.fresh_typed_41 ih.fresh_typed_42

theorem FreshFamilyPart_next_fresh_typed_53 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_53$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_53$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_54; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_34
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_35
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_36
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_38
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_39
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_53
