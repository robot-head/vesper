import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_34 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_34$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_36; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_35 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_35$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_36; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_36 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value121» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_36$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p» «$value121») := by
  intro «$slot5_ty» «a» «depth» p «$value121» out q h
  simp only [«$block_fresh_typed_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_37; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_38; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_38 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_38$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_39; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_39 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_39$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p
  exact arena_result_children_succ fuel «$slot5_ty» «a» «depth» p ih.fresh_typed_Main ih.fresh_val_Main ih.fresh_typed_41 ih.fresh_typed_42

theorem ArenaFamilyPart_next_fresh_typed_53 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_53$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_53$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_54; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_34
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_35
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_36
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_38
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_39
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_53
