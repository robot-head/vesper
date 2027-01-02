import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_54 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_54$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_54$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_56; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_57; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_56 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_56$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_56$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_58; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_57 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_57$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_57$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_58; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_58 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value204» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_58$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p» «$value204») := by
  intro «$slot5_ty» «a» «depth» p «$value204» out q h
  simp only [«$block_fresh_typed_58$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_59; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_60; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_60 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_60$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_60$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_61; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_61 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_61$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «depth» «p») := by
  intro «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_61$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_63; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_54
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_56
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_57
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_58
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_60
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_61
