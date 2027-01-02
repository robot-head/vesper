import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_5 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_5$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p out q h
  simp only [«$block_fresh_typed_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_6; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_6 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («$value24» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_6$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p» «$value24») := by
  intro «$slot15_payload» «a» «depth» p «$value24» out q h
  simp only [«$block_fresh_typed_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_7; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_8; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_8 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_8$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p out q h
  simp only [«$block_fresh_typed_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_9; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_9 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot15_payload» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_9$fuel» (m:=Option) (fuel+1) «$slot15_payload» «a» «depth» «p») := by
  intro «$slot15_payload» «a» «depth» p
  exact arena_option_child_succ fuel «$slot15_payload» «a» «depth» p ih.fresh_typed_Main ih.fresh_val_Main ih.fresh_typed_11 ih.fresh_typed_12

theorem ArenaFamilyPart_next_fresh_typed_19 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_19$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «depth» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» «depth» p out q h
  simp only [«$block_fresh_typed_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_23; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_24; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_20 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot78_info» : «EnumInfo») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover»), ArenaResult p («$block_fresh_typed_20$fuel» (m:=Option) (fuel+1) «$slot78_info» «a» «depth» «p») := by
  intro «$slot78_info» «a» «depth» p out q h
  simp only [«$block_fresh_typed_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply arena_trans_rev
    · first | (cases h; exact arena_unchanged rfl rfl rfl)
    · apply arena_result_pair (ih.enum_fresh_Main _ _ _ _)
      assumption

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_5
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_6
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_8
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_9
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_19
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_20
