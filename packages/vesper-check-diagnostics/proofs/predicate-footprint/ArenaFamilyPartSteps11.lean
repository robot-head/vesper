import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_enum_fresh_0 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_0$fuel» (m:=Option) (fuel+1) «a» «depth» «info» «p») := by
  intro «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_3; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_2; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_1 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover») («$value3» : «AdtNode»), ArenaResult p («$block_enum_fresh_1$fuel» (m:=Option) (fuel+1) «a» «depth» «info» «p» «$value3») := by
  intro «a» «depth» «info» p «$value3» out q h
  simp only [«$block_enum_fresh_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_5; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_6; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_2 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot4_x» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_2$fuel» (m:=Option) (fuel+1) «$slot4_x» «a» «depth» «info» «p») := by
  intro «$slot4_x» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_1; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_6 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_6$fuel» (m:=Option) (fuel+1) «$slot11_adt» «a» «depth» «info» «p») := by
  intro «$slot11_adt» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_7; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_7 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_7$fuel» (m:=Option) (fuel+1) «$slot11_adt» «a» «depth» «info» «p») := by
  intro «$slot11_adt» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_9; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_9 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_9$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_10; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_11; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_0
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_1
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_2
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_6
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_7
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_9
