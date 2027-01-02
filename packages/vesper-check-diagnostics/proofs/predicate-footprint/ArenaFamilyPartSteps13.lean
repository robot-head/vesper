import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_enum_fresh_18 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_18$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_20; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_20 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_20$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_21; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_22; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_21 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_21$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_25; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_24; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_22 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_22$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_32; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_23 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover») («$value109» : «FieldNode»), ArenaResult p («$block_enum_fresh_23$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p» «$value109») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p «$value109» out q h
  simp only [«$block_enum_fresh_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply arena_trans_rev
    · first | (apply ih.enum_fresh_27; exact h) | (apply ih.enum_fresh_28; exact h) | (cases h; exact arena_unchanged rfl rfl rfl)
    · apply arena_result_pair (ih.fresh_typed_Main _ _ _ _)
      assumption

theorem ArenaFamilyPart_next_enum_fresh_24 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot110_x» : «FieldNode») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_24$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot110_x» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot110_x» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_23; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_18
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_20
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_21
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_22
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_23
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_24
