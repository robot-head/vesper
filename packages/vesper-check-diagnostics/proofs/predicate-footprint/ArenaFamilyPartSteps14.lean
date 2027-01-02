import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_enum_fresh_28 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot131_held» : «Val») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_28$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_29; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_29 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot131_held» : «Val») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_29$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot131_held» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_29$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_31; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_31 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_31$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_20; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_32 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_32$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_17; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_Main (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover») («info» : «EnumInfo») («depth» : _root_.«UInt64»), ArenaResult p («enum_fresh$fuel» (m:=Option) (fuel+1) «a» «p» «info» «depth») := by
  intro «a» p «info» «depth» out q h
  simp only [«enum_fresh$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_0; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_val_1 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («p» : «Prover»), ArenaResult p («$block_fresh_val_1$fuel» (m:=Option) (fuel+1) «p») := by
  intro p out q h
  simp only [«$block_fresh_val_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_28
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_29
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_31
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_32
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_Main
#print axioms Vesper.ArenaFamilyPart_next_fresh_val_1
