import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_enum_fresh_10 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_10$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro i bound adt count mark a depth info p
  change ArenaResult p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (tag,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      if tag.kind == 5 then «$block_enum_fresh_12$fuel» (m:=Option) fuel mark a p0
      else «$block_enum_fresh_13$fuel» (m:=Option) fuel i bound adt count mark tag a depth info p0)
  refine arena_tag_projected_bind p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun tag p0 => if tag.kind == 5 then «$block_enum_fresh_12$fuel» (m:=Option) fuel mark a p0 else «$block_enum_fresh_13$fuel» (m:=Option) fuel i bound adt count mark tag a depth info p0) (ih.fresh_val_Main p (shape 0 1)) ?_
  intro tag p0
  by_cases h : tag.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.enum_fresh_12 mark a p0
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.enum_fresh_13 i bound adt count mark tag a depth info p0

theorem ArenaFamilyPart_next_enum_fresh_11 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_11$fuel» (m:=Option) (fuel+1) «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_17; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_13 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («$slot50_tag» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_13$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_14; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_14 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («$slot50_tag» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_14$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_16; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_16 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_16$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_9; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_17 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), ArenaResult p («$block_enum_fresh_17$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_19; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.enum_fresh_18; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_10
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_11
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_13
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_14
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_16
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_17
