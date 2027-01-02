import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_enum_fresh_10 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_10$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_12; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_fresh_13; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_val_Main; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_11 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_11$fuel» (m:=Option) (fuel+1) «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_17; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_13 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («$slot50_tag» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_13$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_14; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_14 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («$slot50_tag» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_14$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «$slot50_tag» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_16; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_16 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop35_index» : _root_.«UInt64») («$loop36_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot25_count» : _root_.«UInt64») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_16$fuel» (m:=Option) (fuel+1) «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop35_index» «$loop36_bound» «$slot11_adt» «$slot25_count» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_9; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_enum_fresh_17 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), FreshPreservesState p («$block_enum_fresh_17$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p out q h
  simp only [«$block_enum_fresh_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_fresh_19; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_fresh_18; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_10
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_11
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_13
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_14
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_16
#print axioms Vesper.FreshFamilyPart_next_enum_fresh_17
