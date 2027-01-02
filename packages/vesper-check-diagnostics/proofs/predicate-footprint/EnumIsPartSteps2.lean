import EnumIsPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIsPart_next_enum_is_22 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_22$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_17 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_17$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «p» «scrutinee» «v») := by
  intro «$slot2_lit» «a» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_21; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_22; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_18 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_18$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «p») := by
  intro «$slot2_lit» «a» p out q h
  simp only [«$block_enum_is_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_19; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_3 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_3$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «count» «p» «scrutinee» «v») := by
  intro «$slot2_lit» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_17; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_18; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_1 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_1$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_3; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_2; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_2 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_2$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_6; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_5; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.EnumIsPart_next_enum_is_22
#print axioms Vesper.EnumIsPart_next_enum_is_17
#print axioms Vesper.EnumIsPart_next_enum_is_18
#print axioms Vesper.EnumIsPart_next_enum_is_3
#print axioms Vesper.EnumIsPart_next_enum_is_1
#print axioms Vesper.EnumIsPart_next_enum_is_2
