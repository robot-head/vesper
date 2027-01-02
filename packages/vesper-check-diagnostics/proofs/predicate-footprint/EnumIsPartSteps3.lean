import EnumIsPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIsPart_next_enum_is_4 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value23» : «Term»), PreservesState p («$block_enum_is_4$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v» «$value23») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» p «scrutinee» «v» «$value23» out q h
  simp only [«$block_enum_is_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_9; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_5 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot24_$try11» : «Term») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_5$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot24_$try11» «$slot2_lit» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot24_$try11» «$slot2_lit» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_4; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_8 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value36» : _root_.«UInt64»), PreservesState p («$block_enum_is_8$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v» «$value36») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» p «scrutinee» «v» «$value36» out q h
  simp only [«$block_enum_is_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_14; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_13; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_9 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («$slot37_$try12» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_9$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «$slot37_$try12» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «$slot37_$try12» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_8; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_12 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64») («$value51» : _root_.«UInt64»), PreservesState p («$block_enum_is_12$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «a» «count» «p» «scrutinee» «v» «$value51») := by
  intro «$loop6_index» «$loop7_bound» «a» «count» p «scrutinee» «v» «$value51» out q h
  simp only [«$block_enum_is_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_16; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_13 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot52_$try13» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_13$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot52_$try13» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot52_$try13» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_12; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.EnumIsPart_next_enum_is_4
#print axioms Vesper.EnumIsPart_next_enum_is_5
#print axioms Vesper.EnumIsPart_next_enum_is_8
#print axioms Vesper.EnumIsPart_next_enum_is_9
#print axioms Vesper.EnumIsPart_next_enum_is_12
#print axioms Vesper.EnumIsPart_next_enum_is_13
