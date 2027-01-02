import EnumIsPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIsPart_next_enum_is_16 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$loop6_index» : _root_.«UInt64») («$loop7_bound» : _root_.«UInt64») («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_16$fuel» (m:=Option) (fuel+1) «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» «p» «scrutinee» «v») := by
  intro «$loop6_index» «$loop7_bound» «$slot2_lit» «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_1; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_0 (fuel : Nat) (ih : EnumIs fuel) : ∀ («a» : «Ast») («count» : _root_.«UInt64») («p» : «Prover») («scrutinee» : «Val») («v» : _root_.«UInt64»), PreservesState p («$block_enum_is_0$fuel» (m:=Option) (fuel+1) «a» «count» «p» «scrutinee» «v») := by
  intro «a» «count» p «scrutinee» «v» out q h
  simp only [«$block_enum_is_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_1; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_Main (fuel : Nat) (ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover») («scrutinee» : «Val») («count» : _root_.«UInt64») («v» : _root_.«UInt64»), PreservesState p («enum_is$fuel» (m:=Option) (fuel+1) «a» «p» «scrutinee» «count» «v») := by
  intro «a» p «scrutinee» «count» «v» out q h
  simp only [«enum_is$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.EnumIsPart_next_enum_is_16
#print axioms Vesper.EnumIsPart_next_enum_is_0
#print axioms Vesper.EnumIsPart_next_enum_is_Main
