import EnumIsPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIsPart_next_enum_is_10 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_10$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_14 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_6 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_6$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_19 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_19$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «p») := by
  intro «$slot2_lit» «a» p out q h
  simp only [«$block_enum_is_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_28 (fuel : Nat) (ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover») («$value105» : _root_.«UInt64»), PreservesState p («$block_enum_is_28$fuel» (m:=Option) (fuel+1) «a» «p» «$value105») := by
  intro «a» p «$value105» out q h
  simp only [«$block_enum_is_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_19; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_29 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot106_$try16» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_29$fuel» (m:=Option) (fuel+1) «$slot106_$try16» «a» «p») := by
  intro «$slot106_$try16» «a» p out q h
  simp only [«$block_enum_is_29$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_28; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.EnumIsPart_next_enum_is_10
#print axioms Vesper.EnumIsPart_next_enum_is_14
#print axioms Vesper.EnumIsPart_next_enum_is_6
#print axioms Vesper.EnumIsPart_next_enum_is_19
#print axioms Vesper.EnumIsPart_next_enum_is_28
#print axioms Vesper.EnumIsPart_next_enum_is_29
