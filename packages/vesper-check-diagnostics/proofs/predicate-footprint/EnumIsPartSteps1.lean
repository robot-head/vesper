import EnumIsPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem EnumIsPart_next_enum_is_30 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_30$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_24 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («$value91» : _root_.«UInt64»), PreservesState p («$block_enum_is_24$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «p» «$value91») := by
  intro «$slot2_lit» «a» p «$value91» out q h
  simp only [«$block_enum_is_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_29; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_30; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_25 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («$slot92_$try15» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_25$fuel» (m:=Option) (fuel+1) «$slot2_lit» «$slot92_$try15» «a» «p») := by
  intro «$slot2_lit» «$slot92_$try15» «a» p out q h
  simp only [«$block_enum_is_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_24; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_26 (fuel : Nat) (_ih : EnumIs fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_26$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_is_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem EnumIsPart_next_enum_is_20 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («$value78» : «Term»), PreservesState p («$block_enum_is_20$fuel» (m:=Option) (fuel+1) «$slot2_lit» «a» «p» «$value78») := by
  intro «$slot2_lit» «a» p «$value78» out q h
  simp only [«$block_enum_is_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_25; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.enum_is_26; exact h) | rfl) | (cases h; rfl)

theorem EnumIsPart_next_enum_is_21 (fuel : Nat) (ih : EnumIs fuel) : ∀ («$slot2_lit» : _root_.«UInt64») («$slot79_$try14» : «Term») («a» : «Ast») («p» : «Prover»), PreservesState p («$block_enum_is_21$fuel» (m:=Option) (fuel+1) «$slot2_lit» «$slot79_$try14» «a» «p») := by
  intro «$slot2_lit» «$slot79_$try14» «a» p out q h
  simp only [«$block_enum_is_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.enum_is_20; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.EnumIsPart_next_enum_is_30
#print axioms Vesper.EnumIsPart_next_enum_is_24
#print axioms Vesper.EnumIsPart_next_enum_is_25
#print axioms Vesper.EnumIsPart_next_enum_is_26
#print axioms Vesper.EnumIsPart_next_enum_is_20
#print axioms Vesper.EnumIsPart_next_enum_is_21
