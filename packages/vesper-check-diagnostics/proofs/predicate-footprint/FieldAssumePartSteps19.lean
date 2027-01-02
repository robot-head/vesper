import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_3 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_enum_3$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_enum_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_0 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («info» : «EnumInfo») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_0$fuel» (m:=Option) (fuel+1) «a» «info» «p» «reach» «v») := by
  intro «a» «info» p «reach» «v» out q h
  simp only [«$block_assume_enum_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_3; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_2; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_1 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value3» : «AdtNode»), PreservesState p («$block_assume_enum_1$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «$value3») := by
  intro «a» p «reach» «v» «$value3» out q h
  simp only [«$block_assume_enum_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_5; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_6; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_2 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot4_x» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_2$fuel» (m:=Option) (fuel+1) «$slot4_x» «a» «p» «reach» «v») := by
  intro «$slot4_x» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_1; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_5 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_adt» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_5$fuel» (m:=Option) (fuel+1) «$slot14_adt» «a» «p» «reach» «v») := by
  intro «$slot14_adt» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_7; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_6 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot14_adt» : «AdtNode») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_6$fuel» (m:=Option) (fuel+1) «$slot14_adt» «a» «p» «reach» «v») := by
  intro «$slot14_adt» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_7; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_3
#print axioms Vesper.FieldAssumePart_next_assume_enum_0
#print axioms Vesper.FieldAssumePart_next_assume_enum_1
#print axioms Vesper.FieldAssumePart_next_assume_enum_2
#print axioms Vesper.FieldAssumePart_next_assume_enum_5
#print axioms Vesper.FieldAssumePart_next_assume_enum_6
