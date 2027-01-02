import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_fields_5 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_5$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_9; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_10; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_6 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot23_info» : «EnumInfo») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_6$fuel» (m:=Option) (fuel+1) «$slot23_info» «a» «p» «reach» «v») := by
  intro «$slot23_info» «a» p «reach» «v» out q h
  simp only [«$block_assume_fields_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (ih.assume_enum_Main _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_fields_7 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_7$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_5; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_9 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_9$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_11; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_10 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_10$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_11; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_11 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value39» : _root_.«Bool»), PreservesState p («$block_assume_fields_11$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v» «$value39») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» «$value39» out q h
  simp only [«$block_assume_fields_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_12; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_13; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_fields_5
#print axioms Vesper.FieldAssumePart_next_assume_fields_6
#print axioms Vesper.FieldAssumePart_next_assume_fields_7
#print axioms Vesper.FieldAssumePart_next_assume_fields_9
#print axioms Vesper.FieldAssumePart_next_assume_fields_10
#print axioms Vesper.FieldAssumePart_next_assume_fields_11
