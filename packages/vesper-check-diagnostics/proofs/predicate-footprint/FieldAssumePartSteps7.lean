import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_fields_13 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_13$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_14; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_14 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot16_ty» : _root_.«UInt32») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_14$fuel» (m:=Option) (fuel+1) «$slot16_ty» «a» «depth» «p» «reach» «v») := by
  intro «$slot16_ty» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_16; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_16 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_16$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_18; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_17; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_17 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_17$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_19; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_20; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_20 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («$slot85_pred» : «Pred») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_20$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_21; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_21 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («$slot85_pred» : «Pred») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_21$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_23; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_24; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_fields_13
#print axioms Vesper.FieldAssumePart_next_assume_fields_14
#print axioms Vesper.FieldAssumePart_next_assume_fields_16
#print axioms Vesper.FieldAssumePart_next_assume_fields_17
#print axioms Vesper.FieldAssumePart_next_assume_fields_20
#print axioms Vesper.FieldAssumePart_next_assume_fields_21
