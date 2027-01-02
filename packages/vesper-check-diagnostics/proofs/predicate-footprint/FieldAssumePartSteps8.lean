import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_fields_23 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («$slot85_pred» : «Pred») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_23$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «$slot85_pred» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_fields_25; exact h) | (cases h; rfl)
    · apply state_pair_result (AssumePredCommon_assume_pred _ _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_fields_24 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_24$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_25; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_25 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value101» : _root_.«Bool»), PreservesState p («$block_assume_fields_25$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v» «$value101») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» «$value101» out q h
  simp only [«$block_assume_fields_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_26; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_27; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_27 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_27$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_28; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_28 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_28$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_30; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_31; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_30 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_30$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_fields_32; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_option_Main _ _ _ _ _ _)
      assumption

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_fields_23
#print axioms Vesper.FieldAssumePart_next_assume_fields_24
#print axioms Vesper.FieldAssumePart_next_assume_fields_25
#print axioms Vesper.FieldAssumePart_next_assume_fields_27
#print axioms Vesper.FieldAssumePart_next_assume_fields_28
#print axioms Vesper.FieldAssumePart_next_assume_fields_30
