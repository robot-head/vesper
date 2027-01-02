import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_fields_31 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_31$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_32; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_32 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value120» : _root_.«Bool»), PreservesState p («$block_assume_fields_32$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v» «$value120») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» «$value120» out q h
  simp only [«$block_assume_fields_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_33; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_fields_34; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_34 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_34$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_35; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_35 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («$slot74_field» : _root_.«UInt32») («$slot80_item» : «Val») («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_35$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «$slot74_field» «$slot80_item» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_fields_37; exact h) | (apply ih.assume_fields_38; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_fields_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_fields_38 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_38$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_39; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_fields_39 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop59_index» : _root_.«UInt64») («$loop60_bound» : _root_.«UInt64») («$slot16_ty» : _root_.«UInt32») («$slot55_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («depth» : _root_.«UInt64») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_fields_39$fuel» (m:=Option) (fuel+1) «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» «p» «reach» «v») := by
  intro «$loop59_index» «$loop60_bound» «$slot16_ty» «$slot55_no_names» «a» «depth» p «reach» «v» out q h
  simp only [«$block_assume_fields_39$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_fields_41; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_fields_31
#print axioms Vesper.FieldAssumePart_next_assume_fields_32
#print axioms Vesper.FieldAssumePart_next_assume_fields_34
#print axioms Vesper.FieldAssumePart_next_assume_fields_35
#print axioms Vesper.FieldAssumePart_next_assume_fields_38
#print axioms Vesper.FieldAssumePart_next_assume_fields_39
