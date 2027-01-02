import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_39 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_39$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» p out q h
  simp only [«$block_assume_option_39$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_40; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_40 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_40$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» p out q h
  simp only [«$block_assume_option_40$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_43; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_42; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_42 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_42$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_option_44; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_option_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_option_Main (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)), PreservesState p («assume_option$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «written» «old») := by
  intro «a» p «reach» «v» «written» «old» out q h
  simp only [«assume_option$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_0; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_8 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_enum_8$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_enum_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_30 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_enum_30$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_enum_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_39
#print axioms Vesper.FieldAssumePart_next_assume_option_40
#print axioms Vesper.FieldAssumePart_next_assume_option_42
#print axioms Vesper.FieldAssumePart_next_assume_option_Main
#print axioms Vesper.FieldAssumePart_next_assume_enum_8
#print axioms Vesper.FieldAssumePart_next_assume_enum_30
