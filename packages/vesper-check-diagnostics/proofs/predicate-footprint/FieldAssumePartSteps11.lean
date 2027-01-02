import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_45 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_option_45$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_option_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_49 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_option_49$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_option_49$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_51 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_51$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_51$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (AssumePredCommon_assume_pred _ _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_option_50 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_50$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_50$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_51; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_47 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_47$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_47$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_49; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_50; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_46 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_46$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_47; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_45
#print axioms Vesper.FieldAssumePart_next_assume_option_49
#print axioms Vesper.FieldAssumePart_next_assume_option_51
#print axioms Vesper.FieldAssumePart_next_assume_option_50
#print axioms Vesper.FieldAssumePart_next_assume_option_47
#print axioms Vesper.FieldAssumePart_next_assume_option_46
