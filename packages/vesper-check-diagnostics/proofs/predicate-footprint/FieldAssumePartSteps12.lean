import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_44 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («$value154» : _root_.«Bool»), PreservesState p («$block_assume_option_44$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p» «$value154») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p «$value154» out q h
  simp only [«$block_assume_option_44$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_45; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_46; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_43 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot65_pred» : «Pred») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_43$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot65_pred» «a» «old» p out q h
  simp only [«$block_assume_option_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_44; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_33 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_option_33$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_option_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_29 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_option_29$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_option_29$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_9 (fuel : Nat) (_ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_option_9$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_option_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_0 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_0$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_2; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_44
#print axioms Vesper.FieldAssumePart_next_assume_option_43
#print axioms Vesper.FieldAssumePart_next_assume_option_33
#print axioms Vesper.FieldAssumePart_next_assume_option_29
#print axioms Vesper.FieldAssumePart_next_assume_option_9
#print axioms Vesper.FieldAssumePart_next_assume_option_0
