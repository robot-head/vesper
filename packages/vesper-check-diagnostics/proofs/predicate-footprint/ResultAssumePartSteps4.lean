import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_6 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_6$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_9; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_5 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_5$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_6; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_3 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («$value3» : _root_.«Bool»), PreservesState p («$block_assume_result_3$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written» «$value3») := by
  intro «a» «old» p «reach» «v» «written» «$value3» out q h
  simp only [«$block_assume_result_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_5; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_1 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_1$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_3; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_2 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_2$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_3; exact h) | rfl) | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_0 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_0$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_2; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_6
#print axioms Vesper.ResultAssumePart_next_assume_result_5
#print axioms Vesper.ResultAssumePart_next_assume_result_3
#print axioms Vesper.ResultAssumePart_next_assume_result_1
#print axioms Vesper.ResultAssumePart_next_assume_result_2
#print axioms Vesper.ResultAssumePart_next_assume_result_0
