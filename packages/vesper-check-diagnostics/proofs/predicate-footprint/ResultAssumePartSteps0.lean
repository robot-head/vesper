import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_4 (fuel : Nat) (_ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_result_4$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_result_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_10 (fuel : Nat) (_ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_result_10$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_result_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_29 (fuel : Nat) (_ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_result_29$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_result_29$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_24 (fuel : Nat) (_ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_result_24$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_result_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_14 (fuel : Nat) (_ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_assume_result_14$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_assume_result_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem ResultAssumePart_next_assume_result_12 (fuel : Nat) (ih : ResultAssume fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_result_12$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» «p» «reach» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_result_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_14; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_result_13; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_4
#print axioms Vesper.ResultAssumePart_next_assume_result_10
#print axioms Vesper.ResultAssumePart_next_assume_result_29
#print axioms Vesper.ResultAssumePart_next_assume_result_24
#print axioms Vesper.ResultAssumePart_next_assume_result_14
#print axioms Vesper.ResultAssumePart_next_assume_result_12
