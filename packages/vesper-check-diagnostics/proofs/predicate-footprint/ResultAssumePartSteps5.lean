import ResultAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultAssumePart_next_assume_result_Main (fuel : Nat) (ih : ResultAssume fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)), PreservesState p («assume_result$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «written» «old») := by
  intro «a» p «reach» «v» «written» «old» out q h
  simp only [«assume_result$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_result_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultAssumePart_next_assume_result_Main
