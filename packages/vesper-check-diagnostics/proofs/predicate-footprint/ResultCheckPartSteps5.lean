import ResultCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultCheckPart_next_check_result_Main (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check_result$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «written» «old» «start» «end») := by
  intro «a» p «reach» «v» «written» «old» «start» «end» out q h
  simp only [«check_result$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultCheckPart_next_check_result_Main
