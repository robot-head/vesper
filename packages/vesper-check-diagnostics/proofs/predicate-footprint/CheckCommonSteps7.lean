import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_0 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_0$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_2; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_Main (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («pred» : «Pred») («value» : «Val») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «pred» «value» «old» «start» «end») := by
  intro «a» p «reach» «pred» «value» «old» «start» «end» out q h
  simp only [«check$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_0
#print axioms Vesper.check_next_check_Main
