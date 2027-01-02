import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_16 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_16$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_16$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem check_next_check_13 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_13$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.check_15; exact h) | (apply ih.check_16; exact h) | (cases h; rfl)
    · apply state_pair_result (PredCommon_encode_pred _ _ _ _ _ _)
      assumption

theorem check_next_check_11 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_11$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_13; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_12 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_12$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_13; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_9 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_9$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_11; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_12; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_8 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_8$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_9; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_16
#print axioms Vesper.check_next_check_13
#print axioms Vesper.check_next_check_11
#print axioms Vesper.check_next_check_12
#print axioms Vesper.check_next_check_9
#print axioms Vesper.check_next_check_8
