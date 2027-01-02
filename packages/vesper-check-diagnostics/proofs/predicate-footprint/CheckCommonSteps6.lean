import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_3 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val») («$value3» : _root_.«Bool»), PreservesState p («$block_check_3$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value» «$value3») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» «$value3» out q h
  simp only [«$block_check_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_7; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_8; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_1 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_1$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_3; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_6 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val») («$value7» : _root_.«Bool»), PreservesState p («$block_check_6$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value» «$value7») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» «$value7» out q h
  simp only [«$block_check_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_3; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_4 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_4$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_4$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_6; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_5 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_5$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_6; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_2 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («value» : «Val»), PreservesState p («$block_check_2$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «pred» «reach» «start» «value») := by
  intro «a» «end» «old» p «pred» «reach» «start» «value» out q h
  simp only [«$block_check_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_5; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_3
#print axioms Vesper.check_next_check_1
#print axioms Vesper.check_next_check_6
#print axioms Vesper.check_next_check_4
#print axioms Vesper.check_next_check_5
#print axioms Vesper.check_next_check_2
