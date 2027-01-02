import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_7 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_7$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem check_next_check_21 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («$value53» : _root_.«UInt64»), PreservesState p («$block_check_21$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «$value53») := by
  intro «a» p «reach» «$value53» out q h
  simp only [«$block_check_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem check_next_check_22 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot54_w» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_check_22$fuel» (m:=Option) (fuel+1) «$slot54_w» «a» «p» «reach») := by
  intro «$slot54_w» «a» p «reach» out q h
  simp only [«$block_check_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_21; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_23 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_23$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem check_next_check_18 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64»), PreservesState p («$block_check_18$fuel» (m:=Option) (fuel+1) «$slot46_goal» «a» «p» «reach») := by
  intro «$slot46_goal» «a» p «reach» out q h
  simp only [«$block_check_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_22; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_23; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_32 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_32$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_7
#print axioms Vesper.check_next_check_21
#print axioms Vesper.check_next_check_22
#print axioms Vesper.check_next_check_23
#print axioms Vesper.check_next_check_18
#print axioms Vesper.check_next_check_32
