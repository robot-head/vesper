import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_26 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_26$fuel» (m:=Option) (fuel+1) «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start») := by
  intro «$slot46_goal» «$slot80_verdict» «a» «end» p «pred» «reach» «start» out q h
  simp only [«$block_check_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_28; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_27 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_27$fuel» (m:=Option) (fuel+1) «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start») := by
  intro «$slot46_goal» «$slot80_verdict» «a» «end» p «pred» «reach» «start» out q h
  simp only [«$block_check_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_28; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_20 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_20$fuel» (m:=Option) (fuel+1) «$slot46_goal» «a» «end» «p» «pred» «reach» «start») := by
  intro goal a finish p pred reach start out q h
  let r := prove_under_within p.ctx reach goal 65536 1048576
  let p' : Prover := {p with ctx:=r.2}
  change (if (r.1 == 2) then «$block_check_26$fuel» (m:=Option) fuel goal r.1 a finish p' pred reach start else «$block_check_27$fuel» (m:=Option) fuel goal r.1 a finish p' pred reach start) = some (out,q) at h
  by_cases hv : r.1 = 2
  · simp only [hv,beq_self_eq_true,ite_true] at h
    exact (ih.check_26 goal 2 a finish p' pred reach start out q h).trans (show encoderProtected p' = encoderProtected p from rfl)
  · simp only [beq_eq_false_iff_ne.mpr hv,Bool.false_eq_true,ite_false] at h
    exact (ih.check_27 goal r.1 a finish p' pred reach start out q h).trans (show encoderProtected p' = encoderProtected p from rfl)

theorem check_next_check_19 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_19$fuel» (m:=Option) (fuel+1) «$slot46_goal» «a» «end» «p» «pred» «reach» «start») := by
  intro «$slot46_goal» «a» «end» p «pred» «reach» «start» out q h
  simp only [«$block_check_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_20; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_14 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («$value35» : «Term»), PreservesState p («$block_check_14$fuel» (m:=Option) (fuel+1) «a» «end» «p» «pred» «reach» «start» «$value35») := by
  intro «a» «end» p «pred» «reach» «start» «$value35» out q h
  simp only [«$block_check_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_18; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_19; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_15 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot36_t» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_15$fuel» (m:=Option) (fuel+1) «$slot36_t» «a» «end» «p» «pred» «reach» «start») := by
  intro «$slot36_t» «a» «end» p «pred» «reach» «start» out q h
  simp only [«$block_check_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_14; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_26
#print axioms Vesper.check_next_check_27
#print axioms Vesper.check_next_check_20
#print axioms Vesper.check_next_check_19
#print axioms Vesper.check_next_check_14
#print axioms Vesper.check_next_check_15
