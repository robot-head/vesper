import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_34 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_34$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_36; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_37; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_33 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_33$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_34; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_31 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_31$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_32; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_33; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_29 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32»), PreservesState p («$block_check_29$fuel» (m:=Option) (fuel+1) «$slot46_goal» «a» «end» «p» «pred» «reach» «start») := by
  intro goal a finish p pred reach start out q h
  let r := prove_under_within p.ctx reach goal 65536 8388608
  let p' : Prover := {p with ctx:=r.2}
  change «$block_check_31$fuel» (m:=Option) fuel r.1 a finish p' pred start = some (out,q) at h
  exact (ih.check_31 r.1 a finish p' pred start out q h).trans (show encoderProtected p' = encoderProtected p from rfl)

theorem check_next_check_30 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_30$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_31; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_28 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot46_goal» : «Term») («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («$value85» : _root_.«Bool»), PreservesState p («$block_check_28$fuel» (m:=Option) (fuel+1) «$slot46_goal» «$slot80_verdict» «a» «end» «p» «pred» «reach» «start» «$value85») := by
  intro «$slot46_goal» «$slot80_verdict» «a» «end» p «pred» «reach» «start» «$value85» out q h
  simp only [«$block_check_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_29; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_30; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_34
#print axioms Vesper.check_next_check_33
#print axioms Vesper.check_next_check_31
#print axioms Vesper.check_next_check_29
#print axioms Vesper.check_next_check_30
#print axioms Vesper.check_next_check_28
