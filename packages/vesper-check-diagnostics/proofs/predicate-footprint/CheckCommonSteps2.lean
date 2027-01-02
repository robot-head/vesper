import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_42 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_42$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_44; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_43 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_43$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_44; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_40 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_40$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_40$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_42; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_43; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_38 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32») («$value110» : _root_.«Bool»), PreservesState p («$block_check_38$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start» «$value110») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» «$value110» out q h
  simp only [«$block_check_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_39; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_40; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_36 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_36$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_38; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_37 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («$slot80_verdict» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_37$fuel» (m:=Option) (fuel+1) «$slot80_verdict» «a» «end» «p» «pred» «start») := by
  intro «$slot80_verdict» «a» «end» p «pred» «start» out q h
  simp only [«$block_check_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_38; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_42
#print axioms Vesper.check_next_check_43
#print axioms Vesper.check_next_check_40
#print axioms Vesper.check_next_check_38
#print axioms Vesper.check_next_check_36
#print axioms Vesper.check_next_check_37
