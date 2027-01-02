import CheckCommonSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem check_next_check_41 (fuel : Nat) (_ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_41$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_41$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem check_next_check_39 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («p» : «Prover») («pred» : «Pred») («start» : _root_.«UInt32»), PreservesState p («$block_check_39$fuel» (m:=Option) (fuel+1) «a» «end» «p» «pred» «start») := by
  intro «a» «end» p «pred» «start» out q h
  simp only [«$block_check_39$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_41; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_47 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_47$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_47$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_41; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_45 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_45$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_47; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_46 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_46$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_47; exact h) | rfl) | (cases h; rfl)

theorem check_next_check_44 (fuel : Nat) (ih : CheckPredCommon fuel) : ∀ («a» : «Ast») («p» : «Prover») («$value135» : _root_.«Bool»), PreservesState p («$block_check_44$fuel» (m:=Option) (fuel+1) «a» «p» «$value135») := by
  intro «a» p «$value135» out q h
  simp only [«$block_check_44$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_45; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_46; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.check_next_check_41
#print axioms Vesper.check_next_check_39
#print axioms Vesper.check_next_check_47
#print axioms Vesper.check_next_check_45
#print axioms Vesper.check_next_check_46
#print axioms Vesper.check_next_check_44
