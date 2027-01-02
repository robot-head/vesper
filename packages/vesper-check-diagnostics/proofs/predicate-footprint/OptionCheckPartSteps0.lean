import OptionCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem OptionCheckPart_next_check_option_1 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_1$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (ResultCheck_check_result _ _ _ _ _ _ _ _ _)
      assumption

theorem OptionCheckPart_next_check_option_5 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_5$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (BoxCheck_check_box _ _ _ _ _ _ _ _ _)
      assumption

theorem OptionCheckPart_next_check_option_13 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_13$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_option_13$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem OptionCheckPart_next_check_option_21 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («start» : _root_.«UInt32») («v» : «Val») («$value86» : _root_.«UInt64»), PreservesState p («$block_check_option_21$fuel» (m:=Option) (fuel+1) «$slot55_pred» «a» «end» «old» «p» «start» «v» «$value86») := by
  intro «$slot55_pred» «a» «end» «old» p «start» «v» «$value86» out q h
  simp only [«$block_check_option_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (cases h; rfl)
    · apply state_pair_result (CheckPredCommon_check _ _ _ _ _ _ _ _ _)
      assumption

theorem OptionCheckPart_next_check_option_22 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («$slot87_r» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_22$fuel» (m:=Option) (fuel+1) «$slot55_pred» «$slot87_r» «a» «end» «old» «p» «start» «v») := by
  intro «$slot55_pred» «$slot87_r» «a» «end» «old» p «start» «v» out q h
  simp only [«$block_check_option_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_21; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_23 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_23$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_option_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.OptionCheckPart_next_check_option_1
#print axioms Vesper.OptionCheckPart_next_check_option_5
#print axioms Vesper.OptionCheckPart_next_check_option_13
#print axioms Vesper.OptionCheckPart_next_check_option_21
#print axioms Vesper.OptionCheckPart_next_check_option_22
#print axioms Vesper.OptionCheckPart_next_check_option_23
