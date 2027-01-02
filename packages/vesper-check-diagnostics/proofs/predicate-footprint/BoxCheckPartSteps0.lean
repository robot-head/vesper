import BoxCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem BoxCheckPart_next_check_box_1 (fuel : Nat) (_ih : BoxCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_box_1$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_box_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem BoxCheckPart_next_check_box_11 (fuel : Nat) (_ih : BoxCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_box_11$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_box_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem BoxCheckPart_next_check_box_13 (fuel : Nat) (_ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_13$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_13$fuel»,pure,Bind.bind,Option.bind] at h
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

theorem BoxCheckPart_next_check_box_12 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_12$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_13; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_10 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value35» : _root_.«Bool»), PreservesState p («$block_check_box_10$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v» «$value35») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» «$value35» out q h
  simp only [«$block_check_box_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_11; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_box_12; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_8 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_8$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_10; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.BoxCheckPart_next_check_box_1
#print axioms Vesper.BoxCheckPart_next_check_box_11
#print axioms Vesper.BoxCheckPart_next_check_box_13
#print axioms Vesper.BoxCheckPart_next_check_box_12
#print axioms Vesper.BoxCheckPart_next_check_box_10
#print axioms Vesper.BoxCheckPart_next_check_box_8
