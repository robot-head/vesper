import BoxCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem BoxCheckPart_next_check_box_9 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_9$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_10; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_7 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value30» : _root_.«Bool»), PreservesState p («$block_check_box_7$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v» «$value30») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» «$value30» out q h
  simp only [«$block_check_box_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_8; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_box_9; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_5 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_5$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_7; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_6 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_6$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_7; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_3 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_3$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_5; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_box_6; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_2 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («$slot16_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_box_2$fuel» (m:=Option) (fuel+1) «$slot16_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot16_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_box_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_3; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.BoxCheckPart_next_check_box_9
#print axioms Vesper.BoxCheckPart_next_check_box_7
#print axioms Vesper.BoxCheckPart_next_check_box_5
#print axioms Vesper.BoxCheckPart_next_check_box_6
#print axioms Vesper.BoxCheckPart_next_check_box_3
#print axioms Vesper.BoxCheckPart_next_check_box_2
