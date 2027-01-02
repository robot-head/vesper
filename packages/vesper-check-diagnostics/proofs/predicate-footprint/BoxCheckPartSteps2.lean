import BoxCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem BoxCheckPart_next_check_box_0 (fuel : Nat) (ih : BoxCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_box_0$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_box_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_box_2; exact h) | rfl) | (cases h; rfl)

theorem BoxCheckPart_next_check_box_Main (fuel : Nat) (ih : BoxCheck fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («start» : _root_.«UInt32») («end» : _root_.«UInt32»), PreservesState p («check_box$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «written» «old» «start» «end») := by
  intro «a» p «reach» «v» «written» «old» «start» «end» out q h
  simp only [«check_box$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_box_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.BoxCheckPart_next_check_box_0
#print axioms Vesper.BoxCheckPart_next_check_box_Main
