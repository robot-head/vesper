import ResultCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultCheckPart_next_check_result_6 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_6$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_result_9; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_5 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_5$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_6; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_3 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32») («$value3» : _root_.«Bool»), PreservesState p («$block_check_result_3$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written» «$value3») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» «$value3» out q h
  simp only [«$block_check_result_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_4; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_result_5; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_1 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_1$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_3; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_2 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_2$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_3; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_0 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_0$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_0$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_1; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_result_2; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultCheckPart_next_check_result_6
#print axioms Vesper.ResultCheckPart_next_check_result_5
#print axioms Vesper.ResultCheckPart_next_check_result_3
#print axioms Vesper.ResultCheckPart_next_check_result_1
#print axioms Vesper.ResultCheckPart_next_check_result_2
#print axioms Vesper.ResultCheckPart_next_check_result_0
