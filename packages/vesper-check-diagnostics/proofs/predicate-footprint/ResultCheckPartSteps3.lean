import ResultCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ResultCheckPart_next_check_result_30 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_30$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_30$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_31; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_31 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_31$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_33; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_33 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_33$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_33$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_34; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_34 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («$loop34_index» : _root_.«UInt64») («$loop35_bound» : _root_.«UInt64») («$slot30_wire» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_34$fuel» (m:=Option) (fuel+1) «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «$loop34_index» «$loop35_bound» «$slot30_wire» «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_12; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_8 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32») («$value19» : _root_.«UInt64»), PreservesState p («$block_check_result_8$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written» «$value19») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» «$value19» out q h
  simp only [«$block_check_result_8$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_12; exact h) | rfl) | (cases h; rfl)

theorem ResultCheckPart_next_check_result_9 (fuel : Nat) (ih : ResultCheck fuel) : ∀ («$slot20_w» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_result_9$fuel» (m:=Option) (fuel+1) «$slot20_w» «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «$slot20_w» «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_result_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_result_8; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.ResultCheckPart_next_check_result_30
#print axioms Vesper.ResultCheckPart_next_check_result_31
#print axioms Vesper.ResultCheckPart_next_check_result_33
#print axioms Vesper.ResultCheckPart_next_check_result_34
#print axioms Vesper.ResultCheckPart_next_check_result_8
#print axioms Vesper.ResultCheckPart_next_check_result_9
