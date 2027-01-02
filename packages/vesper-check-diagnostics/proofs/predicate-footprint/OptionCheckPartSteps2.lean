import OptionCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem OptionCheckPart_next_check_option_10 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot41_payload» : _root_.«UInt32») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_10$fuel» (m:=Option) (fuel+1) «$slot41_payload» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot41_payload» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_option_10$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_11; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_9 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_9$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_option_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem OptionCheckPart_next_check_option_7 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_7$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_7$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_10; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_option_9; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_6 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_6$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_7; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_3 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_3$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_5; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_option_6; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_2 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_check_option_2$fuel» (m:=Option) (fuel+1) «a» «end» «old» «p» «reach» «start» «v» «written») := by
  intro «a» «end» «old» p «reach» «start» «v» «written» out q h
  simp only [«$block_check_option_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_3; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.OptionCheckPart_next_check_option_10
#print axioms Vesper.OptionCheckPart_next_check_option_9
#print axioms Vesper.OptionCheckPart_next_check_option_7
#print axioms Vesper.OptionCheckPart_next_check_option_6
#print axioms Vesper.OptionCheckPart_next_check_option_3
#print axioms Vesper.OptionCheckPart_next_check_option_2
