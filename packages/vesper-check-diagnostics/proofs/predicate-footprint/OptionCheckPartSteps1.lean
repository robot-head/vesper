import OptionCheckPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem OptionCheckPart_next_check_option_17 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val») («$value69» : _root_.«UInt64»), PreservesState p («$block_check_option_17$fuel» (m:=Option) (fuel+1) «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v» «$value69») := by
  intro pred a finish old p reach start v wire out q h
  let r := lit_and p.ctx reach wire
  let p' : Prover := {p with ctx:=r.2}
  change (match r.1 with
    | some w => «$block_check_option_22$fuel» (m:=Option) fuel pred w a finish old p' start v
    | Option.none => «$block_check_option_23$fuel» (m:=Option) fuel a p') = some (out,q) at h
  cases hr : r.1 with
  | none =>
    simp only [hr] at h
    exact (ih.check_option_23 a p' out q h).trans (show encoderProtected p' = encoderProtected p from rfl)
  | some w =>
    simp only [hr] at h
    exact (ih.check_option_22 pred w a finish old p' start v out q h).trans (show encoderProtected p' = encoderProtected p from rfl)

theorem OptionCheckPart_next_check_option_18 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («$slot70_w» : _root_.«UInt64») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_18$fuel» (m:=Option) (fuel+1) «$slot55_pred» «$slot70_w» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot55_pred» «$slot70_w» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_option_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_17; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_19 (fuel : Nat) (_ih : OptionCheck fuel) : ∀ («a» : «Ast») («p» : «Prover»), PreservesState p («$block_check_option_19$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_check_option_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem OptionCheckPart_next_check_option_15 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_15$fuel» (m:=Option) (fuel+1) «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot55_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_option_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_18; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_option_19; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_14 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot55_pred» : «Pred») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_14$fuel» (m:=Option) (fuel+1) «$slot55_pred» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot55_pred» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_option_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_15; exact h) | rfl) | (cases h; rfl)

theorem OptionCheckPart_next_check_option_11 (fuel : Nat) (ih : OptionCheck fuel) : ∀ («$slot41_payload» : _root_.«UInt32») («a» : «Ast») («end» : _root_.«UInt32») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («start» : _root_.«UInt32») («v» : «Val»), PreservesState p («$block_check_option_11$fuel» (m:=Option) (fuel+1) «$slot41_payload» «a» «end» «old» «p» «reach» «start» «v») := by
  intro «$slot41_payload» «a» «end» «old» p «reach» «start» «v» out q h
  simp only [«$block_check_option_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.check_option_13; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.check_option_14; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.OptionCheckPart_next_check_option_17
#print axioms Vesper.OptionCheckPart_next_check_option_18
#print axioms Vesper.OptionCheckPart_next_check_option_19
#print axioms Vesper.OptionCheckPart_next_check_option_15
#print axioms Vesper.OptionCheckPart_next_check_option_14
#print axioms Vesper.OptionCheckPart_next_check_option_11
