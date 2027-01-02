import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_11 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («written» : _root_.«UInt32»), PreservesState p («$block_assume_option_11$fuel» (m:=Option) (fuel+1) «a» «old» «p» «reach» «v» «written») := by
  intro «a» «old» p «reach» «v» «written» out q h
  simp only [«$block_assume_option_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_13; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_14; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_14 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_14$fuel» (m:=Option) (fuel+1) «$slot51_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_14$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_15; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_15 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_15$fuel» (m:=Option) (fuel+1) «$slot51_payload» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_15$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_17; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_18; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_17 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_17$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_17$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_19; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_18 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_18$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_19; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_19 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value83» : _root_.«Bool»), PreservesState p («$block_assume_option_19$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v» «$value83») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» «$value83» out q h
  simp only [«$block_assume_option_19$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_20; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_21; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_11
#print axioms Vesper.FieldAssumePart_next_assume_option_14
#print axioms Vesper.FieldAssumePart_next_assume_option_15
#print axioms Vesper.FieldAssumePart_next_assume_option_17
#print axioms Vesper.FieldAssumePart_next_assume_option_18
#print axioms Vesper.FieldAssumePart_next_assume_option_19
