import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_20 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_20$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_22; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_21 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_21$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_22; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_22 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value87» : _root_.«Bool»), PreservesState p («$block_assume_option_22$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v» «$value87») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» «$value87» out q h
  simp only [«$block_assume_option_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_23; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_24; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_24 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_24$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_25; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_25 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_25$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_29; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_28; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_27 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value100» : _root_.«UInt64»), PreservesState p («$block_assume_option_27$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v» «$value100») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» «$value100» out q h
  simp only [«$block_assume_option_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_33; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_32; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_20
#print axioms Vesper.FieldAssumePart_next_assume_option_21
#print axioms Vesper.FieldAssumePart_next_assume_option_22
#print axioms Vesper.FieldAssumePart_next_assume_option_24
#print axioms Vesper.FieldAssumePart_next_assume_option_25
#print axioms Vesper.FieldAssumePart_next_assume_option_27
