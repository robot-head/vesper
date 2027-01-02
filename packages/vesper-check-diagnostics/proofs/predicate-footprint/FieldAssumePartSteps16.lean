import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_option_28 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot101_w» : _root_.«UInt64») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_option_28$fuel» (m:=Option) (fuel+1) «$slot101_w» «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «reach» «v») := by
  intro «$slot101_w» «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «reach» «v» out q h
  simp only [«$block_assume_option_28$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_27; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_31 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («v» : «Val») («$value117» : _root_.«UInt64»), PreservesState p («$block_assume_option_31$fuel» (m:=Option) (fuel+1) «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «v» «$value117») := by
  intro «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «v» «$value117» out q h
  simp only [«$block_assume_option_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_35; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_36; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_32 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot118_r» : _root_.«UInt64») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot71_fielded» : _root_.«Bool») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («v» : «Val»), PreservesState p («$block_assume_option_32$fuel» (m:=Option) (fuel+1) «$slot118_r» «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» «p» «v») := by
  intro «$slot118_r» «$slot51_payload» «$slot65_pred» «$slot71_fielded» «$slot78_nested» «a» «old» p «v» out q h
  simp only [«$block_assume_option_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_31; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_35 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_35$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» p out q h
  simp only [«$block_assume_option_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_option_37; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_fields_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_option_36 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover»), PreservesState p («$block_assume_option_36$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» «p») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» p out q h
  simp only [«$block_assume_option_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_37; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_option_37 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$slot128_present» : _root_.«UInt64») («$slot134_item» : «Val») («$slot51_payload» : _root_.«UInt32») («$slot65_pred» : «Pred») («$slot78_nested» : _root_.«Bool») («a» : «Ast») («old» : (_root_.«Array» «Local»)) («p» : «Prover») («$value137» : _root_.«Bool»), PreservesState p («$block_assume_option_37$fuel» (m:=Option) (fuel+1) «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» «p» «$value137») := by
  intro «$slot128_present» «$slot134_item» «$slot51_payload» «$slot65_pred» «$slot78_nested» «a» «old» p «$value137» out q h
  simp only [«$block_assume_option_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_option_38; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_option_39; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_option_28
#print axioms Vesper.FieldAssumePart_next_assume_option_31
#print axioms Vesper.FieldAssumePart_next_assume_option_32
#print axioms Vesper.FieldAssumePart_next_assume_option_35
#print axioms Vesper.FieldAssumePart_next_assume_option_36
#print axioms Vesper.FieldAssumePart_next_assume_option_37
