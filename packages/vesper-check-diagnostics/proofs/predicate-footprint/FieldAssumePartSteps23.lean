import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_36 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value144» : _root_.«Bool»), PreservesState p («$block_assume_enum_36$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v» «$value144») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» «$value144» out q h
  simp only [«$block_assume_enum_36$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_37; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_38; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_38 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_38$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_38$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_39; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_39 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_39$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_39$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_41; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_42; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_41 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_41$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_41$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_enum_43; exact h) | (cases h; rfl)
    · apply state_pair_result (ih.assume_option_Main _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_enum_42 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_42$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_43; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_43 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value170» : _root_.«Bool»), PreservesState p («$block_assume_enum_43$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v» «$value170») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» «$value170» out q h
  simp only [«$block_assume_enum_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_44; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_45; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_36
#print axioms Vesper.FieldAssumePart_next_assume_enum_38
#print axioms Vesper.FieldAssumePart_next_assume_enum_39
#print axioms Vesper.FieldAssumePart_next_assume_enum_41
#print axioms Vesper.FieldAssumePart_next_assume_enum_42
#print axioms Vesper.FieldAssumePart_next_assume_enum_43
