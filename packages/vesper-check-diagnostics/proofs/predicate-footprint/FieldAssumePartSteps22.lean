import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_26 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («$value112» : «FieldNode»), PreservesState p («$block_assume_enum_26$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v» «$value112») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» «$value112» out q h
  simp only [«$block_assume_enum_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_30; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_31; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_27 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot113_x» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_27$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot113_x» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot113_x» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_26; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_31 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot128_pred» : «Pred») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_31$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_31$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_32; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_32 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot128_pred» : «Pred») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_32$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_32$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_34; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.assume_enum_35; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_34 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot128_pred» : «Pred») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_34$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot128_pred» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_34$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals
    apply Eq.trans
    · first | (apply ih.assume_enum_36; exact h) | (cases h; rfl)
    · apply state_pair_result (AssumePredCommon_assume_pred _ _ _ _ _ _ _)
      assumption

theorem FieldAssumePart_next_assume_enum_35 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot105_f» : _root_.«UInt64») («$slot123_field» : «FieldNode») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_35$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot105_f» «$slot123_field» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_35$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_36; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_26
#print axioms Vesper.FieldAssumePart_next_assume_enum_27
#print axioms Vesper.FieldAssumePart_next_assume_enum_31
#print axioms Vesper.FieldAssumePart_next_assume_enum_32
#print axioms Vesper.FieldAssumePart_next_assume_enum_34
#print axioms Vesper.FieldAssumePart_next_assume_enum_35
