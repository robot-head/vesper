import FieldAssumePartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FieldAssumePart_next_assume_enum_45 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_45$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_46; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_46 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_46$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_48; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_48 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$loop96_index» : _root_.«UInt64») («$loop97_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («$slot53_k» : _root_.«UInt64») («$slot89_present» : _root_.«UInt64») («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_48$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$loop96_index» «$loop97_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «$slot53_k» «$slot89_present» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_48$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_23; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_49 (fuel : Nat) (ih : FieldAssume fuel) : ∀ («$loop44_index» : _root_.«UInt64») («$loop45_bound» : _root_.«UInt64») («$slot14_adt» : «AdtNode») («$slot37_count» : _root_.«UInt64») («$slot40_no_names» : (_root_.«Array» «Local»)) («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val»), PreservesState p («$block_assume_enum_49$fuel» (m:=Option) (fuel+1) «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» «p» «reach» «v») := by
  intro «$loop44_index» «$loop45_bound» «$slot14_adt» «$slot37_count» «$slot40_no_names» «a» p «reach» «v» out q h
  simp only [«$block_assume_enum_49$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_12; exact h) | rfl) | (cases h; rfl)

theorem FieldAssumePart_next_assume_enum_Main (fuel : Nat) (ih : FieldAssume fuel) : ∀ («a» : «Ast») («p» : «Prover») («reach» : _root_.«UInt64») («v» : «Val») («info» : «EnumInfo»), PreservesState p («assume_enum$fuel» (m:=Option) (fuel+1) «a» «p» «reach» «v» «info») := by
  intro «a» p «reach» «v» «info» out q h
  simp only [«assume_enum$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.assume_enum_0; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FieldAssumePart_next_assume_enum_45
#print axioms Vesper.FieldAssumePart_next_assume_enum_46
#print axioms Vesper.FieldAssumePart_next_assume_enum_48
#print axioms Vesper.FieldAssumePart_next_assume_enum_49
#print axioms Vesper.FieldAssumePart_next_assume_enum_Main
