import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_43 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value166» : _root_.«Bool»), FreshPreservesState p («$block_fresh_typed_43$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value166») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value166» out q h
  simp only [«$block_fresh_typed_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_44; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_45; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_41 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_41$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_41$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_43; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_42 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_42$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_43; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_52 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot10_s» : «Shape») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_52$fuel» (m:=Option) (fuel+1) «$slot10_s» «a» «p») := by
  intro «$slot10_s» «a» p out q h
  simp only [«$block_fresh_typed_52$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply _ih.fresh_val_Main; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_59 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_59$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_59$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_66 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot222_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_66$fuel» (m:=Option) (fuel+1) «$slot222_mark» «a» «p») := by
  intro «$slot222_mark» «a» p out q h
  simp only [«$block_fresh_typed_66$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_43
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_41
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_42
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_52
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_59
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_66
