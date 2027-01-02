import FreshFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem FreshFamilyPart_next_fresh_typed_47 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_47$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_47$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_49 (fuel : Nat) (_ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_49$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_49$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_48 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_48$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_48$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_49; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_46 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value171» : _root_.«Bool»), FreshPreservesState p («$block_fresh_typed_46$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value171») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value171» out q h
  simp only [«$block_fresh_typed_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_47; exact h) | rfl) | (apply Eq.trans <;> first | (apply ih.fresh_typed_48; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_44 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_44$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_44$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_46; exact h) | rfl) | (cases h; rfl)

theorem FreshFamilyPart_next_fresh_typed_45 (fuel : Nat) (ih : FreshFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), FreshPreservesState p («$block_fresh_typed_45$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply Eq.trans <;> first | (apply ih.fresh_typed_46; exact h) | rfl) | (cases h; rfl)

end Vesper
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_47
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_49
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_48
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_46
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_44
#print axioms Vesper.FreshFamilyPart_next_fresh_typed_45
