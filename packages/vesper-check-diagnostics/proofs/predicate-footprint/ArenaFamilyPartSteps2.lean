import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_47 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_47$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_47$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_49 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_49$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» a p out q h
  let z := result_pack p «$slot137_tag» «$slot149_ok» «$slot161_err»
  change some (z.1,{p with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  exact arena_copy_pool p _ (result_pack_arena p «$slot137_tag» «$slot149_ok» «$slot161_err»)

theorem ArenaFamilyPart_next_fresh_typed_48 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_48$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_48$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_49; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_46 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value171» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_46$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value171») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value171» out q h
  simp only [«$block_fresh_typed_46$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_47; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_48; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_44 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_44$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_44$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_46; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_45 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_45$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_45$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_46; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_47
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_49
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_48
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_46
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_44
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_45
