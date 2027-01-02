import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_enum_fresh_5 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_5$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_fresh_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_12 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_12$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_27 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_27$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_25 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_25$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» «a» p out q h
  simp only [«$block_enum_fresh_25$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_enum_fresh_19 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_19$fuel» (m:=Option) (fuel+1) «$slot29_mark» «a» «p») := by
  intro «$slot29_mark» a p out q h
  let z := make_product p «$slot29_mark»
  change some (z.1,{p with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) = some (out,q) at h
  cases h
  exact arena_copy_pool p _ (make_product_arena p «$slot29_mark»)

theorem ArenaFamilyPart_next_enum_fresh_3 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_enum_fresh_3$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_enum_fresh_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_5
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_12
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_27
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_25
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_19
#print axioms Vesper.ArenaFamilyPart_next_enum_fresh_3
