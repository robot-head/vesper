import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_43 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover») («$value166» : _root_.«Bool»), ArenaResult p («$block_fresh_typed_43$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p» «$value166») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p «$value166» out q h
  simp only [«$block_fresh_typed_43$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_44; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_45; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_41 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_41$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_41$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_43; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_42 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot137_tag» : «Val») («$slot149_ok» : «Val») («$slot161_err» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_42$fuel» (m:=Option) (fuel+1) «$slot137_tag» «$slot149_ok» «$slot161_err» «a» «p») := by
  intro «$slot137_tag» «$slot149_ok» «$slot161_err» «a» p out q h
  simp only [«$block_fresh_typed_42$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_43; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_52 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot10_s» : «Shape») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_52$fuel» (m:=Option) (fuel+1) «$slot10_s» «a» «p») := by
  intro s a p
  change ArenaResult p ((«fresh_val$fuel» (m:=Option) fuel p s).bind fun (v,q) =>
    some (v,{p with ctx:=q.ctx,wires:=q.wires}))
  intro v q h
  cases he : «fresh_val$fuel» (m:=Option) fuel p s with
  | none => simp [he] at h
  | some row =>
    rcases row with ⟨v0,q0⟩
    simp only [he,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,hq⟩ := h
    subst q
    exact arena_copy_wires p q0 (_ih.fresh_val_Main p s v0 q0 he)

theorem ArenaFamilyPart_next_fresh_typed_59 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_59$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_59$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_66 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot222_mark» : _root_.«UInt64») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_66$fuel» (m:=Option) (fuel+1) «$slot222_mark» «a» «p») := by
  intro «$slot222_mark» «a» p out q h
  simp only [«$block_fresh_typed_66$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_43
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_41
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_42
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_52
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_59
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_66
