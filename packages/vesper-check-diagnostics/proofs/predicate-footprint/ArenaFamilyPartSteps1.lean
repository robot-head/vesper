import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_fresh_typed_12 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot40_tag» : «Val») («$slot49_item» : «Val») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_12$fuel» (m:=Option) (fuel+1) «$slot40_tag» «$slot49_item» «a» «p») := by
  intro «$slot40_tag» «$slot49_item» «a» p out q h
  simp only [«$block_fresh_typed_12$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_13; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_26 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_26$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_26$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_28 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_28$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «p») := by
  intro ty a p
  change ArenaResult p ((«sequence_value$fuel» (m:=Option) fuel p (sequence_element a ty)).bind fun (v,q) =>
    some (v,{p with ctx:=q.ctx,kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels,wires:=q.wires}))
  intro v q h
  cases he : «sequence_value$fuel» (m:=Option) fuel p (sequence_element a ty) with
  | none => simp [he] at h
  | some row =>
    rcases row with ⟨v0,q0⟩
    simp only [he,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,hq⟩ := h
    subst q
    exact arena_copy_all p q0 (_ih.sequence_value_Main p (sequence_element a ty) v0 q0 he)

theorem ArenaFamilyPart_next_fresh_typed_27 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_27$fuel» (m:=Option) (fuel+1) «$slot5_ty» «a» «p») := by
  intro «$slot5_ty» «a» p out q h
  simp only [«$block_fresh_typed_27$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_28; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_23 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot10_s» : «Shape») («$slot5_ty» : _root_.«UInt32») («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_23$fuel» (m:=Option) (fuel+1) «$slot10_s» «$slot5_ty» «a» «p») := by
  intro «$slot10_s» «$slot5_ty» «a» p out q h
  simp only [«$block_fresh_typed_23$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_26; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.fresh_typed_27; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_fresh_typed_37 (fuel : Nat) (_ih : ArenaFamily fuel) : ∀ («a» : «Ast») («p» : «Prover»), ArenaResult p («$block_fresh_typed_37$fuel» (m:=Option) (fuel+1) «a» «p») := by
  intro «a» p out q h
  simp only [«$block_fresh_typed_37$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_12
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_26
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_28
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_27
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_23
#print axioms Vesper.ArenaFamilyPart_next_fresh_typed_37
