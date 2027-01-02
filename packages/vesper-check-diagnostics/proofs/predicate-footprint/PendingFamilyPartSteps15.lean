import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_fresh_val_5 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_5$fuel» (m:=Option) (fuel+1) «p») := by
  intro p hb out q h
  simp only [«$block_fresh_val_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_9 (fuel : Nat) (_ih : PendingFamily fuel) : ∀ («p» : «Prover») («$value22» : «Val»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_9$fuel» (m:=Option) (fuel+1) «p» «$value22») := by
  intro p «$value22» hb out q h
  simp only [«$block_fresh_val_9$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_10 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot23_t» : «Term») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_10$fuel» (m:=Option) (fuel+1) «$slot23_t» «p») := by
  intro t p hb out q h
  let p0 := {p with wires:=(intern p t).2.wires}
  change «$block_fresh_val_9$fuel» (m:=Option) fuel p0 (intern p t).1 = some (out,q) at h
  exact ih.fresh_val_9 p0 (intern p t).1 (pending_budget_predecessor hb) out q h

theorem PendingFamilyPart_next_fresh_val_11 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_11$fuel» (m:=Option) (fuel+1) «p») := by
  intro p hb out q h
  simp only [«$block_fresh_val_11$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_9 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_fresh_val_7 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_7$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p shape hb out q h
  change ((«fresh$fuel» (m:=Option) fuel p.ctx shape.kind shape.width).bind fun (value,ctx) =>
    let p0 := {p with ctx:=ctx}
    match value with
    | some t => «$block_fresh_val_10$fuel» (m:=Option) fuel t p0
    | Option.none => «$block_fresh_val_11$fuel» (m:=Option) fuel p0) = some (out,q) at h
  cases he : «fresh$fuel» (m:=Option) fuel p.ctx shape.kind shape.width with
  | none => simp [he] at h
  | some row =>
    rcases row with ⟨v,ctx⟩
    let p0 := {p with ctx:=ctx}
    cases v with
    | none =>
      simp only [he,Option.bind_some] at h
      exact ih.fresh_val_11 p0 (pending_budget_predecessor hb) out q h
    | some t =>
      simp only [he,Option.bind_some] at h
      exact ih.fresh_val_10 t p0 (pending_budget_predecessor hb) out q h

theorem PendingFamilyPart_next_fresh_val_6 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («s» : «Shape»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_fresh_val_6$fuel» (m:=Option) (fuel+1) «p» «s») := by
  intro p «s» hb out q h
  simp only [«$block_fresh_val_6$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.fresh_val_7 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_fresh_val_5
#print axioms Vesper.PendingFamilyPart_next_fresh_val_9
#print axioms Vesper.PendingFamilyPart_next_fresh_val_10
#print axioms Vesper.PendingFamilyPart_next_fresh_val_11
#print axioms Vesper.PendingFamilyPart_next_fresh_val_7
#print axioms Vesper.PendingFamilyPart_next_fresh_val_6
