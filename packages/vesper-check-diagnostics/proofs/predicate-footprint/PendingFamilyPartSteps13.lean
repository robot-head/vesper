import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_enum_fresh_18 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_18$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_18$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_20 _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_20 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_20$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_20$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_21 _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (exact ih.enum_fresh_22 _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_21 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_21$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_21$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_24 _ _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (exact ih.enum_fresh_25 _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_22 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_22$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$slot11_adt» «$slot29_mark» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_22$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_32 _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_enum_fresh_23 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover») («$value109» : «FieldNode»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_23$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p» «$value109») := by
  intro i bound j bound2 adt mark k a depth info p field hb hm
  change PendingMarkedOutcome p mark
    ((«enum_field_ty$fuel» (m:=Option) fuel a info field.ty).bind fun t =>
      («fresh_typed$fuel» (m:=Option) fuel a p t (depth+1)).bind fun (held,p1) =>
      if held.kind == 5 then «$block_enum_fresh_27$fuel» (m:=Option) fuel mark a p1
      else «$block_enum_fresh_28$fuel» (m:=Option) fuel i bound j bound2 adt held mark k a depth info p1)
  have hb0 := pending_budget_predecessor hb
  refine pending_readonly_marked p mark («enum_field_ty$fuel» (m:=Option) fuel a info field.ty) (fun t =>
    («fresh_typed$fuel» (m:=Option) fuel a p t (depth+1)).bind fun (held,p1) =>
    if held.kind == 5 then «$block_enum_fresh_27$fuel» (m:=Option) fuel mark a p1
    else «$block_enum_fresh_28$fuel» (m:=Option) fuel i bound j bound2 adt held mark k a depth info p1) ?_
  intro t
  refine pending_bind_marked p mark («fresh_typed$fuel» (m:=Option) fuel a p t (depth+1)) (fun held p1 =>
    if held.kind == 5 then «$block_enum_fresh_27$fuel» (m:=Option) fuel mark a p1
    else «$block_enum_fresh_28$fuel» (m:=Option) fuel i bound j bound2 adt held mark k a depth info p1) (ih.fresh_typed_Main a p t (depth+1) hb0) ?_
  intro held p1 h0
  have hb1 := pending_restored_budget h0 hb0
  have hm1 := pending_restored_mark h0 hm
  by_cases h : held.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.enum_fresh_27 mark a p1 hb1 hm1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.enum_fresh_28 i bound j bound2 adt held mark k a depth info p1 hb1 hm1

theorem PendingFamilyPart_next_enum_fresh_24 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$loop77_index» : _root_.«UInt64») («$loop78_bound» : _root_.«UInt64») («$loop93_index» : _root_.«UInt64») («$loop94_bound» : _root_.«UInt64») («$slot110_x» : «FieldNode») («$slot11_adt» : «AdtNode») («$slot29_mark» : _root_.«UInt64») («$slot86_k» : _root_.«UInt64») («a» : «Ast») («depth» : _root_.«UInt64») («info» : «EnumInfo») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot29_mark».toNat ≤ p.pending_kids.size → PendingMarkedOutcome p «$slot29_mark» («$block_enum_fresh_24$fuel» (m:=Option) (fuel+1) «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot110_x» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» «p») := by
  intro «$loop77_index» «$loop78_bound» «$loop93_index» «$loop94_bound» «$slot110_x» «$slot11_adt» «$slot29_mark» «$slot86_k» «a» «depth» «info» p hb hm out q h
  simp only [«$block_enum_fresh_24$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.enum_fresh_23 _ _ _ _ _ _ _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_18
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_20
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_21
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_22
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_23
#print axioms Vesper.PendingFamilyPart_next_enum_fresh_24
