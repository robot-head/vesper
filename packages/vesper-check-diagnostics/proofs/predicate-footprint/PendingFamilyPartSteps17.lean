import PendingFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem PendingFamilyPart_next_sequence_value_5 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot2_mark».toNat = p.pending_kids.size → PendingExactOutcome p («$block_sequence_value_5$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p hb hm out q h
  simp only [«$block_sequence_value_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.sequence_value_6 _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_3 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover») («$value21» : _root_.«Bool»), PendingBudget p (fuel+1) → «$slot2_mark».toNat = p.pending_kids.size → PendingExactOutcome p («$block_sequence_value_3$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p» «$value21») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p «$value21» hb hm out q h
  simp only [«$block_sequence_value_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.sequence_value_4 _ (pending_budget_predecessor hb) out q h) | (exact ih.sequence_value_5 _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_1 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot2_mark».toNat = p.pending_kids.size → PendingExactOutcome p («$block_sequence_value_1$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p hb hm out q h
  simp only [«$block_sequence_value_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.sequence_value_3 _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_2 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), PendingBudget p (fuel+1) → «$slot2_mark».toNat = p.pending_kids.size → PendingExactOutcome p («$block_sequence_value_2$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p hb hm out q h
  simp only [«$block_sequence_value_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.sequence_value_3 _ _ _ _ _ _ (pending_budget_predecessor hb) hm out q h) | (cases h; exact ⟨rfl,rfl⟩)

theorem PendingFamilyPart_next_sequence_value_0 (fuel : Nat) (ih : PendingFamily fuel) : ∀ («element» : _root_.«UInt32») («p» : «Prover»), PendingBudget p (fuel+1) → PendingExactOutcome p («$block_sequence_value_0$fuel» (m:=Option) (fuel+1) «element» «p») := by
  intro element p hb
  change PendingExactOutcome p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (marker,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)).bind fun (elements,q1) =>
        let p1 := {p0 with ctx:=q1.ctx,wires:=q1.wires}
        if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
        else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1)
  refine pending_tag_exact p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun marker p0 =>
    («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)).bind fun (elements,q1) =>
      let p1 := {p0 with ctx:=q1.ctx,wires:=q1.wires}
      if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
      else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1) ?_
  intro marker q0
  let p0 := {p with ctx:=q0.ctx,wires:=q0.wires}
  refine pending_tag_exact p0 («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)) (fun elements p1 =>
    if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
    else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1) ?_
  intro elements q1
  let p1 := {p0 with ctx:=q1.ctx,wires:=q1.wires}
  have hb1 : PendingBudget p1 fuel := pending_budget_predecessor hb
  have hm1 : p.pending_kids.size.toUInt64.toNat=p1.pending_kids.size := (pending_budget_mark hb).1
  by_cases h : marker.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.sequence_value_1 elements p.pending_kids.size.toUInt64 marker element p1 hb1 hm1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.sequence_value_2 elements p.pending_kids.size.toUInt64 marker element p1 hb1 hm1

theorem PendingFamilyPart_next_sequence_value_Main (fuel : Nat) (ih : PendingFamily fuel) : ∀ («p» : «Prover») («element» : _root_.«UInt32»), PendingBudget p (fuel+1) → PendingExactOutcome p («sequence_value$fuel» (m:=Option) (fuel+1) «p» «element») := by
  intro p «element» hb out q h
  simp only [«sequence_value$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (exact ih.sequence_value_0 _ _ (pending_budget_predecessor hb) out q h) | (cases h; exact ⟨rfl,rfl⟩)

end Vesper
#print axioms Vesper.PendingFamilyPart_next_sequence_value_5
#print axioms Vesper.PendingFamilyPart_next_sequence_value_3
#print axioms Vesper.PendingFamilyPart_next_sequence_value_1
#print axioms Vesper.PendingFamilyPart_next_sequence_value_2
#print axioms Vesper.PendingFamilyPart_next_sequence_value_0
#print axioms Vesper.PendingFamilyPart_next_sequence_value_Main
