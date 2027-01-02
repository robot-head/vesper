import ArenaFamilyPartSpec
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
theorem ArenaFamilyPart_next_sequence_value_5 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), ArenaResult p («$block_sequence_value_5$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_5$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.sequence_value_6; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_3 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover») («$value21» : _root_.«Bool»), ArenaResult p («$block_sequence_value_3$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p» «$value21») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p «$value21» out q h
  simp only [«$block_sequence_value_3$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.sequence_value_4; exact h) | exact arena_unchanged rfl rfl rfl) | (apply arena_trans_rev <;> first | (apply ih.sequence_value_5; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_1 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), ArenaResult p («$block_sequence_value_1$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_1$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.sequence_value_3; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_2 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («$slot16_elements» : «Val») («$slot2_mark» : _root_.«UInt64») («$slot9_marker» : «Val») («element» : _root_.«UInt32») («p» : «Prover»), ArenaResult p («$block_sequence_value_2$fuel» (m:=Option) (fuel+1) «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» «p») := by
  intro «$slot16_elements» «$slot2_mark» «$slot9_marker» «element» p out q h
  simp only [«$block_sequence_value_2$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.sequence_value_3; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

theorem ArenaFamilyPart_next_sequence_value_0 (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («element» : _root_.«UInt32») («p» : «Prover»), ArenaResult p («$block_sequence_value_0$fuel» (m:=Option) (fuel+1) «element» «p») := by
  intro element p
  change ArenaResult p
    ((«fresh_val$fuel» (m:=Option) fuel p (shape 0 1)).bind fun (marker,q) =>
      let p0 := {p with ctx:=q.ctx,wires:=q.wires}
      («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)).bind fun (elements,q1) =>
        let p1 := {p0 with ctx:=q1.ctx,wires:=q1.wires}
        if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
        else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1)
  refine arena_tag_projected_bind p («fresh_val$fuel» (m:=Option) fuel p (shape 0 1)) (fun marker p0 =>
    («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)).bind fun (elements,q1) =>
      let p1 := {p0 with ctx:=q1.ctx,wires:=q1.wires}
      if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
      else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1) (ih.fresh_val_Main p (shape 0 1)) ?_
  intro marker p0
  refine arena_tag_projected_bind p0 («fresh_val$fuel» (m:=Option) fuel p0 (shape 0 1)) (fun elements p1 =>
    if marker.kind == 5 then «$block_sequence_value_1$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1
    else «$block_sequence_value_2$fuel» (m:=Option) fuel elements p.pending_kids.size.toUInt64 marker element p1) (ih.fresh_val_Main p0 (shape 0 1)) ?_
  intro elements p1
  by_cases h : marker.kind = 5
  · simpa only [h,beq_self_eq_true,ite_true] using ih.sequence_value_1 elements p.pending_kids.size.toUInt64 marker element p1
  · simpa only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false] using ih.sequence_value_2 elements p.pending_kids.size.toUInt64 marker element p1

theorem ArenaFamilyPart_next_sequence_value_Main (fuel : Nat) (ih : ArenaFamily fuel) : ∀ («p» : «Prover») («element» : _root_.«UInt32»), ArenaResult p («sequence_value$fuel» (m:=Option) (fuel+1) «p» «element») := by
  intro p «element» out q h
  simp only [«sequence_value$fuel»,pure,Bind.bind,Option.bind] at h
  repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals try (simp only [Bind.bind,Option.bind] at h)
  all_goals repeat' split at h
  all_goals first | contradiction | (apply arena_trans_rev <;> first | (apply ih.sequence_value_0; exact h) | exact arena_unchanged rfl rfl rfl) | (cases h; exact arena_unchanged rfl rfl rfl)

end Vesper
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_5
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_3
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_1
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_2
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_0
#print axioms Vesper.ArenaFamilyPart_next_sequence_value_Main
