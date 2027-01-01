import RewindDiagExtract

open Vesper
namespace RewindDiagProof
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def replayFuel : Nat := 3000

theorem shift_done (n : Nat) (i bound : UInt64) (low : L) (pos : UInt64)
    (h : ¬ i < bound) :
    «$block_instance_shift_1$fuel» (m := Option) (n+2) i bound low pos = some 0 := by
  simp only [«$block_instance_shift_1$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false, «$block_instance_shift_3$fuel»]
  rfl

theorem shift_hit (n : Nat) (i bound : UInt64) (span : RegionSpan) (low : L) (pos : UInt64)
    (hlo : span.start ≤ pos) (hhi : pos < span.stop) :
    «$block_instance_shift_5$fuel» (m := Option) (n+4) i bound span low pos = some span.shift := by
  simp only [«$block_instance_shift_5$fuel», «$block_instance_shift_7$fuel», «$block_instance_shift_9$fuel», «$block_instance_shift_10$fuel», Nat.add_succ, Nat.add_zero, hlo, hhi, decide_true, ite_true]
  rfl

theorem shift_miss (n : Nat) (i bound : UInt64) (span : RegionSpan) (low : L) (pos : UInt64)
    (h : ¬ (span.start ≤ pos ∧ pos < span.stop)) :
    «$block_instance_shift_5$fuel» (m := Option) (n+7) i bound span low pos =
    «$block_instance_shift_1$fuel» (m := Option) n (i+1) bound low pos := by
  by_cases hlo : span.start ≤ pos
  · have hhi : ¬ pos < span.stop := fun hh => h ⟨hlo,hh⟩
    simp only [«$block_instance_shift_5$fuel», «$block_instance_shift_7$fuel», «$block_instance_shift_9$fuel», «$block_instance_shift_11$fuel», «$block_instance_shift_12$fuel», «$block_instance_shift_4$fuel», «$block_instance_shift_14$fuel», Nat.add_succ, Nat.add_zero, hlo, hhi, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · simp only [«$block_instance_shift_5$fuel», «$block_instance_shift_8$fuel», «$block_instance_shift_9$fuel», «$block_instance_shift_11$fuel», «$block_instance_shift_12$fuel», «$block_instance_shift_4$fuel», «$block_instance_shift_14$fuel», Nat.add_succ, Nat.add_zero, hlo, decide_false, Bool.false_eq_true, ite_false]

theorem primary_fields (n : Nat) (rows : Diags) (a b : DiagRow) :
    «same_rewind$fuel» (m := Option) (n+10) rows a b =
    (if (a.start != b.start) || (a.stop != b.stop) || (a.rn != b.rn) ||
            (a.end - a.code_a != b.end - b.code_a) then some false
     else «$block_same_rewind_14$fuel» (m := Option) n 0 (w a.rn) a b rows) := by
  cases h0 : (a.start != b.start) <;> cases h1 : (a.stop != b.stop) <;>
    cases h2 : (a.rn != b.rn) <;> cases h3 : (a.end-a.code_a != b.end-b.code_a) <;>
    simp only [«same_rewind$fuel», «$block_same_rewind_0$fuel», «$block_same_rewind_1$fuel»,
    «$block_same_rewind_2$fuel», «$block_same_rewind_3$fuel», «$block_same_rewind_4$fuel»,
    «$block_same_rewind_5$fuel», «$block_same_rewind_6$fuel», «$block_same_rewind_7$fuel»,
    «$block_same_rewind_8$fuel», «$block_same_rewind_9$fuel», «$block_same_rewind_10$fuel»,
    «$block_same_rewind_11$fuel», «$block_same_rewind_12$fuel», Nat.add_succ, Nat.add_zero,
    h0,h1,h2,h3, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem related_scan_done (n : Nat) (i bound : UInt64) (a b : DiagRow) (rows : Diags)
    (h : ¬ i < bound) :
    «$block_same_rewind_14$fuel» (m := Option) (n+2) i bound a b rows =
    «$block_same_rewind_33$fuel» (m := Option) n 0 (a.end-a.code_a) a b rows := by
  simp only [«$block_same_rewind_14$fuel», «$block_same_rewind_16$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false]

theorem related_fields (n : Nat) (i bound : UInt64) (left right : RelRow) (a b : DiagRow) (rows : Diags) :
    «$block_same_rewind_21$fuel» (m := Option) (n+4) i bound left a b rows right =
    (if (left.start != right.start) || (left.stop != right.stop) then some false
      else «$block_same_rewind_30$fuel» (m := Option) n i bound a b rows) := by
  cases h0 : (left.start != right.start) <;> cases h1 : (left.stop != right.stop) <;>
    simp only [«$block_same_rewind_21$fuel», «$block_same_rewind_25$fuel», «$block_same_rewind_26$fuel», «$block_same_rewind_27$fuel», «$block_same_rewind_28$fuel», «$block_same_rewind_29$fuel», Nat.add_succ, Nat.add_zero, h0,h1,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem missing_left_label (n : Nat) (i bound : UInt64) (a b : DiagRow) (rows : Diags)
    (h : rows.rel[(add (w a.ra) i).toNat]? = none) :
    «$block_same_rewind_15$fuel» (m := Option) (n+2) i bound a b rows = some false := by
  simp only [«$block_same_rewind_15$fuel», Nat.add_succ, Nat.add_zero, h, «$block_same_rewind_19$fuel»]
  rfl

theorem byte_scan_done (n : Nat) (i bound : UInt64) (a b : DiagRow) (rows : Diags)
    (h : ¬ i < bound) :
    «$block_same_rewind_33$fuel» (m := Option) (n+2) i bound a b rows = some true := by
  simp only [«$block_same_rewind_33$fuel», «$block_same_rewind_35$fuel», Nat.add_succ, Nat.add_zero, h, decide_false, Bool.false_eq_true, ite_false]
  rfl

theorem byte_compare (n : Nat) (i bound : UInt64) (a b : DiagRow) (rows : Diags) :
    «$block_same_rewind_34$fuel» (m := Option) (n+2) i bound a b rows =
    (if (rows.text[(add a.code_a i).toNat]? != rows.text[(add b.code_a i).toNat]?) then some false
      else «$block_same_rewind_38$fuel» (m := Option) n i bound a b rows) := by
  cases h : (rows.text[(add a.code_a i).toNat]? != rows.text[(add b.code_a i).toNat]?) <;>
    simp only [«$block_same_rewind_34$fuel», «$block_same_rewind_36$fuel», «$block_same_rewind_37$fuel», Nat.add_succ, Nat.add_zero, h, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem primary_translate (n : Nat) (i bound : UInt64) (kept : Array DiagRow) (d : DiagRow)
    (shift : UInt64) (duplicate : Bool) (low : L) (rows : Diags) :
    «$block_source_rows_4$fuel» (m := Option) (n+1) i bound kept d shift duplicate low rows =
    «$block_source_rows_7$fuel» (m := Option) n 0 (w d.rn) i bound kept
      {d with start := d.start-shift, stop := d.stop-shift} shift duplicate low rows := by
  rfl

theorem label_translate (n : Nat) (j jbound i bound : UInt64) (kept : Array DiagRow) (d : DiagRow)
    (shift : UInt64) (duplicate : Bool) (idx : UInt64) (label : RelRow) (low : L) (rows : Diags) :
    «$block_source_rows_11$fuel» (m := Option) (n+1) j jbound i bound kept d shift duplicate idx label low rows =
    «$block_source_rows_10$fuel» (m := Option) n j jbound i bound kept d shift duplicate low
      {rows with rel := rows.rel.setIfInBounds idx.toNat {label with start := label.start-shift, stop := label.stop-shift}} := by
  rfl

theorem duplicate_sticky (n : Nat) (i bound j jbound : UInt64) (prev : DiagRow)
    (kept : Array DiagRow) (d : DiagRow) (low : L) (rows : Diags) :
    «$block_source_rows_18$fuel» (m := Option) (n+3) i bound j jbound prev kept d true low rows =
    «$block_source_rows_17$fuel» (m := Option) n i bound j jbound kept d true low rows := by
  rfl

theorem duplicate_compare (n : Nat) (i bound j jbound : UInt64) (prev : DiagRow)
    (kept : Array DiagRow) (d : DiagRow) (low : L) (rows : Diags) (same : Bool)
    (h : «same_rewind$fuel» (m := Option) (n+1) rows d prev = some same) :
    «$block_source_rows_18$fuel» (m := Option) (n+3) i bound j jbound prev kept d false low rows =
    «$block_source_rows_17$fuel» (m := Option) n i bound j jbound kept d same low rows := by
  simp only [«$block_source_rows_18$fuel», «$block_source_rows_21$fuel», «$block_source_rows_22$fuel», Nat.add_succ, Nat.add_zero, Bool.false_eq_true, ite_false, h]
  rfl

theorem retain_row (n : Nat) (i bound : UInt64) (kept : Array DiagRow) (d : DiagRow)
    (duplicate : Bool) (low : L) (rows : Diags) :
    «$block_source_rows_6$fuel» (m := Option) (n+2) i bound kept d duplicate low rows =
    «$block_source_rows_26$fuel» (m := Option) n i bound
      (if duplicate then kept else kept.push d) low rows := by
  cases duplicate <;> rfl

theorem unshifted_row (n : Nat) (i bound : UInt64) (kept : Array DiagRow) (low : L) (rows : Diags)
    (h : «instance_shift$fuel» (m := Option) (n+3) low («Diags::row» rows i).start = some 0) :
    «$block_source_rows_2$fuel» (m := Option) (n+4) i bound kept low rows =
    «$block_source_rows_26$fuel» (m := Option) n i bound (kept.push («Diags::row» rows i)) low rows := by
  simp only [«$block_source_rows_2$fuel», Nat.add_succ,Nat.add_zero,h]
  rfl

theorem install_retained (n : Nat) (kept : Array DiagRow) (low : L) (rows : Diags) :
    «$block_source_rows_3$fuel» (m := Option) (n+1) kept low rows = some ((),{rows with rows := kept}) := by
  rfl

theorem shift_case_0 : «shift_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem shift_case_1 : «shift_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem shift_case_2 : «shift_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem shift_case_3 : «shift_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem shift_case_4 : «shift_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem shift_case_5 : «shift_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem shift_case_6 : «shift_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem shift_case_7 : «shift_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem equality_case_0 : «equality_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem equality_case_1 : «equality_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem equality_case_2 : «equality_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem equality_case_3 : «equality_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem equality_case_4 : «equality_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem equality_case_5 : «equality_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem equality_case_6 : «equality_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem equality_case_7 : «equality_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem equality_case_8 : «equality_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem equality_case_9 : «equality_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem equality_case_10 : «equality_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem equality_case_11 : «equality_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem equality_case_12 : «equality_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem normalize_case_0 : «normalize_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem normalize_case_1 : «normalize_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem normalize_case_2 : «normalize_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem normalize_case_3 : «normalize_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem normalize_case_4 : «normalize_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem normalize_case_5 : «normalize_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem normalize_case_6 : «normalize_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem normalize_case_7 : «normalize_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem normalize_case_8 : «normalize_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem normalize_case_9 : «normalize_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem normalize_case_10 : «normalize_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem normalize_case_11 : «normalize_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem normalize_case_12 : «normalize_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem normalize_case_13 : «normalize_observe$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel

#print axioms shift_done
#print axioms shift_hit
#print axioms shift_miss
#print axioms primary_fields
#print axioms related_scan_done
#print axioms related_fields
#print axioms missing_left_label
#print axioms byte_scan_done
#print axioms byte_compare
#print axioms primary_translate
#print axioms label_translate
#print axioms duplicate_sticky
#print axioms duplicate_compare
#print axioms retain_row
#print axioms unshifted_row
#print axioms install_retained
#print axioms shift_case_0
#print axioms shift_case_1
#print axioms shift_case_2
#print axioms shift_case_3
#print axioms shift_case_4
#print axioms shift_case_5
#print axioms shift_case_6
#print axioms shift_case_7
#print axioms equality_case_0
#print axioms equality_case_1
#print axioms equality_case_2
#print axioms equality_case_3
#print axioms equality_case_4
#print axioms equality_case_5
#print axioms equality_case_6
#print axioms equality_case_7
#print axioms equality_case_8
#print axioms equality_case_9
#print axioms equality_case_10
#print axioms equality_case_11
#print axioms equality_case_12
#print axioms normalize_case_0
#print axioms normalize_case_1
#print axioms normalize_case_2
#print axioms normalize_case_3
#print axioms normalize_case_4
#print axioms normalize_case_5
#print axioms normalize_case_6
#print axioms normalize_case_7
#print axioms normalize_case_8
#print axioms normalize_case_9
#print axioms normalize_case_10
#print axioms normalize_case_11
#print axioms normalize_case_12
#print axioms normalize_case_13
end RewindDiagProof
