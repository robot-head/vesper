import ChildCustodyExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace ChildCustody

def replayFuel : Nat := 128

theorem binding_present (l : Lc) (i : UInt64) (b : Lb) (h : l.env[i.toNat]? = some b) :
    binding l i = b := by
  simp [binding, h, Id.run, pure]

theorem binding_missing (l : Lc) (i : UInt64) (h : l.env[i.toNat]? = none) :
    (binding l i).kind = 0 ∧ (binding l i).state = 2 := by
  simp [binding, h, Id.run, pure]

theorem owed_unsplit (l : Lc) (state : UInt64) (h : state < 3) :
    owed l state = (state == 0) := by
  simp [owed, state_debt, Id.run, pure, h, show ¬ 3 ≤ state from by rw [UInt64.le_iff_toNat_le]; have hh := UInt64.lt_iff_toNat_lt.mp h; omega]

theorem owed_split (l : Lc) (state : UInt64) (p : Part) (h : 3 ≤ state)
    (row : l.parts[state.toNat-3]? = some p) :
    owed l state = p.owed := by
  simp [owed, state_debt, Id.run, pure, h, (show ¬ state < 3 from by rw [UInt64.lt_iff_toNat_lt]; have hh := UInt64.le_iff_toNat_le.mp h; omega), row]

theorem owed_missing_split (l : Lc) (state : UInt64) (h : 3 ≤ state)
    (row : l.parts[state.toNat-3]? = none) :
    owed l state = true := by
  simp [owed, state_debt, Id.run, pure, h, (show ¬ state < 3 from by rw [UInt64.lt_iff_toNat_lt]; have hh := UInt64.le_iff_toNat_le.mp h; omega), row]

abbrev fieldLoop (f : Nat) (s : UInt64) (field : UInt32) (l : Lc) :=
  «$block_field_state_5$fuel» (m := Option) f s field l

theorem field_unsplit (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (h : s < 3) :
    «field_state$fuel» (m := Option) (f+3) l s field = some s := by
  simp [«field_state$fuel», «$block_field_state_0$fuel», «$block_field_state_1$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», «$block_field_state_5$fuel», «$block_field_state_7$fuel», «$block_field_state_8$fuel», «$block_field_state_6$fuel», «$block_field_state_9$fuel», «$block_field_state_10$fuel», «$block_field_state_11$fuel», «$block_field_state_12$fuel», «$block_field_state_13$fuel», «$block_field_state_14$fuel», «$block_field_state_15$fuel», h]

theorem field_entry (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (h : 3 ≤ s) :
    «field_state$fuel» (m := Option) (f+4) l s field = fieldLoop f s field l := by
  simp [«field_state$fuel», «$block_field_state_0$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», fieldLoop, (show ¬ s < 3 from by rw [UInt64.lt_iff_toNat_lt]; have hh := UInt64.le_iff_toNat_le.mp h; omega)]

theorem field_end (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (h : s < 3) :
    fieldLoop (f+3) s field l = some 0 := by
  simp [fieldLoop, «$block_field_state_0$fuel», «$block_field_state_1$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», «$block_field_state_5$fuel», «$block_field_state_7$fuel», «$block_field_state_8$fuel», «$block_field_state_6$fuel», «$block_field_state_9$fuel», «$block_field_state_10$fuel», «$block_field_state_11$fuel», «$block_field_state_12$fuel», «$block_field_state_13$fuel», «$block_field_state_14$fuel», «$block_field_state_15$fuel», (show ¬ 3 ≤ s from by rw [UInt64.le_iff_toNat_le]; have hh := UInt64.lt_iff_toNat_lt.mp h; omega)]

theorem field_hit (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (p : Part) (h : 3 ≤ s)
    (row : l.parts[s.toNat-3]? = some p) (name : p.name = field) :
    fieldLoop (f+4) s field l = some p.child := by
  simp [fieldLoop, «$block_field_state_0$fuel», «$block_field_state_1$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», «$block_field_state_5$fuel», «$block_field_state_7$fuel», «$block_field_state_8$fuel», «$block_field_state_6$fuel», «$block_field_state_9$fuel», «$block_field_state_10$fuel», «$block_field_state_11$fuel», «$block_field_state_12$fuel», «$block_field_state_13$fuel», «$block_field_state_14$fuel», «$block_field_state_15$fuel», h, row, name]

theorem field_missing (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (h : 3 ≤ s)
    (row : l.parts[s.toNat-3]? = none) :
    fieldLoop (f+3) s field l = some 1 := by
  simp [fieldLoop, «$block_field_state_0$fuel», «$block_field_state_1$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», «$block_field_state_5$fuel», «$block_field_state_7$fuel», «$block_field_state_8$fuel», «$block_field_state_6$fuel», «$block_field_state_9$fuel», «$block_field_state_10$fuel», «$block_field_state_11$fuel», «$block_field_state_12$fuel», «$block_field_state_13$fuel», «$block_field_state_14$fuel», «$block_field_state_15$fuel», h, row]

theorem field_next (f : Nat) (l : Lc) (s : UInt64) (field : UInt32) (p : Part) (h : 3 ≤ s)
    (row : l.parts[s.toNat-3]? = some p) (name : p.name ≠ field) :
    fieldLoop (f+7) s field l = fieldLoop f p.tail field l := by
  simp [fieldLoop, «$block_field_state_0$fuel», «$block_field_state_1$fuel», «$block_field_state_2$fuel», «$block_field_state_3$fuel», «$block_field_state_5$fuel», «$block_field_state_7$fuel», «$block_field_state_8$fuel», «$block_field_state_6$fuel», «$block_field_state_9$fuel», «$block_field_state_10$fuel», «$block_field_state_11$fuel», «$block_field_state_12$fuel», «$block_field_state_13$fuel», «$block_field_state_14$fuel», «$block_field_state_15$fuel», h, row, name]

inductive FieldTrace (l : Lc) (field : UInt32) : UInt64 → UInt64 → Nat → Prop where
  | endList (s : UInt64) (h : s < 3) : FieldTrace l field s 0 3
  | missing (s : UInt64) (h : 3 ≤ s) (row : l.parts[s.toNat-3]? = none) : FieldTrace l field s 1 3
  | found (s : UInt64) (p : Part) (h : 3 ≤ s) (row : l.parts[s.toNat-3]? = some p) (name : p.name = field) :
      FieldTrace l field s p.child 4
  | next (s : UInt64) (p : Part) (h : 3 ≤ s) (row : l.parts[s.toNat-3]? = some p) (name : p.name ≠ field)
      {out : UInt64} {cost : Nat} (t : FieldTrace l field p.tail out cost) :
      FieldTrace l field s out (cost+7)

theorem field_trace (l : Lc) (field : UInt32) {s out : UInt64} {cost : Nat} (t : FieldTrace l field s out cost) :
    fieldLoop cost s field l = some out := by
  induction t with
  | endList s h => exact field_end 0 l s field h
  | missing s h row => exact field_missing 0 l s field h row
  | found s p h row name => exact field_hit 0 l s field p h row name
  | next s p h row name t ih => exact (field_next _ l s field p h row name).trans ih

theorem field_entry_trace (l : Lc) (field : UInt32) {s out : UInt64} {cost : Nat} (h : 3 ≤ s)
    (t : FieldTrace l field s out cost) :
    «field_state$fuel» (m := Option) (cost+4) l s field = some out := by
  exact (field_entry cost l s field h).trans (field_trace l field t)

theorem child_pending (f : Nat) (l : Lc) (c : ChildLoan) (h : c.pending ≠ 0) :
    «child_live$fuel» (m := Option) (f+3) l c = some true := by
  simp [«child_live$fuel», «$block_child_live_0$fuel», «$block_child_live_1$fuel», «$block_child_live_2$fuel», «$block_child_live_3$fuel», «$block_child_live_5$fuel», «$block_child_live_6$fuel», «$block_child_live_7$fuel», «$block_child_live_8$fuel», «$block_child_live_9$fuel», «$block_child_live_10$fuel», h]

theorem child_no_debt (f : Nat) (l : Lc) (c : ChildLoan) (h : c.pending = 0)
    (debt : owed l (binding l c.owner).state = false) :
    «child_live$fuel» (m := Option) (f+6) l c = some false := by
  simp [«child_live$fuel», «$block_child_live_0$fuel», «$block_child_live_1$fuel», «$block_child_live_2$fuel», «$block_child_live_3$fuel», «$block_child_live_5$fuel», «$block_child_live_6$fuel», «$block_child_live_7$fuel», «$block_child_live_8$fuel», «$block_child_live_9$fuel», «$block_child_live_10$fuel», h, debt]

theorem child_whole_live (f : Nat) (l : Lc) (c : ChildLoan) (h : c.pending = 0)
    (debt : owed l (binding l c.owner).state = true) (member : c.member = 4294967295) :
    «child_live$fuel» (m := Option) (f+8) l c = some true := by
  simp [«child_live$fuel», «$block_child_live_0$fuel», «$block_child_live_1$fuel», «$block_child_live_2$fuel», «$block_child_live_3$fuel», «$block_child_live_5$fuel», «$block_child_live_6$fuel», «$block_child_live_7$fuel», «$block_child_live_8$fuel», «$block_child_live_9$fuel», «$block_child_live_10$fuel», h, debt, member]

theorem child_field_live (f : Nat) (l : Lc) (c : ChildLoan) (s : UInt64) (h : c.pending = 0)
    (debt : owed l (binding l c.owner).state = true) (member : c.member ≠ 4294967295)
    (field : «field_state$fuel» (m := Option) (f+2) l (binding l c.owner).state c.member = some s) :
    «child_live$fuel» (m := Option) (f+8) l c = some (owed l s) := by
  simp [«child_live$fuel», «$block_child_live_0$fuel», «$block_child_live_1$fuel», «$block_child_live_2$fuel», «$block_child_live_3$fuel», «$block_child_live_5$fuel», «$block_child_live_6$fuel», «$block_child_live_7$fuel», «$block_child_live_8$fuel», «$block_child_live_9$fuel», «$block_child_live_10$fuel», h, debt, member, field]

theorem first_fault_new (l : Lc) (code : UInt8) (site : Ex) (h : l.fault.code = 0) :
    report_stream_control l code site = ((), {l with fault := ⟨code,4294967295,0,site.s0,site.s1,l.func⟩}) := by
  simp [report_stream_control, Id.run, pure, h]

theorem first_fault_stays (l : Lc) (code : UInt8) (site : Ex) (h : l.fault.code ≠ 0) :
    report_stream_control l code site = ((), l) := by
  simp [report_stream_control, Id.run, pure, h]

abbrev releaseLoop (f : Nat) (i b k : UInt64) (rows : Array ChildLoan) (lo hi : UInt64) :=
  «$block_release_children_1$fuel» (m := Option) f i b k rows hi lo

theorem release_start (f : Nat) (rows : Array ChildLoan) (lo hi : UInt64) :
    «release_children$fuel» (m := Option) (f+2) rows lo hi = releaseLoop f 0 rows.size.toUInt64 0 rows lo hi := by
  simp [«release_children$fuel», «$block_release_children_0$fuel», releaseLoop]

theorem release_done (f : Nat) (i b k : UInt64) (rows : Array ChildLoan) (lo hi : UInt64)
    (h : ¬ i < b) :
    releaseLoop (f+2) i b k rows lo hi = some ((),rows.extract 0 k.toNat) := by
  simp [releaseLoop, «$block_release_children_1$fuel», «$block_release_children_3$fuel», h]

theorem release_drop (f : Nat) (i b k : UInt64) (rows : Array ChildLoan) (lo hi : UInt64) (c : ChildLoan)
    (h : i < b) (row : rows[i.toNat]? = some c) (pending : c.pending = 0)
    (lower : lo ≤ c.owner) (upper : c.owner < hi) :
    releaseLoop (f+11) i b k rows lo hi = releaseLoop f (i+1) b k rows lo hi := by
  simp [releaseLoop, «$block_release_children_1$fuel», «$block_release_children_2$fuel», «$block_release_children_5$fuel», «$block_release_children_4$fuel», «$block_release_children_8$fuel», «$block_release_children_9$fuel», «$block_release_children_10$fuel», «$block_release_children_11$fuel», «$block_release_children_12$fuel», «$block_release_children_13$fuel», «$block_release_children_14$fuel», «$block_release_children_15$fuel», «$block_release_children_16$fuel», «$block_release_children_18$fuel», «$block_release_children_19$fuel», «$block_release_children_20$fuel», «$block_release_children_21$fuel», «$block_release_children_22$fuel», h, row, pending, lower, upper]

def retainedRow (rows : Array ChildLoan) (i k : UInt64) (c : ChildLoan) :=
  if k = i then rows else rows.setIfInBounds k.toNat c

theorem release_keep (f : Nat) (i b k : UInt64) (rows : Array ChildLoan) (lo hi : UInt64) (c : ChildLoan)
    (h : i < b) (row : rows[i.toNat]? = some c)
    (keep : ¬ (c.pending = 0 ∧ lo ≤ c.owner ∧ c.owner < hi)) :
    releaseLoop (f+14) i b k rows lo hi = releaseLoop f (i+1) b (k+1) (retainedRow rows i k c) lo hi := by
  by_cases p : c.pending = 0 <;> by_cases low : lo ≤ c.owner <;> by_cases up : c.owner < hi <;>
    by_cases eq : k = i <;> simp [releaseLoop, «$block_release_children_1$fuel», «$block_release_children_2$fuel», «$block_release_children_5$fuel», «$block_release_children_4$fuel», «$block_release_children_8$fuel», «$block_release_children_9$fuel», «$block_release_children_10$fuel», «$block_release_children_11$fuel», «$block_release_children_12$fuel», «$block_release_children_13$fuel», «$block_release_children_14$fuel», «$block_release_children_15$fuel», «$block_release_children_16$fuel», «$block_release_children_18$fuel», «$block_release_children_19$fuel», «$block_release_children_20$fuel», «$block_release_children_21$fuel», «$block_release_children_22$fuel», h, row, p, low, up, eq, retainedRow, inc, keep] at *

abbrev attachLoop (f : Nat) (i b : UInt64) (rows : Array ChildLoan) (c : ChildLoan) :=
  «$block_attach_child_1$fuel» (m := Option) f i b rows c

def sameChild (x y : ChildLoan) : Prop :=
  x.owner = y.owner ∧ x.member = y.member ∧ x.pending = y.pending ∧ x.loan.binding = y.loan.binding ∧
    x.loan.start = y.loan.start ∧ x.loan.count = y.loan.count ∧ x.loan.exclusive = y.loan.exclusive ∧ x.loan.kind = y.loan.kind

theorem attach_start (f : Nat) (rows : Array ChildLoan) (c : ChildLoan) :
    «attach_child$fuel» (m := Option) (f+2) rows c = attachLoop f 0 rows.size.toUInt64 rows c := by
  simp [«attach_child$fuel», «$block_attach_child_0$fuel», attachLoop]

theorem attach_end (f : Nat) (i b : UInt64) (rows : Array ChildLoan) (c : ChildLoan) (h : ¬ i < b) :
    attachLoop (f+2) i b rows c = some ((),rows.push c) := by
  simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_3$fuel», h]

theorem attach_match (f : Nat) (i b : UInt64) (rows : Array ChildLoan) (c x : ChildLoan)
    (h : i < b) (row : rows[i.toNat]? = some x) (eq : sameChild x c) :
    attachLoop (f+18) i b rows c = some ((),rows) := by
  rcases eq with ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩
  simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h, row, e1,e2,e3,e4,e5,e6,e7,e8]

theorem attach_miss (f : Nat) (i b : UInt64) (rows : Array ChildLoan) (c x : ChildLoan)
    (h : i < b) (row : rows[i.toNat]? = some x) (ne : ¬ sameChild x c) :
    attachLoop (f+21) i b rows c = attachLoop f (i+1) b rows c := by
  by_cases e1 : x.owner = c.owner
  · by_cases e2 : x.member = c.member
    · by_cases e3 : x.pending = c.pending
      · by_cases e4 : x.loan.binding = c.loan.binding
        · by_cases e5 : x.loan.start = c.loan.start
          · by_cases e6 : x.loan.count = c.loan.count
            · by_cases e7 : x.loan.exclusive = c.loan.exclusive
              · have e8 : x.loan.kind ≠ c.loan.kind := fun e => ne ⟨e1,e2,e3,e4,e5,e6,e7,e⟩
                simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3,e4,e5,e6,e7,e8]
              · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3,e4,e5,e6,e7]
            · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3,e4,e5,e6]
          · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3,e4,e5]
        · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3,e4]
      · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2,e3]
    · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1,e2]
  · simp [attachLoop, «$block_attach_child_1$fuel», «$block_attach_child_2$fuel», «$block_attach_child_5$fuel», «$block_attach_child_7$fuel», «$block_attach_child_8$fuel», «$block_attach_child_9$fuel», «$block_attach_child_10$fuel», «$block_attach_child_11$fuel», «$block_attach_child_12$fuel», «$block_attach_child_13$fuel», «$block_attach_child_14$fuel», «$block_attach_child_15$fuel», «$block_attach_child_16$fuel», «$block_attach_child_17$fuel», «$block_attach_child_18$fuel», «$block_attach_child_19$fuel», «$block_attach_child_20$fuel», «$block_attach_child_21$fuel», «$block_attach_child_22$fuel», «$block_attach_child_23$fuel», «$block_attach_child_24$fuel», «$block_attach_child_25$fuel», «$block_attach_child_26$fuel», «$block_attach_child_27$fuel», «$block_attach_child_28$fuel», «$block_attach_child_29$fuel», «$block_attach_child_30$fuel», «$block_attach_child_4$fuel», «$block_attach_child_32$fuel», h,row,e1]


inductive AttachTrace (rows : Array ChildLoan) (c : ChildLoan) (b : UInt64) : UInt64 → Array ChildLoan → Nat → Prop where
  | done (i : UInt64) (h : ¬ i < b) : AttachTrace rows c b i (rows.push c) 2
  | found (i : UInt64) (x : ChildLoan) (h : i < b) (row : rows[i.toNat]? = some x) (eq : sameChild x c) :
      AttachTrace rows c b i rows 18
  | miss (i : UInt64) (x : ChildLoan) (h : i < b) (row : rows[i.toNat]? = some x) (ne : ¬ sameChild x c)
      {out : Array ChildLoan} {cost : Nat} (t : AttachTrace rows c b (i+1) out cost) :
      AttachTrace rows c b i out (cost+21)

theorem attach_trace {rows c b i out cost} (t : AttachTrace rows c b i out cost) :
    attachLoop cost i b rows c = some ((),out) := by
  induction t with
  | done i h => exact attach_end 0 i b rows c h
  | found i x h row eq => exact attach_match 0 i b rows c x h row eq
  | miss i x h row ne t ih => exact (attach_miss _ i b rows c x h row ne).trans ih

theorem attach_entry_trace {rows c out cost} (t : AttachTrace rows c rows.size.toUInt64 0 out cost) :
    «attach_child$fuel» (m := Option) (cost+2) rows c = some ((),out) := by
  exact (attach_start cost rows c).trans (attach_trace t)

theorem attach_preserves_prefix {rows c b i out cost} (t : AttachTrace rows c b i out cost) :
    out = rows ∨ out = rows.push c := by
  induction t with
  | done => exact Or.inr rfl
  | found => exact Or.inl rfl
  | miss _ _ _ _ _ _ ih => exact ih

inductive ReleaseTrace (lo hi b : UInt64) : UInt64 → UInt64 → Array ChildLoan → Array ChildLoan → Nat → Prop where
  | done (i k : UInt64) (rows : Array ChildLoan) (h : ¬ i < b) :
      ReleaseTrace lo hi b i k rows (rows.extract 0 k.toNat) 2
  | drop (i k : UInt64) (rows : Array ChildLoan) (c : ChildLoan)
      (h : i < b) (row : rows[i.toNat]? = some c) (p : c.pending = 0) (l : lo ≤ c.owner) (u : c.owner < hi)
      {out : Array ChildLoan} {cost : Nat} (t : ReleaseTrace lo hi b (i+1) k rows out cost) :
      ReleaseTrace lo hi b i k rows out (cost+11)
  | keep (i k : UInt64) (rows : Array ChildLoan) (c : ChildLoan)
      (h : i < b) (row : rows[i.toNat]? = some c) (p : ¬ (c.pending = 0 ∧ lo ≤ c.owner ∧ c.owner < hi))
      {out : Array ChildLoan} {cost : Nat} (t : ReleaseTrace lo hi b (i+1) (k+1) (retainedRow rows i k c) out cost) :
      ReleaseTrace lo hi b i k rows out (cost+14)

theorem release_trace {lo hi b i k rows out cost} (t : ReleaseTrace lo hi b i k rows out cost) :
    releaseLoop cost i b k rows lo hi = some ((),out) := by
  induction t with
  | done i k rows h => exact release_done 0 i b k rows lo hi h
  | drop i k rows c h row p l u t ih => exact (release_drop _ i b k rows lo hi c h row p l u).trans ih
  | keep i k rows c h row p t ih => exact (release_keep _ i b k rows lo hi c h row p).trans ih

theorem release_entry_trace {lo hi rows out cost} (t : ReleaseTrace lo hi rows.size.toUInt64 0 0 rows out cost) :
    «release_children$fuel» (m := Option) (cost+2) rows lo hi = some ((),out) := by
  exact (release_start cost rows lo hi).trans (release_trace t)

abbrev snapshotLoop (f : Nat) (i b : UInt64) (acc : Array ChildLoan) (l : Lc) :=
  «$block_live_children_4$fuel» (m := Option) f i b acc l

theorem snapshot_none (f : Nat) (l : Lc) :
    «live_children$fuel» (m := Option) (f+4) l false = some #[] := by
  simp [«live_children$fuel»]

theorem snapshot_start (f : Nat) (l : Lc) :
    «live_children$fuel» (m := Option) (f+3) l true =
      snapshotLoop f 0 l.nursery.active.size.toUInt64 #[] l := by
  simp [«live_children$fuel», snapshotLoop]

theorem snapshot_done (f : Nat) (l : Lc) (i b : UInt64) (acc : Array ChildLoan) (h : ¬ i < b) :
    snapshotLoop (f+3) i b acc l = some acc := by
  simp [snapshotLoop, «$block_live_children_4$fuel», «$block_live_children_6$fuel», h]

theorem snapshot_pending (f : Nat) (l : Lc) (i b : UInt64) (acc : Array ChildLoan) (c : ChildLoan)
    (h : i < b) (row : l.nursery.active[i.toNat]? = some c) (p : c.pending ≠ 0) :
    snapshotLoop (f+9) i b acc l = snapshotLoop f (i+1) b acc l := by
  simp [snapshotLoop, «$block_live_children_4$fuel», «$block_live_children_5$fuel», «$block_live_children_8$fuel», «$block_live_children_10$fuel», «$block_live_children_11$fuel», «$block_live_children_12$fuel», «$block_live_children_13$fuel», «$block_live_children_14$fuel», «$block_live_children_15$fuel», «$block_live_children_7$fuel», «$block_live_children_16$fuel», h,row,p]

theorem snapshot_checked (f : Nat) (l : Lc) (i b : UInt64) (acc : Array ChildLoan) (c : ChildLoan) (v : Bool)
    (h : i < b) (row : l.nursery.active[i.toNat]? = some c) (p : c.pending = 0)
    (live : «child_live$fuel» (m := Option) (f+5) l c = some v) :
    snapshotLoop (f+9) i b acc l = snapshotLoop f (i+1) b (if v then acc.push c else acc) l := by
  cases v <;> simp [snapshotLoop, «$block_live_children_4$fuel», «$block_live_children_5$fuel», «$block_live_children_8$fuel», «$block_live_children_10$fuel», «$block_live_children_11$fuel», «$block_live_children_12$fuel», «$block_live_children_13$fuel», «$block_live_children_14$fuel», «$block_live_children_15$fuel», «$block_live_children_7$fuel», «$block_live_children_16$fuel», h,row,p,live]

inductive SnapshotTrace (l : Lc) (b : UInt64) : UInt64 → Array ChildLoan → Array ChildLoan → Nat → Prop where
  | done (i : UInt64) (acc : Array ChildLoan) (h : ¬ i < b) : SnapshotTrace l b i acc acc 3
  | pending (i : UInt64) (acc : Array ChildLoan) (c : ChildLoan) (h : i < b)
      (row : l.nursery.active[i.toNat]? = some c) (p : c.pending ≠ 0)
      {out : Array ChildLoan} {cost : Nat} (t : SnapshotTrace l b (i+1) acc out cost) :
      SnapshotTrace l b i acc out (cost+9)
  | checked (i : UInt64) (acc : Array ChildLoan) (c : ChildLoan) (v : Bool) (h : i < b)
      (row : l.nursery.active[i.toNat]? = some c) (p : c.pending = 0)
      {out : Array ChildLoan} {cost : Nat}
      (live : «child_live$fuel» (m := Option) (cost+5) l c = some v)
      (t : SnapshotTrace l b (i+1) (if v then acc.push c else acc) out cost) :
      SnapshotTrace l b i acc out (cost+9)

theorem snapshot_trace {l b i acc out cost} (t : SnapshotTrace l b i acc out cost) :
    snapshotLoop cost i b acc l = some out := by
  induction t with
  | done i acc h => exact snapshot_done 0 l i b acc h
  | pending i acc c h row p t ih => exact (snapshot_pending _ l i b acc c h row p).trans ih
  | checked i acc c v h row p live t ih => exact (snapshot_checked _ l i b acc c v h row p live).trans ih

theorem snapshot_entry_trace {l out cost} (t : SnapshotTrace l l.nursery.active.size.toUInt64 0 #[] out cost) :
    «live_children$fuel» (m := Option) (cost+3) l true = some out := by
  exact (snapshot_start cost l).trans (snapshot_trace t)

abbrev storeLoop (f : Nat) (i b : UInt64) (site : Ex) (dest : Array UInt64) (l : Lc) (loan : ArgumentLoan) :=
  «$block_store_child_1$fuel» (m := Option) f i b site dest l loan

theorem store_start (f : Nat) (l : Lc) (dest : Array UInt64) (loan : ArgumentLoan) (site : Ex) :
    «store_child$fuel» (m := Option) (f+2) l dest loan site = storeLoop f 0 dest.size.toUInt64 site dest l loan := by
  simp [«store_child$fuel», storeLoop]

theorem store_done (f : Nat) (l : Lc) (dest : Array UInt64) (loan : ArgumentLoan) (site : Ex) (i b : UInt64)
    (h : ¬ i < b) :
    storeLoop (f+2) i b site dest l loan = some ((),l) := by
  simp [storeLoop, «$block_store_child_1$fuel», «$block_store_child_3$fuel», h]

theorem store_refused (f : Nat) (l : Lc) (dest : Array UInt64) (loan : ArgumentLoan) (site : Ex) (i b owner : UInt64)
    (h : i < b) (row : dest[i.toNat]? = some owner) (kind : (binding l owner).kind ≠ 1) :
    storeLoop (f+7) i b site dest l loan =
      storeLoop f (i+1) b site dest (report_stream_control l 30 site).2 loan := by
  simp [storeLoop, «$block_store_child_1$fuel», «$block_store_child_2$fuel», «$block_store_child_5$fuel», «$block_store_child_7$fuel», «$block_store_child_9$fuel», «$block_store_child_4$fuel», «$block_store_child_10$fuel», h,row,kind]
  by_cases noFault : l.fault.code = 0
  · rw [first_fault_new l 30 site noFault]
  · rw [first_fault_stays l 30 site noFault]

theorem store_owned (f : Nat) (l : Lc) (dest : Array UInt64) (loan : ArgumentLoan) (site : Ex) (i b owner : UInt64)
    (h : i < b) (row : dest[i.toNat]? = some owner) (kind : (binding l owner).kind = 1)
    (out : Array ChildLoan)
    (attach : «attach_child$fuel» (m := Option) (f+3) l.nursery.active ⟨owner,4294967295,0,loan⟩ = some ((),out)) :
    storeLoop (f+7) i b site dest l loan =
      storeLoop f (i+1) b site dest {l with nursery := {l.nursery with active := out}} loan := by
  simp [storeLoop, «$block_store_child_1$fuel», «$block_store_child_2$fuel», «$block_store_child_5$fuel», «$block_store_child_8$fuel», «$block_store_child_9$fuel», «$block_store_child_4$fuel», «$block_store_child_10$fuel», h,row,kind,attach]

theorem observed_live_observe_0 : «live_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_live_observe_1 : «live_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_live_observe_2 : «live_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_live_observe_3 : «live_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_live_observe_4 : «live_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_live_observe_5 : «live_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_live_observe_6 : «live_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_live_observe_7 : «live_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_live_observe_8 : «live_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_snapshot_observe_0 : «snapshot_observe$fuel» (m := Option) replayFuel = some true := by decide +kernel
theorem observed_release_observe_0 : «release_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_release_observe_1 : «release_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_release_observe_2 : «release_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_attach_observe_0 : «attach_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_attach_observe_1 : «attach_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_attach_observe_2 : «attach_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_attach_observe_3 : «attach_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_attach_observe_4 : «attach_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_attach_observe_5 : «attach_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_attach_observe_6 : «attach_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_attach_observe_7 : «attach_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_attach_observe_8 : «attach_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_store_observe_0 : «store_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_store_observe_1 : «store_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_store_observe_2 : «store_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_store_observe_3 : «store_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_store_observe_4 : «store_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel

end ChildCustody

#print axioms ChildCustody.binding_present
#print axioms ChildCustody.binding_missing
#print axioms ChildCustody.owed_unsplit
#print axioms ChildCustody.owed_split
#print axioms ChildCustody.owed_missing_split
#print axioms ChildCustody.field_unsplit
#print axioms ChildCustody.field_entry
#print axioms ChildCustody.field_end
#print axioms ChildCustody.field_hit
#print axioms ChildCustody.field_missing
#print axioms ChildCustody.field_next
#print axioms ChildCustody.field_trace
#print axioms ChildCustody.field_entry_trace
#print axioms ChildCustody.child_pending
#print axioms ChildCustody.child_no_debt
#print axioms ChildCustody.child_whole_live
#print axioms ChildCustody.child_field_live
#print axioms ChildCustody.first_fault_new
#print axioms ChildCustody.first_fault_stays
#print axioms ChildCustody.release_start
#print axioms ChildCustody.release_done
#print axioms ChildCustody.release_drop
#print axioms ChildCustody.release_keep
#print axioms ChildCustody.attach_start
#print axioms ChildCustody.attach_end
#print axioms ChildCustody.attach_match
#print axioms ChildCustody.attach_miss
#print axioms ChildCustody.attach_trace
#print axioms ChildCustody.attach_entry_trace
#print axioms ChildCustody.attach_preserves_prefix
#print axioms ChildCustody.release_trace
#print axioms ChildCustody.release_entry_trace
#print axioms ChildCustody.snapshot_none
#print axioms ChildCustody.snapshot_start
#print axioms ChildCustody.snapshot_done
#print axioms ChildCustody.snapshot_pending
#print axioms ChildCustody.snapshot_checked
#print axioms ChildCustody.snapshot_trace
#print axioms ChildCustody.snapshot_entry_trace
#print axioms ChildCustody.store_start
#print axioms ChildCustody.store_done
#print axioms ChildCustody.store_refused
#print axioms ChildCustody.store_owned
#print axioms ChildCustody.observed_live_observe_0
#print axioms ChildCustody.observed_live_observe_1
#print axioms ChildCustody.observed_live_observe_2
#print axioms ChildCustody.observed_live_observe_3
#print axioms ChildCustody.observed_live_observe_4
#print axioms ChildCustody.observed_live_observe_5
#print axioms ChildCustody.observed_live_observe_6
#print axioms ChildCustody.observed_live_observe_7
#print axioms ChildCustody.observed_live_observe_8
#print axioms ChildCustody.observed_snapshot_observe_0
#print axioms ChildCustody.observed_release_observe_0
#print axioms ChildCustody.observed_release_observe_1
#print axioms ChildCustody.observed_release_observe_2
#print axioms ChildCustody.observed_attach_observe_0
#print axioms ChildCustody.observed_attach_observe_1
#print axioms ChildCustody.observed_attach_observe_2
#print axioms ChildCustody.observed_attach_observe_3
#print axioms ChildCustody.observed_attach_observe_4
#print axioms ChildCustody.observed_attach_observe_5
#print axioms ChildCustody.observed_attach_observe_6
#print axioms ChildCustody.observed_attach_observe_7
#print axioms ChildCustody.observed_attach_observe_8
#print axioms ChildCustody.observed_store_observe_0
#print axioms ChildCustody.observed_store_observe_1
#print axioms ChildCustody.observed_store_observe_2
#print axioms ChildCustody.observed_store_observe_3
#print axioms ChildCustody.observed_store_observe_4
