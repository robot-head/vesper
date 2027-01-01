import ModalUsageExtract

namespace Vesper.ModalUsageProof

set_option linter.unusedSimpArgs false

def sinkPass : UInt8 := 2
def linearMask : UInt64 := 4
def affineMask : UInt64 := 2
def lifoMask : UInt64 := 256

def report (s : Flow) (reason : GateReason) (e : ExprNode) : Flow :=
  {s with error := (match s.error with | some prior => some prior | .none => some ⟨reason,UInt64.ofInt e.start.toNat,UInt64.ofInt e.end.toNat⟩)}

theorem first_error (s : Flow) (reason : GateReason) (e : ExprNode) :
    (fail s reason e).2 = report s reason e := by
  cases s with
  | mk a b c err d f t =>
    cases err <;> simp [fail, report, reject_gate, Id.run, pure]

theorem bind_exact (s : Flow) (name : UInt32) (v : Value) (ghost borrowed : Bool) :
    (bind s name v ghost borrowed).2 =
      {s with
        locals := s.locals.push ⟨name,v,ghost,borrowed,4294967295⟩
        stack := (if !borrowed && (v.bits &&& lifoMask != 0) then s.stack.push s.locals.size.toUInt64 else s.stack)
        usage := (if !borrowed && (v.bits &&& (linearMask ||| affineMask) != 0)
          then s.usage.push ⟨s.locals.size.toUInt64, v.bits &&& linearMask != 0, false⟩
          else s.usage)} := by
  cases borrowed <;> simp [bind, acquire, push_local, lifoMask, linearMask, affineMask, none, Id.run, pure]
  <;> split <;> split <;> simp_all

theorem snapshot_exact (s : Flow) : snapshot s = s.usage := by simp [snapshot]
theorem end_locals_exact (rows : Array Local) (mark : UInt64) :
    (end_locals rows mark).2 = rows.extract 0 mark.toNat := rfl

def consumeSelected (s : Flow) (i : UInt64) (r : Obligation) (e : ExprNode) (id : UInt64) (pass : UInt8) : Flow :=
  if r.moved || (pass == sinkPass && (id < s.capture_from || id < s.loop_floor))
  then report s .Reused e
  else if pass == sinkPass then {s with usage := s.usage.setIfInBounds i.toNat {r with moved := true}}
  else s

def matchFuel : Nat := 16

theorem consume_match (f : Nat) (s : Flow) (i n id : UInt64) (e : ExprNode) (pass : UInt8)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (same : r.id = id) :
    «$block_consume_1$fuel» (m := Option) (f+matchFuel) i n e id pass s =
      some ((),consumeSelected s i r e id pass) := by
  unfold matchFuel
  rw [«$block_consume_1$fuel»]
  simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_consume_2$fuel», row,
    «$block_consume_5$fuel», beq_iff_eq, same, «$block_consume_7$fuel»]
  cases rm : r.moved <;> by_cases sp : pass = (2 : UInt8) <;>
    by_cases cap : id < s.capture_from <;> by_cases lp : id < s.loop_floor <;>
    simp [rm, sp, cap, lp, sinkPass, consumeSelected, first_error, report]

def consumeSkipFuel : Nat := 7
theorem consume_skip (f : Nat) (s : Flow) (i n id : UInt64) (e : ExprNode) (pass : UInt8)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (different : r.id ≠ id) :
    «$block_consume_1$fuel» (m := Option) (f+consumeSkipFuel) i n e id pass s =
      «$block_consume_1$fuel» (m := Option) f (i+1) n e id pass s := by
  unfold consumeSkipFuel
  rw [«$block_consume_1$fuel»]
  simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_consume_2$fuel», row,
    «$block_consume_5$fuel», beq_iff_eq, different, «$block_consume_8$fuel», «$block_consume_9$fuel»,
    «$block_consume_4$fuel», «$block_consume_26$fuel»]

theorem consume_stop (f : Nat) (s : Flow) (n id : UInt64) (e : ExprNode) (pass : UInt8) :
    «$block_consume_1$fuel» (m := Option) (f+matchFuel) n n e id pass s = some ((),s) := by
  unfold matchFuel
  rw [«$block_consume_1$fuel»]
  simp [«$block_consume_3$fuel»]


theorem word_eq (n : Nat) (h : n < 2^64) : n.toUInt64.toNat = n := Nat.mod_eq_of_lt h

theorem word_step (i : Nat) (h : i+1 < 2^64) :
    i.toUInt64 + 1 = (i+1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, word_eq i (by omega), word_eq (i+1) h]
  change (i+1) % (2^64) = i+1
  exact Nat.mod_eq_of_lt h

theorem consume_prefix (s : Flow) (n id : UInt64) (e : ExprNode) (pass : UInt8)
    (i k f : Nat) (fits : i+k ≤ n.toNat)
    (rows : ∀ j, j < k → ∃ r, s.usage[i+j]? = some r ∧ r.id ≠ id) :
    «$block_consume_1$fuel» (m := Option) (f+consumeSkipFuel*k) i.toUInt64 n e id pass s =
      «$block_consume_1$fuel» (m := Option) f (i+k).toUInt64 n e id pass s := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,row,other⟩ := rows 0 (by omega)
    simp at row
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    have get : s.usage[i.toUInt64.toNat]? = some r := by rw [word_eq i (by omega)]; exact row
    rw [show f+consumeSkipFuel*(k+1) = (f+consumeSkipFuel*k)+consumeSkipFuel by simp [Nat.mul_succ, Nat.add_assoc],
      consume_skip _ _ _ _ _ _ _ _ more get other, word_step i (by omega)]
    rw [ih (i+1) (by omega) (by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rows (j+1) (by omega))]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem consume_first (s : Flow) (id : UInt64) (e : ExprNode) (pass : UInt8)
    (k f : Nat) (r : Obligation) (fits : s.usage.size < 2^64) (within : k < s.usage.size)
    (found : s.usage[k]? = some r) (same : r.id = id)
    (earlier : ∀ j, j < k → ∃ x, s.usage[j]? = some x ∧ x.id ≠ id) :
    «consume$fuel» (m := Option) (f+matchFuel+consumeSkipFuel*k+2) s id e pass =
      some ((),consumeSelected s k.toUInt64 r e id pass) := by
  simp only [«consume$fuel», «$block_consume_0$fuel»]
  have h := word_eq s.usage.size fits
  change «$block_consume_1$fuel» (m := Option) (f+matchFuel+consumeSkipFuel*k) (Nat.toUInt64 0) _ _ _ _ _ = _
  rw [consume_prefix s s.usage.size.toUInt64 id e pass 0 k (f+matchFuel) (by rw [h]; omega)
    (by simpa using earlier)]
  simp only [Nat.zero_add]
  apply consume_match
  · exact UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq k (by omega), h]; exact within)
  · rw [word_eq k (by omega)]; exact found
  · exact same

theorem consume_missing (s : Flow) (id : UInt64) (e : ExprNode) (pass : UInt8)
    (f : Nat) (fits : s.usage.size < 2^64)
    (noneMatch : ∀ j, j < s.usage.size → ∃ x, s.usage[j]? = some x ∧ x.id ≠ id) :
    «consume$fuel» (m := Option) (f+matchFuel+consumeSkipFuel*s.usage.size+2) s id e pass =
      some ((),s) := by
  simp only [«consume$fuel», «$block_consume_0$fuel»]
  change «$block_consume_1$fuel» (m := Option) (f+matchFuel+consumeSkipFuel*s.usage.size) (Nat.toUInt64 0) _ _ _ _ _ = _
  rw [consume_prefix s s.usage.size.toUInt64 id e pass 0 s.usage.size (f+matchFuel)
    (by rw [word_eq _ fits]; omega) (by simpa using noneMatch)]
  simpa only [Nat.zero_add] using consume_stop f s s.usage.size.toUInt64 id e pass


def Due (mark : UInt64) (r : Obligation) : Prop :=
  mark ≤ r.id ∧ r.linear = true ∧ r.moved = false

def exhaustSkipFuel : Nat := 11

theorem exhaust_hit (f : Nat) (s : Flow) (i n mark : UInt64) (e : ExprNode)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (due : Due mark r) :
    «$block_exhaust_1$fuel» (m := Option) (f+matchFuel) i n e mark s =
      some ((),report s .Unconsumed e) := by
  obtain ⟨range, lin, live⟩ := due
  unfold matchFuel
  rw [«$block_exhaust_1$fuel»]
  simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_exhaust_2$fuel», row,
    «$block_exhaust_5$fuel», range, «$block_exhaust_7$fuel», lin, «$block_exhaust_9$fuel»,
    «$block_exhaust_10$fuel», live, «$block_exhaust_12$fuel», «$block_exhaust_13$fuel»]
  simp [first_error, report]

theorem exhaust_skip (f : Nat) (s : Flow) (i n mark : UInt64) (e : ExprNode)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (notDue : ¬ Due mark r) :
    «$block_exhaust_1$fuel» (m := Option) (f+exhaustSkipFuel) i n e mark s =
      «$block_exhaust_1$fuel» (m := Option) f (i+1) n e mark s := by
  unfold exhaustSkipFuel
  rw [«$block_exhaust_1$fuel»]
  simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_exhaust_2$fuel», row, «$block_exhaust_5$fuel»]
  by_cases range : mark ≤ r.id <;> cases lin : r.linear <;> cases live : r.moved <;>
    simp [Due, range, lin, live] at notDue <;>
    simp only [range, lin, live, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      «$block_exhaust_7$fuel», «$block_exhaust_8$fuel», «$block_exhaust_9$fuel»,
      «$block_exhaust_10$fuel», «$block_exhaust_11$fuel», «$block_exhaust_12$fuel»,
      «$block_exhaust_14$fuel», «$block_exhaust_15$fuel», «$block_exhaust_4$fuel», «$block_exhaust_17$fuel»]

theorem exhaust_stop (f : Nat) (s : Flow) (n mark : UInt64) (e : ExprNode) :
    «$block_exhaust_1$fuel» (m := Option) (f+matchFuel) n n e mark s = some ((),s) := by
  unfold matchFuel
  rw [«$block_exhaust_1$fuel»]
  simp [«$block_exhaust_3$fuel»]

theorem exhaust_prefix (s : Flow) (n mark : UInt64) (e : ExprNode)
    (i k f : Nat) (fits : i+k ≤ n.toNat)
    (rows : ∀ j, j < k → ∃ r, s.usage[i+j]? = some r ∧ ¬ Due mark r) :
    «$block_exhaust_1$fuel» (m := Option) (f+exhaustSkipFuel*k) i.toUInt64 n e mark s =
      «$block_exhaust_1$fuel» (m := Option) f (i+k).toUInt64 n e mark s := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,row,other⟩ := rows 0 (by omega)
    simp at row
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    have get : s.usage[i.toUInt64.toNat]? = some r := by rw [word_eq i (by omega)]; exact row
    rw [show f+exhaustSkipFuel*(k+1) = (f+exhaustSkipFuel*k)+exhaustSkipFuel by simp [Nat.mul_succ, Nat.add_assoc],
      exhaust_skip _ _ _ _ _ _ _ more get other, word_step i (by omega)]
    rw [ih (i+1) (by omega) (by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rows (j+1) (by omega))]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem exhaust_first (s : Flow) (mark : UInt64) (e : ExprNode)
    (k f : Nat) (r : Obligation) (fits : s.usage.size < 2^64) (within : k < s.usage.size)
    (found : s.usage[k]? = some r) (due : Due mark r)
    (earlier : ∀ j, j < k → ∃ x, s.usage[j]? = some x ∧ ¬ Due mark x) :
    «exhaust$fuel» (m := Option) (f+matchFuel+exhaustSkipFuel*k+2) s mark e =
      some ((),report s .Unconsumed e) := by
  simp only [«exhaust$fuel», «$block_exhaust_0$fuel»]
  have h := word_eq s.usage.size fits
  change «$block_exhaust_1$fuel» (m := Option) (f+matchFuel+exhaustSkipFuel*k) (Nat.toUInt64 0) _ _ _ _ = _
  rw [exhaust_prefix s s.usage.size.toUInt64 mark e 0 k (f+matchFuel) (by rw [h]; omega)
    (by simpa using earlier)]
  simp only [Nat.zero_add]
  apply exhaust_hit
  · exact UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq k (by omega), h]; exact within)
  · rw [word_eq k (by omega)]; exact found
  · exact due

theorem exhaust_none (s : Flow) (mark : UInt64) (e : ExprNode)
    (f : Nat) (fits : s.usage.size < 2^64)
    (noneDue : ∀ j, j < s.usage.size → ∃ x, s.usage[j]? = some x ∧ ¬ Due mark x) :
    «exhaust$fuel» (m := Option) (f+matchFuel+exhaustSkipFuel*s.usage.size+2) s mark e =
      some ((),s) := by
  simp only [«exhaust$fuel», «$block_exhaust_0$fuel»]
  change «$block_exhaust_1$fuel» (m := Option) (f+matchFuel+exhaustSkipFuel*s.usage.size) (Nat.toUInt64 0) _ _ _ _ = _
  rw [exhaust_prefix s s.usage.size.toUInt64 mark e 0 s.usage.size (f+matchFuel)
    (by rw [word_eq _ fits]; omega) (by simpa using noneDue)]
  simpa only [Nat.zero_add] using exhaust_stop f s s.usage.size.toUInt64 mark e


def leaveSkipFuel : Nat := 7

theorem leave_hit (f : Nat) (s : Flow) (i n mark : UInt64)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (above : mark ≤ r.id) :
    «$block_leave_4$fuel» (m := Option) (f+matchFuel) i n mark s =
      some ((),{s with usage := s.usage.extract 0 i.toNat}) := by
  unfold matchFuel
  rw [«$block_leave_4$fuel»]
  simp [more, row, above, «$block_leave_5$fuel», «$block_leave_8$fuel»]

theorem leave_skip (f : Nat) (s : Flow) (i n mark : UInt64)
    (r : Obligation) (more : i < n) (row : s.usage[i.toNat]? = some r) (below : ¬ mark ≤ r.id) :
    «$block_leave_4$fuel» (m := Option) (f+leaveSkipFuel) i n mark s =
      «$block_leave_4$fuel» (m := Option) f (i+1) n mark s := by
  unfold leaveSkipFuel
  rw [«$block_leave_4$fuel»]
  simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_leave_5$fuel», row,
    «$block_leave_8$fuel», below, «$block_leave_11$fuel», «$block_leave_12$fuel»,
    «$block_leave_7$fuel», «$block_leave_14$fuel»]

theorem leave_prefix (s : Flow) (n mark : UInt64)
    (i k f : Nat) (fits : i+k ≤ n.toNat)
    (rows : ∀ j, j < k → ∃ r, s.usage[i+j]? = some r ∧ ¬ mark ≤ r.id) :
    «$block_leave_4$fuel» (m := Option) (f+leaveSkipFuel*k) i.toUInt64 n mark s =
      «$block_leave_4$fuel» (m := Option) f (i+k).toUInt64 n mark s := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,row,other⟩ := rows 0 (by omega)
    simp at row
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    have get : s.usage[i.toUInt64.toNat]? = some r := by rw [word_eq i (by omega)]; exact row
    rw [show f+leaveSkipFuel*(k+1) = (f+leaveSkipFuel*k)+leaveSkipFuel by simp [Nat.mul_succ, Nat.add_assoc],
      leave_skip _ _ _ _ _ _ more get other, word_step i (by omega)]
    rw [ih (i+1) (by omega) (by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rows (j+1) (by omega))]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem leave_truncate (s : Flow) (mark : UInt64) (k f : Nat) (r : Obligation)
    (fits : s.usage.size < 2^64) (within : k < s.usage.size)
    (found : s.usage[k]? = some r) (above : mark ≤ r.id)
    (earlier : ∀ j, j < k → ∃ x, s.usage[j]? = some x ∧ ¬ mark ≤ x.id) :
    «$block_leave_3$fuel» (m := Option) (f+matchFuel+leaveSkipFuel*k+1) mark s =
      some ((),{s with usage := s.usage.extract 0 k}) := by
  simp only [«$block_leave_3$fuel»]
  have h := word_eq s.usage.size fits
  change «$block_leave_4$fuel» (m := Option) (f+matchFuel+leaveSkipFuel*k) (Nat.toUInt64 0) _ _ _ = _
  rw [leave_prefix s s.usage.size.toUInt64 mark 0 k (f+matchFuel) (by rw [h]; omega)
    (by simpa using earlier)]
  simp only [Nat.zero_add]
  rw [leave_hit _ _ _ _ _ r
    (UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq k (by omega), h]; exact within))
    (by rw [word_eq k (by omega)]; exact found) above, word_eq k (by omega)]

theorem leave_keep (s : Flow) (mark : UInt64) (f : Nat)
    (fits : s.usage.size < 2^64)
    (earlier : ∀ j, j < s.usage.size → ∃ x, s.usage[j]? = some x ∧ ¬ mark ≤ x.id) :
    «$block_leave_3$fuel» (m := Option) (f+matchFuel+leaveSkipFuel*s.usage.size+1) mark s =
      some ((),s) := by
  simp only [«$block_leave_3$fuel»]
  change «$block_leave_4$fuel» (m := Option) (f+matchFuel+leaveSkipFuel*s.usage.size) (Nat.toUInt64 0) _ _ _ = _
  rw [leave_prefix s s.usage.size.toUInt64 mark 0 s.usage.size (f+matchFuel)
    (by rw [word_eq _ fits]; omega) (by simpa using earlier)]
  simp only [Nat.zero_add, matchFuel]
  rw [«$block_leave_4$fuel»]
  simp [«$block_leave_6$fuel»]

theorem leave_returned (s : Flow) (mark : UInt64) (e : ExprNode) (f : Nat)
    (returned : s.returned = true) :
    «leave$fuel» (m := Option) (f+3) s mark e = «$block_leave_3$fuel» (m := Option) f mark s := by
  simp [«leave$fuel», returned]

theorem leave_continues (s t : Flow) (mark : UInt64) (e : ExprNode) (f : Nat)
    (returned : s.returned = false)
    (checked : «exhaust$fuel» (m := Option) f s mark e = some ((),t)) :
    «leave$fuel» (m := Option) (f+3) s mark e =
    «$block_leave_3$fuel» (m := Option) f mark {s with error := t.error, usage := t.usage} := by
  simp [«leave$fuel», returned, checked]


def joinSameFuel : Nat := 9
def joinDiffFuel : Nat := 13
def joinCost (a b : Obligation) : Nat := if a.moved = b.moved then joinSameFuel else joinDiffFuel
def joinRow (s : Flow) (joined : Array Obligation) (i : Nat) (a b : Obligation) (e : ExprNode) :
    Flow × Array Obligation :=
  if a.moved = b.moved then (s,joined)
  else (if a.linear then report s .Unconsumed e else s,
      if b.moved then joined.setIfInBounds i b else joined)

theorem join_row (f : Nat) (s : Flow) (joined : Array Obligation) (i n : UInt64)
    (a b : Obligation) (e : ExprNode) (more : i < n)
    (old : joined[i.toNat]? = some a) (new : s.usage[i.toNat]? = some b) :
    «$block_join_usage_5$fuel» (m := Option) (f+joinCost a b) i n e joined s =
      «$block_join_usage_5$fuel» (m := Option) f (i+1) n e (joinRow s joined i.toNat a b e).2
        (joinRow s joined i.toNat a b e).1 := by
  unfold joinCost joinSameFuel joinDiffFuel joinRow
  cases am : a.moved <;> cases bm : b.moved <;> cases lin : a.linear <;>
    simp only [am,bm,lin, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    rw [«$block_join_usage_5$fuel»] <;>
    simp only [decide_eq_true_eq, more, ↓reduceIte, «$block_join_usage_6$fuel», old,
      «$block_join_usage_9$fuel», new, «$block_join_usage_12$fuel», am,bm,
      Bool.false_eq_true, Bool.true_eq_false, bne, BEq.beq, Bool.not_true, Bool.not_false,
      «$block_join_usage_14$fuel», lin, «$block_join_usage_17$fuel», «$block_join_usage_18$fuel»,
      «$block_join_usage_19$fuel», «$block_join_usage_20$fuel», «$block_join_usage_21$fuel»,
      «$block_join_usage_22$fuel», «$block_join_usage_15$fuel», «$block_join_usage_16$fuel»,
      «$block_join_usage_11$fuel», «$block_join_usage_8$fuel», «$block_join_usage_23$fuel»,
      first_error, report]
  all_goals rfl

theorem join_row_sizes (s : Flow) (joined : Array Obligation) (i : Nat)
    (a b : Obligation) (e : ExprNode) :
    (joinRow s joined i a b e).1.usage = s.usage ∧
    (joinRow s joined i a b e).2.size = joined.size := by
  cases am : a.moved <;> cases bm : b.moved <;> cases lin : a.linear <;> simp [joinRow, report, am,bm,lin]

theorem join_row_or (s : Flow) (joined : Array Obligation) (i : Nat)
    (a b : Obligation) (e : ExprNode) (old : joined[i]? = some a)
    (sameId : a.id = b.id) (sameMode : a.linear = b.linear) :
    (joinRow s joined i a b e).2[i]? = some {a with moved := a.moved || b.moved} := by
  have idx : i < joined.size := Array.getElem?_eq_some_iff.mp old |>.1
  cases a with
  | mk id lin am =>
    cases b with
    | mk id' lin' bm =>
      simp at sameId sameMode
      subst id'; subst lin'
      have get := (Array.getElem?_eq_some_iff.mp old).2
      cases am <;> cases bm <;> cases lin <;> simp [joinRow, idx, get]

theorem join_row_diagnostic (s : Flow) (joined : Array Obligation) (i : Nat)
    (a b : Obligation) (e : ExprNode) :
    (joinRow s joined i a b e).1.error =
      (if a.linear && a.moved != b.moved then (report s .Unconsumed e).error else s.error) := by
  cases am : a.moved <;> cases bm : b.moved <;> cases lin : a.linear <;> simp [joinRow, am,bm,lin]

theorem join_initial (s : Flow) (e : ExprNode) (f : Nat) :
    «join_usage$fuel» (m := Option) (f+matchFuel) s #[] e = some ((),s,s.usage) := by
  simp [«join_usage$fuel», matchFuel]

def JoinPlan (e : ExprNode) : Nat → Nat → Flow → Array Obligation → Option (Nat × Flow × Array Obligation)
  | 0, _, s, joined => some (0,s,joined)
  | k+1, i, s, joined => do
    let a ← joined[i]?
    let b ← s.usage[i]?
    let t := joinRow s joined i a b e
    let (cost, final, result) ← JoinPlan e k (i+1) t.1 t.2
    some (joinCost a b + cost,final,result)

theorem join_plan_total (e : ExprNode) (k i : Nat) (s : Flow) (joined : Array Obligation)
    (fits : i+k ≤ joined.size) (nextFits : i+k ≤ s.usage.size) :
    ∃ cost final result, JoinPlan e k i s joined = some (cost,final,result) := by
  induction k generalizing i s joined with
  | zero => exact ⟨0,s,joined,rfl⟩
  | succ k ih =>
    have j : i < joined.size := by omega
    have u : i < s.usage.size := by omega
    let a := joined[i]
    let b := s.usage[i]
    let t := joinRow s joined i a b e
    have size := join_row_sizes s joined i a b e
    obtain ⟨cost,final,result,h⟩ := ih (i+1) t.1 t.2 (by dsimp [t]; rw [size.2]; omega)
      (by dsimp [t]; rw [size.1]; omega)
    refine ⟨joinCost a b + cost,final,result,?_⟩
    simp [JoinPlan, Array.getElem?_eq_getElem, j,u,a,b,t,h]

theorem join_scan (e : ExprNode) (k i f cost : Nat) (s final : Flow) (joined result : Array Obligation)
    (n : UInt64) (fits : i+k = n.toNat) (plan : JoinPlan e k i s joined = some (cost,final,result)) :
    «$block_join_usage_5$fuel» (m := Option) (f+matchFuel+cost) i.toUInt64 n e joined s =
      some ((),final,result) := by
  induction k generalizing i cost s final joined result with
  | zero =>
    simp [JoinPlan] at plan
    rcases plan with ⟨rfl,rfl,rfl⟩
    have eq : i.toUInt64 = n := by simpa using congrArg Nat.toUInt64 (show i = n.toNat by omega)
    rw [eq]
    simp only [Nat.add_zero, matchFuel]
    rw [«$block_join_usage_5$fuel»]
    simp [«$block_join_usage_7$fuel»]
  | succ k ih =>
    simp only [JoinPlan] at plan
    cases aeq : joined[i]? with
    | none => simp [aeq] at plan
    | some a =>
      cases beq : s.usage[i]? with
      | none => simp [aeq,beq] at plan
      | some b =>
        let t := joinRow s joined i a b e
        cases heq : JoinPlan e k (i+1) t.1 t.2 with
        | none => simp [aeq,beq,t,heq] at plan
        | some triple =>
          rcases triple with ⟨c,u,v⟩
          simp [aeq,beq,t,heq] at plan
          rcases plan with ⟨rfl,rfl,rfl⟩
          have bound := n.toNat_lt
          have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
          have old : joined[i.toUInt64.toNat]? = some a := by rw [word_eq i (by omega)]; exact aeq
          have new : s.usage[i.toUInt64.toNat]? = some b := by rw [word_eq i (by omega)]; exact beq
          rw [show f+matchFuel+(joinCost a b + c) = (f+matchFuel+c)+joinCost a b by omega,
              join_row _ _ _ _ _ _ _ _ more old new, word_step i (by omega), word_eq i (by omega)]
          exact ih (i+1) c t.1 u t.2 v (by omega) heq

theorem join_full (e : ExprNode) (f cost : Nat) (s final : Flow) (joined result : Array Obligation)
    (fits : joined.size < 2^64) (nonempty : joined.size ≠ 0)
    (plan : JoinPlan e joined.size 0 s joined = some (cost,final,result)) :
    «join_usage$fuel» (m := Option) (f+matchFuel+cost+4) s joined e = some ((),final,result) := by
  have nz : joined.size.toUInt64 ≠ 0 := by
    intro eq
    have h := word_eq joined.size fits
    rw [eq] at h
    exact nonempty h.symm
  simp only [«join_usage$fuel», «$block_join_usage_0$fuel», beq_iff_eq, nz, ↓reduceIte,
    «$block_join_usage_2$fuel», «$block_join_usage_3$fuel»]
  exact join_scan e joined.size 0 f cost s final joined result joined.size.toUInt64
    (by rw [word_eq _ fits]; omega) plan


theorem join_row_other (s : Flow) (joined : Array Obligation) (i j : Nat)
    (a b : Obligation) (e : ExprNode) (other : j ≠ i) :
    (joinRow s joined i a b e).2[j]? = joined[j]? := by
  cases am : a.moved <;> cases bm : b.moved <;> cases lin : a.linear <;>
    simp [joinRow, am,bm,lin, Array.getElem?_setIfInBounds, other, Ne.symm other]

theorem join_plan_frame (e : ExprNode) (k i cost : Nat) (s final : Flow) (joined result : Array Obligation)
    (plan : JoinPlan e k i s joined = some (cost,final,result)) :
    final.usage = s.usage ∧ result.size = joined.size ∧
    ∀ j, (j < i ∨ i+k ≤ j) → result[j]? = joined[j]? := by
  induction k generalizing i cost s final joined result with
  | zero =>
    simp [JoinPlan] at plan
    rcases plan with ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    simp only [JoinPlan] at plan
    cases aeq : joined[i]? with
    | none => simp [aeq] at plan
    | some a =>
      cases beq : s.usage[i]? with
      | none => simp [aeq,beq] at plan
      | some b =>
        let t := joinRow s joined i a b e
        cases heq : JoinPlan e k (i+1) t.1 t.2 with
        | none => simp [aeq,beq,t,heq] at plan
        | some triple =>
          rcases triple with ⟨c,u,v⟩
          simp [aeq,beq,t,heq] at plan
          rcases plan with ⟨rfl,rfl,rfl⟩
          obtain ⟨usage,size,frame⟩ := ih (i+1) c t.1 u t.2 v heq
          have same := join_row_sizes s joined i a b e
          refine ⟨usage.trans same.1,size.trans same.2,?_⟩
          intro j out
          rw [frame j (by omega)]
          exact join_row_other _ _ _ _ _ _ _ (by omega)

theorem join_plan_or (e : ExprNode) (k i cost : Nat) (s final : Flow) (joined result : Array Obligation)
    (plan : JoinPlan e k i s joined = some (cost,final,result))
    (aligned : ∀ j, i ≤ j → j < i+k → ∃ a b, joined[j]? = some a ∧ s.usage[j]? = some b ∧
      a.id = b.id ∧ a.linear = b.linear) :
    ∀ j, i ≤ j → j < i+k → ∃ a b, joined[j]? = some a ∧ s.usage[j]? = some b ∧
      result[j]? = some {a with moved := a.moved || b.moved} := by
  induction k generalizing i cost s final joined result with
  | zero => intro j lo hi; omega
  | succ k ih =>
    obtain ⟨a,b,aeq,beq,ids,modes⟩ := aligned i (by omega) (by omega)
    let t := joinRow s joined i a b e
    simp only [JoinPlan, aeq, beq, Option.bind_some] at plan
    cases heq : JoinPlan e k (i+1) t.1 t.2 with
    | none => simp [t,heq] at plan
    | some triple =>
      rcases triple with ⟨c,u,v⟩
      simp [t,heq] at plan
      rcases plan with ⟨rfl,rfl,rfl⟩
      have size := join_row_sizes s joined i a b e
      have advanced : ∀ j, i+1 ≤ j → j < i+1+k → ∃ a b,
        t.2[j]? = some a ∧ t.1.usage[j]? = some b ∧ a.id = b.id ∧ a.linear = b.linear := by
        intro j lo hi
        obtain ⟨x,y,hx,hy,hid,hm⟩ := aligned j (by omega) (by omega)
        refine ⟨x,y,?_,?_,hid,hm⟩
        · rw [join_row_other _ _ _ _ _ _ _ (by omega)]; exact hx
        · rw [size.1]; exact hy
      intro j lo hi
      by_cases ji : j = i
      · subst j
        have frame := (join_plan_frame e k (i+1) c t.1 u t.2 v heq).2.2 i (by omega)
        exact ⟨a,b,aeq,beq,frame.trans (join_row_or s joined i a b e aeq ids modes)⟩
      · obtain ⟨x,y,hx,hy,hv⟩ := ih (i+1) c t.1 u t.2 v heq advanced j (by omega) (by omega)
        rw [join_row_other _ _ _ _ _ _ _ ji] at hx
        rw [size.1] at hy
        exact ⟨x,y,hx,hy,hv⟩


def Mismatch (s : Flow) (joined : Array Obligation) (i k : Nat) : Prop :=
  ∃ j a b, i ≤ j ∧ j < i+k ∧ joined[j]? = some a ∧ s.usage[j]? = some b ∧
    a.linear = true ∧ a.moved ≠ b.moved

theorem report_idempotent (s : Flow) (e : ExprNode) :
    (report (report s .Unconsumed e) .Unconsumed e).error = (report s .Unconsumed e).error := by
  cases h : s.error <;> simp [report,h]

open scoped Classical in
theorem join_plan_diag (e : ExprNode) (k i cost : Nat) (s final : Flow) (joined result : Array Obligation)
    (plan : JoinPlan e k i s joined = some (cost,final,result)) :
    final.error = if Mismatch s joined i k then (report s .Unconsumed e).error else s.error := by
  classical
  induction k generalizing i cost s final joined result with
  | zero =>
    simp [JoinPlan] at plan
    rcases plan with ⟨rfl,rfl,rfl⟩
    have hn : ¬ Mismatch s joined i 0 := by
      rintro ⟨j,a,b,lo,hi,_,_,_,_⟩
      omega
    rw [ite_eq_right hn]
  | succ k ih =>
    simp only [JoinPlan] at plan
    cases aeq : joined[i]? with
    | none => simp [aeq] at plan
    | some a =>
      cases beq : s.usage[i]? with
      | none => simp [aeq,beq] at plan
      | some b =>
        let t := joinRow s joined i a b e
        cases heq : JoinPlan e k (i+1) t.1 t.2 with
        | none => simp [aeq,beq,t,heq] at plan
        | some triple =>
          rcases triple with ⟨c,u,v⟩
          simp [aeq,beq,t,heq] at plan
          rcases plan with ⟨rfl,rfl,rfl⟩
          have size := join_row_sizes s joined i a b e
          have splitRows : Mismatch s joined i (k+1) ↔
              (a.linear = true ∧ a.moved ≠ b.moved) ∨ Mismatch t.1 t.2 (i+1) k := by
            constructor
            · rintro ⟨j,x,y,lo,hi,hx,hy,lin,diff⟩
              by_cases eq : j = i
              · subst j
                rw [aeq] at hx
                rw [beq] at hy
                cases hx; cases hy
                exact Or.inl ⟨lin,diff⟩
              · apply Or.inr
                refine ⟨j,x,y,by omega,by omega,?_,?_,lin,diff⟩
                · rw [join_row_other _ _ _ _ _ _ _ eq]; exact hx
                · rw [size.1]; exact hy
            · intro h
              rcases h with own | ⟨j,x,y,lo,hi,hx,hy,lin,diff⟩
              · exact ⟨i,a,b,by omega,by omega,aeq,beq,own.1,own.2⟩
              · rw [join_row_other _ _ _ _ _ _ _ (by omega)] at hx
                rw [size.1] at hy
                exact ⟨j,x,y,by omega,by omega,hx,hy,lin,diff⟩
          rw [ih (i+1) c t.1 u t.2 v heq, splitRows]
          have d : t.1.error = if (a.linear = true ∧ a.moved ≠ b.moved)
              then (report s .Unconsumed e).error else s.error := by
            cases am : a.moved <;> cases bm : b.moved <;> cases lin : a.linear <;>
              simp [t,joinRow,am,bm,lin]
          by_cases own : a.linear = true ∧ a.moved ≠ b.moved
          · rw [ite_eq_left own] at d
            rw [ite_eq_left (Or.inl own)]
            by_cases rest : Mismatch t.1 t.2 (i+1) k
            · rw [ite_eq_left rest]
              simp [report,d]
              cases h : s.error <;> rfl
            · rw [ite_eq_right rest]
              exact d
          · rw [ite_eq_right own] at d
            by_cases rest : Mismatch t.1 t.2 (i+1) k
            · rw [ite_eq_left rest, ite_eq_left (Or.inr rest)]
              simp [report,d]
            · rw [ite_eq_right rest, ite_eq_right (fun h => h.elim own rest)]
              exact d


open scoped Classical in
theorem aligned_join (e : ExprNode) (f : Nat) (s : Flow) (joined : Array Obligation)
    (fits : joined.size < 2^64) (nonempty : joined.size ≠ 0) (sameSize : joined.size = s.usage.size)
    (aligned : ∀ j, j < joined.size → ∃ a b, joined[j]? = some a ∧ s.usage[j]? = some b ∧
      a.id = b.id ∧ a.linear = b.linear) :
    ∃ cost final result,
      «join_usage$fuel» (m := Option) (f+matchFuel+cost+4) s joined e = some ((),final,result) ∧
      final.usage = s.usage ∧ result.size = joined.size ∧
      final.error = (if Mismatch s joined 0 joined.size then (report s .Unconsumed e).error else s.error) ∧
      ∀ j, j < joined.size → ∃ a b, joined[j]? = some a ∧ s.usage[j]? = some b ∧
        result[j]? = some {a with moved := a.moved || b.moved} := by
  obtain ⟨cost,final,result,plan⟩ := join_plan_total e joined.size 0 s joined (by omega) (by omega)
  have frame := join_plan_frame e joined.size 0 cost s final joined result plan
  refine ⟨cost,final,result,join_full e f cost s final joined result fits nonempty plan,
    frame.1,frame.2.1,join_plan_diag e joined.size 0 cost s final joined result plan,?_⟩
  intro j hi
  exact join_plan_or e joined.size 0 cost s final joined result plan
    (fun x _ h => aligned x (by omega)) j (by omega) (by omega)


theorem leave_discharged (s : Flow) (mark : UInt64) (e : ExprNode)
    (k f : Nat) (r : Obligation) (fits : s.usage.size < 2^64) (within : k < s.usage.size)
    (returned : s.returned = false)
    (found : s.usage[k]? = some r) (above : mark ≤ r.id)
    (earlier : ∀ j, j < k → ∃ x, s.usage[j]? = some x ∧ ¬ mark ≤ x.id)
    (noneDue : ∀ j, j < s.usage.size → ∃ x, s.usage[j]? = some x ∧ ¬ Due mark x) :
    «leave$fuel» (m := Option)
      (f+matchFuel+exhaustSkipFuel*s.usage.size+leaveSkipFuel*k+5) s mark e =
      some ((),{s with usage := s.usage.extract 0 k}) := by
  rw [show f+matchFuel+exhaustSkipFuel*s.usage.size+leaveSkipFuel*k+5 =
      ((f+leaveSkipFuel*k)+matchFuel+exhaustSkipFuel*s.usage.size+2)+3 by omega]
  rw [leave_continues s s mark e _ returned (exhaust_none s mark e (f+leaveSkipFuel*k) fits noneDue)]
  change «$block_leave_3$fuel» (m := Option) _ mark s = _
  rw [show f+leaveSkipFuel*k+matchFuel+exhaustSkipFuel*s.usage.size+2 =
      (f+exhaustSkipFuel*s.usage.size+1)+matchFuel+leaveSkipFuel*k+1 by omega]
  exact leave_truncate s mark k _ r fits within found above earlier

theorem leave_undischarged (s : Flow) (mark : UInt64) (e : ExprNode)
    (k first f : Nat) (r q : Obligation) (fits : s.usage.size < 2^64)
    (within : k < s.usage.size) (firstWithin : first < s.usage.size)
    (returned : s.returned = false)
    (found : s.usage[k]? = some r) (above : mark ≤ r.id)
    (earlier : ∀ j, j < k → ∃ x, s.usage[j]? = some x ∧ ¬ mark ≤ x.id)
    (unspent : s.usage[first]? = some q) (due : Due mark q)
    (prior : ∀ j, j < first → ∃ x, s.usage[j]? = some x ∧ ¬ Due mark x) :
    «leave$fuel» (m := Option)
      (f+matchFuel+exhaustSkipFuel*first+leaveSkipFuel*k+5) s mark e =
      some ((),{report s .Unconsumed e with usage := s.usage.extract 0 k}) := by
  rw [show f+matchFuel+exhaustSkipFuel*first+leaveSkipFuel*k+5 =
      ((f+leaveSkipFuel*k)+matchFuel+exhaustSkipFuel*first+2)+3 by omega]
  rw [leave_continues s (report s .Unconsumed e) mark e _ returned
    (exhaust_first s mark e first (f+leaveSkipFuel*k) q fits firstWithin unspent due prior)]
  change «$block_leave_3$fuel» (m := Option) _ mark (report s .Unconsumed e) = _
  rw [show f+leaveSkipFuel*k+matchFuel+exhaustSkipFuel*first+2 =
      (f+exhaustSkipFuel*first+1)+matchFuel+leaveSkipFuel*k+1 by omega]
  exact leave_truncate (report s .Unconsumed e) mark k _ r fits within found above earlier


def replayFuel : Nat := 200
def emptyFlow : Flow := ⟨#[],#[],#[],.none,0,0,false⟩
def val (bits : UInt64) : Value := ⟨4294967295,4294967295,4294967295,4294967295,bits,4294967295,0,4294967295⟩
def site (start : UInt32) : ExprNode := ⟨0,start,start+1,0,0,0,0,0⟩
def errCode (s : Flow) : UInt64 :=
  match s.error with
  | some d => match d.reason with
    | .Reused => 1
    | .Unconsumed => 2
    | _ => 3
  | .none => 0
def bitsOf (s : Flow) : List (UInt64 × Bool × Bool) :=
  s.usage.toList.map (fun r => (r.id,r.linear,r.moved))
def borrowed := (bind emptyFlow 7 (val (linearMask ||| lifoMask)) false true).2
def copyBound := (bind borrowed 7 (val 0) false false).2
def linBound := (bind copyBound 7 (val (linearMask ||| lifoMask)) false false).2
def bothBound := (bind linBound 7 (val affineMask) true false).2
def useAt (s : Flow) (id : UInt64) (pos : UInt32) (pass : UInt8) : Option Flow :=
  Prod.snd <$> «consume$fuel» (m := Option) replayFuel s id (site pos) pass
def absentUse := useAt bothBound 99 1 sinkPass
def readUse := absentUse >>= fun s => useAt s 2 2 0
def sinkUse := readUse >>= fun s => useAt s 2 3 sinkPass
def reuse := sinkUse >>= fun s => useAt s 2 4 0
def preserve := reuse.map fun s => (fail s .Unconsumed (site 8)).2
def one := (bind emptyFlow 9 (val linearMask) false false).2
def capRead := useAt {one with capture_from := 1} 0 9 1
def capSink := capRead >>= fun s => useAt s 0 10 sinkPass
def loopSink := useAt {one with loop_floor := 1} 0 11 sinkPass
def scope := (bind (bind one 9 (val affineMask) false false).2 9 (val linearMask) false false).2
def exhausted := Prod.snd <$> «exhaust$fuel» (m := Option) replayFuel scope 1 (site 12)
def exited := Prod.snd <$> «leave$fuel» (m := Option) replayFuel scope 1 (site 13)
def returnedExit := exited >>= fun s => Prod.snd <$> «leave$fuel» (m := Option) replayFuel
  {s with error := .none, returned := true} 0 (site 14)
def branch := (bind one 6 (val affineMask) false false).2
def copied := «join_usage$fuel» (m := Option) replayFuel branch #[] (site 15)
def consumed := useAt branch 0 16 sinkPass >>= fun s => useAt s 1 17 sinkPass
def joinedBoth := do
  let (_,_,j) ← copied
  let s ← consumed
  «join_usage$fuel» (m := Option) replayFuel s j (site 18)
def joinedBack := do
  let (_,_,j) ← joinedBoth
  «join_usage$fuel» (m := Option) replayFuel branch j (site 19)
def aff := (bind emptyFlow 8 (val affineMask) false false).2
def affJoined := do
  let s ← useAt aff 0 20 sinkPass
  «join_usage$fuel» (m := Option) replayFuel s (snapshot aff) (site 21)

theorem borrowed_control : borrowed.usage.size = 0 ∧ borrowed.stack.size = 0 ∧ borrowed.locals.size = 1 := by decide +kernel
theorem copy_control : copyBound.usage.size = 0 ∧ copyBound.locals.size = 2 := by decide +kernel
theorem bound_control : bitsOf bothBound = [(2,true,false),(3,false,false)] ∧
    bothBound.stack.toList = [2] ∧ bothBound.locals.size = 4 := by decide +kernel
theorem absent_control : absentUse.map bitsOf = some [(2,true,false),(3,false,false)] := by decide +kernel
theorem read_control : readUse.map bitsOf = some [(2,true,false),(3,false,false)] := by decide +kernel
theorem sink_control : sinkUse.map bitsOf = some [(2,true,true),(3,false,false)] := by decide +kernel
theorem reused_control : reuse.map errCode = some 1 := by decide +kernel
theorem priority_control : preserve.map errCode = some 1 := by decide +kernel
theorem span_control : preserve.bind (fun s => s.error.map (fun d => (d.start,d.end))) = some (4,5) := by decide +kernel
theorem cap_read_control : capRead.map errCode = some 0 := by decide +kernel
theorem cap_sink_control : capSink.map errCode = some 1 ∧ capSink.map bitsOf = some [(0,true,false)] := by decide +kernel
theorem loop_control : loopSink.map errCode = some 1 ∧ loopSink.map bitsOf = some [(0,true,false)] := by decide +kernel
theorem exhaust_control : exhausted.map errCode = some 2 ∧ exhausted.map bitsOf = some [(0,true,false),(1,false,false),(2,true,false)] := by decide +kernel
theorem leave_control : exited.map errCode = some 2 ∧ exited.map bitsOf = some [(0,true,false)] := by decide +kernel
theorem returned_control : returnedExit.map errCode = some 0 ∧ returnedExit.map bitsOf = some [] := by decide +kernel
theorem init_join_control : copied.map (fun t => t.2.2.size) = some 2 := by decide +kernel
theorem join_control : joinedBoth.map (fun t => errCode t.2.1) = some 2 ∧
    joinedBoth.map (fun t => t.2.2.toList.map (fun r => r.moved)) = some [true,true] := by decide +kernel
theorem back_control : joinedBack.map (fun t => errCode t.2.1) = some 2 ∧
    joinedBack.map (fun t => t.2.2.toList.map (fun r => r.moved)) = some [true,true] := by decide +kernel
theorem affine_control : affJoined.map (fun t => errCode t.2.1) = some 0 ∧
    affJoined.map (fun t => t.2.2.toList.map (fun r => r.moved)) = some [true] := by decide +kernel

end Vesper.ModalUsageProof
#print axioms Vesper.ModalUsageProof.first_error
#print axioms Vesper.ModalUsageProof.bind_exact
#print axioms Vesper.ModalUsageProof.snapshot_exact
#print axioms Vesper.ModalUsageProof.end_locals_exact
#print axioms Vesper.ModalUsageProof.consume_match
#print axioms Vesper.ModalUsageProof.consume_skip
#print axioms Vesper.ModalUsageProof.consume_stop
#print axioms Vesper.ModalUsageProof.word_eq
#print axioms Vesper.ModalUsageProof.word_step
#print axioms Vesper.ModalUsageProof.consume_prefix
#print axioms Vesper.ModalUsageProof.consume_first
#print axioms Vesper.ModalUsageProof.consume_missing
#print axioms Vesper.ModalUsageProof.exhaust_hit
#print axioms Vesper.ModalUsageProof.exhaust_skip
#print axioms Vesper.ModalUsageProof.exhaust_stop
#print axioms Vesper.ModalUsageProof.exhaust_prefix
#print axioms Vesper.ModalUsageProof.exhaust_first
#print axioms Vesper.ModalUsageProof.exhaust_none
#print axioms Vesper.ModalUsageProof.leave_hit
#print axioms Vesper.ModalUsageProof.leave_skip
#print axioms Vesper.ModalUsageProof.leave_prefix
#print axioms Vesper.ModalUsageProof.leave_truncate
#print axioms Vesper.ModalUsageProof.leave_keep
#print axioms Vesper.ModalUsageProof.leave_returned
#print axioms Vesper.ModalUsageProof.leave_continues
#print axioms Vesper.ModalUsageProof.join_row
#print axioms Vesper.ModalUsageProof.join_row_sizes
#print axioms Vesper.ModalUsageProof.join_row_or
#print axioms Vesper.ModalUsageProof.join_row_diagnostic
#print axioms Vesper.ModalUsageProof.join_initial
#print axioms Vesper.ModalUsageProof.join_plan_total
#print axioms Vesper.ModalUsageProof.join_scan
#print axioms Vesper.ModalUsageProof.join_full
#print axioms Vesper.ModalUsageProof.join_row_other
#print axioms Vesper.ModalUsageProof.join_plan_frame
#print axioms Vesper.ModalUsageProof.join_plan_or
#print axioms Vesper.ModalUsageProof.report_idempotent
#print axioms Vesper.ModalUsageProof.join_plan_diag
#print axioms Vesper.ModalUsageProof.aligned_join
#print axioms Vesper.ModalUsageProof.leave_discharged
#print axioms Vesper.ModalUsageProof.leave_undischarged
#print axioms Vesper.ModalUsageProof.borrowed_control
#print axioms Vesper.ModalUsageProof.copy_control
#print axioms Vesper.ModalUsageProof.bound_control
#print axioms Vesper.ModalUsageProof.absent_control
#print axioms Vesper.ModalUsageProof.read_control
#print axioms Vesper.ModalUsageProof.sink_control
#print axioms Vesper.ModalUsageProof.reused_control
#print axioms Vesper.ModalUsageProof.priority_control
#print axioms Vesper.ModalUsageProof.span_control
#print axioms Vesper.ModalUsageProof.cap_read_control
#print axioms Vesper.ModalUsageProof.cap_sink_control
#print axioms Vesper.ModalUsageProof.loop_control
#print axioms Vesper.ModalUsageProof.exhaust_control
#print axioms Vesper.ModalUsageProof.leave_control
#print axioms Vesper.ModalUsageProof.returned_control
#print axioms Vesper.ModalUsageProof.init_join_control
#print axioms Vesper.ModalUsageProof.join_control
#print axioms Vesper.ModalUsageProof.back_control
#print axioms Vesper.ModalUsageProof.affine_control
