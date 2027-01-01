import RefineTablesExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- Exact published state of a packed term.
theorem push_state (l : TermList) (t : Term) :
    list_push l t = ((), { l with
       kinds := l.kinds.push t.kind
       widths := l.widths.push t.bits.size.toUInt64
       defined := l.defined.push t.defined
       starts := l.starts.push l.wires.size.toUInt64
       wires := l.wires ++ t.bits }) := rfl

theorem list_length (l : TermList) : list_len l = l.kinds.size.toUInt64 := rfl
theorem applications_length (f : Functions) : application_count f = f.app_func.size.toUInt64 := rfl
theorem admission_verdict (o : Outcome) : admits o = (o.verdict == 0) := rfl

theorem sort_zero (kind : UInt64) : sort_ok kind 0 = false := by rfl
theorem sort_too_wide (kind width : UInt64) (h : width > 128) (h0 : width ≠ 0) :
    sort_ok kind width = false := by
  simp [sort_ok, h, h0]

theorem sort_nonbool (kind width : UInt64) (hk : kind ≠ 0)
    (h0 : width ≠ 0) (hw : ¬ width > 128) : sort_ok kind width = true := by
  simp [sort_ok, hk, h0, hw]

theorem sort_bool_one : sort_ok 0 1 = true := rfl
theorem sort_bool_other (width : UInt64) (h0 : width ≠ 0) (hw : ¬ width > 128)
    (h1 : width ≠ 1) : sort_ok 0 width = false := by
  simp [sort_ok, h0, hw, h1]

theorem missing_kind (l : TermList) (i : UInt64) (h : l.kinds[i.toNat]? = none) :
    list_get l i = none := by simp [list_get, h]
theorem missing_width (l : TermList) (i k : UInt64) (hk : l.kinds[i.toNat]? = some k)
    (h : l.widths[i.toNat]? = none) : list_get l i = none := by simp [list_get, hk, h]
theorem missing_defined (l : TermList) (i k w : UInt64)
    (hk : l.kinds[i.toNat]? = some k) (hw : l.widths[i.toNat]? = some w)
    (h : l.defined[i.toNat]? = none) : list_get l i = none := by simp [list_get, hk, hw, h]
theorem missing_start (l : TermList) (i k w d : UInt64)
    (hk : l.kinds[i.toNat]? = some k) (hw : l.widths[i.toNat]? = some w)
    (hd : l.defined[i.toNat]? = some d) (h : l.starts[i.toNat]? = none) :
    list_get l i = none := by simp [list_get, hk, hw, hd, h]
theorem fetch_metadata (l : TermList) (i k w d s : UInt64)
    (hk : l.kinds[i.toNat]? = some k) (hw : l.widths[i.toNat]? = some w)
    (hd : l.defined[i.toNat]? = some d) (hs : l.starts[i.toNat]? = some s) :
    list_get l i = some (term k (copy_range l.wires s w) d) := by
  simp [list_get, hk, hw, hd, hs]

theorem declare_large (f : Functions) (a : TermList) (k w : UInt64)
    (h : list_len a > 8) : declare f a k w = (none, f) := by
  simp [declare, h]
theorem declare_bad_result (f : Functions) (a : TermList) (k w : UInt64)
    (h : ¬ list_len a > 8) (hr : sort_ok k w = false) :
    declare f a k w = (none, f) := by
  simp [declare, h, hr]

-- Exact final writeback after the allocator's guard and finite bit loop.
theorem fresh_finish (fuel : Nat) (b : Array UInt64) (n k : UInt64) (c : Context) :
    «$block_fresh_25$fuel» (m:=Option) (fuel+1) b n c k =
    some (some (make k b (truth {c with next := c.next+n})), {c with next := c.next+n}) := rfl

theorem declare_finish (fuel : Nat) (i k w : UInt64) (f : Functions) :
    «$block_declare_18$fuel» (m:=Option) (fuel+1) i f k w =
    some (some i, { f with result_kind := f.result_kind.push k, result_width := f.result_width.push w }) := rfl

theorem fresh_refusal (fuel : Nat) (c : Context) :
    «$block_fresh_19$fuel» (m:=Option) (fuel+1) c = some (none,c) := rfl

theorem declare_argument_refusal (fuel : Nat) (f : Functions) :
    «$block_declare_11$fuel» (m:=Option) (fuel+1) f = some (none,f) := rfl

private theorem unwrap_word (o : Option UInt64) (d : UInt64) :
    «Option::unwrap_or» o d = o.getD d := by cases o <;> rfl

-- One exact loop step preserves the raw modular offset/default behavior.
theorem copy_step (fuel : Nat) (i bound start : UInt64) (acc xs : Array UInt64)
    (h : i < bound) :
    «$block_copy_range_1$fuel» (m:=Option) (fuel+3) i bound acc start xs =
    «$block_copy_range_1$fuel» (m:=Option) fuel (i+1) bound
      (acc.push (xs[(start+i).toNat]?.getD 0)) start xs := by
  rw [«$block_copy_range_1$fuel»]
  simp only [h, decide_true, ite_true]
  rw [«$block_copy_range_2$fuel», «$block_copy_range_4$fuel»]
  rfl

theorem copy_complete (fuel : Nat) (i bound start : UInt64) (acc xs : Array UInt64)
    (h : ¬ i < bound) :
    «$block_copy_range_1$fuel» (m:=Option) (fuel+2) i bound acc start xs = some acc := by
  rw [«$block_copy_range_1$fuel»]
  simp only [h, decide_false]
  rfl

theorem wire_compare_miss (fuel : Nat) (i bound astart bstart : UInt64)
    (a b : Array UInt64) (h : i < bound)
    (hne : a[(astart+i).toNat]?.getD 0 ≠ b[(bstart+i).toNat]?.getD 1) :
    «$block_same_wires_1$fuel» (m:=Option) (fuel+3) i bound a astart b bstart = some false := by
  rw [«$block_same_wires_1$fuel»]
  simp only [h, decide_true, ite_true]
  rw [«$block_same_wires_2$fuel»]
  simp only [unwrap_word, bne_iff_ne]
  rw [ite_eq_left hne]
  rfl

theorem wire_compare_complete (fuel : Nat) (i bound astart bstart : UInt64)
    (a b : Array UInt64) (h : ¬ i < bound) :
    «$block_same_wires_1$fuel» (m:=Option) (fuel+2) i bound a astart b bstart = some true := by
  rw [«$block_same_wires_1$fuel»]
  simp only [h, decide_false]
  rfl

theorem wire_compare_step (fuel : Nat) (i bound astart bstart : UInt64)
    (a b : Array UInt64) (h : i < bound)
    (he : a[(astart+i).toNat]?.getD 0 = b[(bstart+i).toNat]?.getD 1) :
    «$block_same_wires_1$fuel» (m:=Option) (fuel+5) i bound a astart b bstart =
    «$block_same_wires_1$fuel» (m:=Option) fuel (i+1) bound a astart b bstart := by
  rw [«$block_same_wires_1$fuel»]
  simp only [h, decide_true, ite_true]
  rw [«$block_same_wires_2$fuel»]
  simp only [unwrap_word, he, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [«$block_same_wires_5$fuel», «$block_same_wires_6$fuel», «$block_same_wires_8$fuel»]

theorem fresh_wire_step (fuel : Nat) (i bound n k : UInt64) (b : Array UInt64)
    (c : Context) (h : i < bound) :
    «$block_fresh_23$fuel» (m:=Option) (fuel+3) i bound b n c k =
    «$block_fresh_23$fuel» (m:=Option) fuel (i+1) bound (b.push (input_bit (c.next+i))) n c k := by
  rw [«$block_fresh_23$fuel»]
  simp only [h, decide_true, ite_true]
  rw [«$block_fresh_24$fuel», «$block_fresh_26$fuel»]

-- A finite traversal certificate describes exactly how many valid loop edges
-- are left, without assuming an arbitrary UInt64 offset cannot wrap.
inductive CopyPlan (bound start : UInt64) (xs : Array UInt64) :
    Nat → UInt64 → Array UInt64 → Array UInt64 → Prop where
  | done (i : UInt64) (acc : Array UInt64) (h : ¬ i < bound) :
      CopyPlan bound start xs 0 i acc acc
  | step (n : Nat) (i : UInt64) (acc out : Array UInt64) (h : i < bound)
      (remaining : CopyPlan bound start xs n (i+1)
        (acc.push (xs[(start+i).toNat]?.getD 0)) out) :
      CopyPlan bound start xs (n+1) i acc out

theorem copy_plan (bound start : UInt64) (xs : Array UInt64)
    (n : Nat) (i : UInt64) (acc out : Array UInt64)
    (plan : CopyPlan bound start xs n i acc out) (fuel : Nat) :
    «$block_copy_range_1$fuel» (m:=Option) (fuel+2+3*n) i bound acc start xs = some out := by
  induction plan with
  | done i acc h =>
    simpa only [Nat.mul_zero, Nat.add_zero] using copy_complete fuel i bound start acc xs h
  | step n i acc out h remaining ih =>
    rw [show fuel+2+3*(n+1) = (fuel+2+3*n)+3 by omega]
    rw [copy_step (fuel+2+3*n) i bound start acc xs h]
    exact ih

inductive EqualWirePlan (bound astart bstart : UInt64) (a b : Array UInt64) :
    Nat → UInt64 → Prop where
  | done (i : UInt64) (h : ¬ i < bound) : EqualWirePlan bound astart bstart a b 0 i
  | step (n : Nat) (i : UInt64) (h : i < bound)
      (he : a[(astart+i).toNat]?.getD 0 = b[(bstart+i).toNat]?.getD 1)
      (remaining : EqualWirePlan bound astart bstart a b n (i+1)) :
      EqualWirePlan bound astart bstart a b (n+1) i

theorem equal_wire_plan (bound astart bstart : UInt64) (a b : Array UInt64)
    (n : Nat) (i : UInt64) (plan : EqualWirePlan bound astart bstart a b n i)
    (fuel : Nat) :
    «$block_same_wires_1$fuel» (m:=Option) (fuel+2+5*n) i bound a astart b bstart = some true := by
  induction plan with
  | done i h =>
    simpa only [Nat.mul_zero, Nat.add_zero] using wire_compare_complete fuel i bound astart bstart a b h
  | step n i h he remaining ih =>
    rw [show fuel+2+5*(n+1) = (fuel+2+5*n)+5 by omega]
    rw [wire_compare_step (fuel+2+5*n) i bound astart bstart a b h he]
    exact ih

inductive FreshWirePlan (bound : UInt64) (c : Context) :
    Nat → UInt64 → Array UInt64 → Array UInt64 → Prop where
  | done (i : UInt64) (acc : Array UInt64) (h : ¬ i < bound) :
      FreshWirePlan bound c 0 i acc acc
  | step (n : Nat) (i : UInt64) (acc out : Array UInt64) (h : i < bound)
      (remaining : FreshWirePlan bound c n (i+1)
        (acc.push (input_bit (c.next+i))) out) :
      FreshWirePlan bound c (n+1) i acc out

theorem fresh_wire_complete (fuel : Nat) (i bound n k : UInt64)
    (b : Array UInt64) (c : Context) (h : ¬ i < bound) :
    «$block_fresh_23$fuel» (m:=Option) (fuel+2) i bound b n c k =
    some (some (make k b (truth {c with next := c.next+n})), {c with next := c.next+n}) := by
  rw [«$block_fresh_23$fuel»]
  simp only [h, decide_false]
  rfl

theorem fresh_wire_plan (bound n k : UInt64) (c : Context)
    (steps : Nat) (i : UInt64) (acc out : Array UInt64)
    (plan : FreshWirePlan bound c steps i acc out) (fuel : Nat) :
    «$block_fresh_23$fuel» (m:=Option) (fuel+2+3*steps) i bound acc n c k =
    some (some (make k out (truth {c with next := c.next+n})), {c with next := c.next+n}) := by
  induction plan with
  | done i acc h =>
    simpa only [Nat.mul_zero, Nat.add_zero] using fresh_wire_complete fuel i bound n k acc c h
  | step steps i acc out h remaining ih =>
    rw [show fuel+2+3*(steps+1) = (fuel+2+3*steps)+3 by omega]
    rw [fresh_wire_step (fuel+2+3*steps) i bound n k acc c h]
    exact ih
