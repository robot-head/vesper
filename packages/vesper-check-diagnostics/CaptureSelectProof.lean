import CaptureSelectExtract
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Vesper
namespace CaptureSelect
def replayFuel : Nat := 4096
abbrev rootLoop (f : Nat) (a : Ast) (i : UInt32) :=
  «$block_root_of_1$fuel» (m := Option) f i a

theorem root_name (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 2) :
    rootLoop (f+2) a i = some (some (expr_at a i).a) := by
  simp [rootLoop, «$block_root_of_1$fuel», h, «$block_root_of_3$fuel»]

theorem root_field_step (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 7) :
    rootLoop (f+7) a i = rootLoop f a (expr_at a i).a := by
  simp [rootLoop, «$block_root_of_1$fuel», «$block_root_of_4$fuel», «$block_root_of_5$fuel», «$block_root_of_8$fuel», «$block_root_of_9$fuel», «$block_root_of_11$fuel», «$block_root_of_12$fuel», h]

theorem root_index_step (a : Ast) (i : UInt32) (f : Nat)
    (h : (expr_at a i).kind = 8) :
    rootLoop (f+7) a i = rootLoop f a (expr_at a i).a := by
  simp [rootLoop, «$block_root_of_1$fuel», «$block_root_of_4$fuel», «$block_root_of_5$fuel», «$block_root_of_7$fuel», «$block_root_of_9$fuel», «$block_root_of_11$fuel», «$block_root_of_12$fuel», h]

theorem root_nonplace (a : Ast) (i : UInt32) (f : Nat)
    (hn : (expr_at a i).kind ≠ 2) (hf : (expr_at a i).kind ≠ 7)
    (hi : (expr_at a i).kind ≠ 8) :
    rootLoop (f+6) a i = some none := by
  simp [rootLoop, «$block_root_of_1$fuel», «$block_root_of_4$fuel», «$block_root_of_5$fuel», «$block_root_of_7$fuel», «$block_root_of_9$fuel», «$block_root_of_10$fuel», hn, hf, hi]

inductive RootPath (a : Ast) : UInt32 → UInt32 → Nat → Prop
  | name (i : UInt32) (h : (expr_at a i).kind = 2) : RootPath a i (expr_at a i).a 0
  | field {i n k} (h : (expr_at a i).kind = 7) (p : RootPath a (expr_at a i).a n k) : RootPath a i n (k+1)
  | index {i n k} (h : (expr_at a i).kind = 8) (p : RootPath a (expr_at a i).a n k) : RootPath a i n (k+1)

theorem root_path {a i n k} (p : RootPath a i n k) (f : Nat) :
    rootLoop (f+2+7*k) a i = some (some n) := by
  induction p with
  | name i h => simpa using root_name a i f h
  | @field i n k h p ih =>
      rw [show f+2+7*(k+1) = (f+2+7*k)+7 by omega, root_field_step _ _ _ h]
      exact ih
  | @index i n k h p ih =>
      rw [show f+2+7*(k+1) = (f+2+7*k)+7 by omega, root_index_step _ _ _ h]
      exact ih

theorem root_entry {a i n k} (p : RootPath a i n k) (f : Nat) :
    «root_of$fuel» (m := Option) ((f+2+7*k)+2) a i = some (some n) := by
  change rootLoop (f+2+7*k) a i = _
  exact root_path p f

theorem note_write_nonplace (a : Ast) (c : ExprNode) (i : UInt32) (w : Array UInt32) (f : Nat)
    (h : «root_of$fuel» (m := Option) (f+8) a i = some none) :
    «note_write$fuel» (m := Option) (f+10) a c i w = some ((), w) := by
  simp [«note_write$fuel», h]

theorem note_write_duplicate (a : Ast) (c : ExprNode) (i n : UInt32) (w : Array UInt32) (f : Nat)
    (h : «root_of$fuel» (m := Option) (f+8) a i = some (some n))
    (dup : «contains$fuel» (m := Option) (f+6) w n = some true) :
    «note_write$fuel» (m := Option) (f+10) a c i w = some ((), w) := by
  simp [«note_write$fuel», h, dup]

theorem note_write_local (a : Ast) (c : ExprNode) (i n : UInt32) (w : Array UInt32) (f : Nat)
    (h : «root_of$fuel» (m := Option) (f+8) a i = some (some n))
    (fresh : «contains$fuel» (m := Option) (f+6) w n = some false)
    (localBound : «binds_within$fuel» (m := Option) (f+5) a n c.start c.end = some true) :
    «note_write$fuel» (m := Option) (f+10) a c i w = some ((), w) := by
  simp [«note_write$fuel», h, fresh, localBound]

theorem note_write_capture (a : Ast) (c : ExprNode) (i n : UInt32) (w : Array UInt32) (f : Nat)
    (h : «root_of$fuel» (m := Option) (f+8) a i = some (some n))
    (fresh : «contains$fuel» (m := Option) (f+6) w n = some false)
    (outer : «binds_within$fuel» (m := Option) (f+5) a n c.start c.end = some false) :
    «note_write$fuel» (m := Option) (f+10) a c i w = some ((), w.push n) := by
  simp [«note_write$fuel», h, fresh, outer]

abbrev containsLoop (f : Nat) (i b : UInt64) (w : Array UInt32) (n : UInt32) :=
  «$block_contains_1$fuel» (m := Option) f i b n w

theorem contains_done (f : Nat) (i b : UInt64) (w : Array UInt32) (n : UInt32)
    (h : ¬ i < b) : containsLoop (f+2) i b w n = some false := by
  simp [containsLoop, «$block_contains_1$fuel», h]

theorem contains_found (f : Nat) (i b : UInt64) (w : Array UInt32) (n : UInt32)
    (h : i < b) (hn : w[i.toNat]? = some n) :
    containsLoop (f+3) i b w n = some true := by
  simp [containsLoop, «$block_contains_1$fuel», «$block_contains_2$fuel», h, hn]

theorem contains_next (f : Nat) (i b : UInt64) (w : Array UInt32) (n : UInt32)
    (h : i < b) (hn : w[i.toNat]? ≠ some n) :
    containsLoop (f+5) i b w n = containsLoop f (i+1) b w n := by
  simp [containsLoop, «$block_contains_1$fuel», «$block_contains_2$fuel», «$block_contains_5$fuel», «$block_contains_6$fuel», «$block_contains_8$fuel», h, hn]

def scanContains (w : Array UInt32) (n : UInt32) (i : UInt64) : Nat → Bool
  | 0 => false
  | k+1 => w[i.toNat]? == some n || scanContains w n (i+1) k

theorem contains_scan (w : Array UInt32) (n : UInt32) (b i : UInt64) (k f : Nat)
    (bound : i.toNat + k = b.toNat) :
    containsLoop (f+3+5*k) i b w n = some (scanContains w n i k) := by
  induction k generalizing i with
  | zero =>
    have h : ¬ i < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    simpa [scanContains, Nat.add_assoc] using contains_done (f+1) i b w n h
  | succ k ih =>
    have h : i < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    by_cases hn : w[i.toNat]? = some n
    · have he : f+3+5*(k+1) = (f+5*(k+1))+3 := by omega
      rw [he, contains_found _ _ _ _ _ h hn]
      simp [scanContains, hn]
    · have he : f+3+5*(k+1) = (f+3+5*k)+5 := by omega
      rw [he, contains_next _ _ _ _ _ h hn]
      have hnwrap : (i+1).toNat = i.toNat+1 := by
        rw [UInt64.toNat_add]
        have hb := b.toNat_lt
        simp only [UInt64.toNat_ofNat] 
        exact Nat.mod_eq_of_lt (by omega)
      have hb : (i+1).toNat+k = b.toNat := by omega
      rw [ih (i+1) hb]
      simp [scanContains, hn]

theorem contains_entry (w : Array UInt32) (n : UInt32) (f : Nat)
    (bound : w.size < 2^64) :
    «contains$fuel» (m := Option) ((f+3+5*w.size)+2) w n =
      some (scanContains w n 0 w.size) := by
  change containsLoop (f+3+5*w.size) 0 w.size.toUInt64 w n = _
  apply contains_scan
  simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt bound]

abbrev argumentLoop (f : Nat) (i b nm : UInt64) (method : Bool) (a : Ast) (k : UInt64) (r : Rewrite) :=
  «$block_stateful_argument_8$fuel» (m := Option) f i b nm method a k r
def wideName (n : UInt32) : UInt64 := UInt64.ofInt (Int.ofNat n.toNat)

theorem argument_done (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite)
    (h : ¬ i < b) : argumentLoop (f+2) i b nm m a k r = some none := by
  simp [argumentLoop, «$block_stateful_argument_8$fuel», h]

theorem argument_hit (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite) (s : Stateful)
    (hb : i < b) (hs : r.params[i.toNat]? = some s) (hn : wideName s.func_name = nm)
    (hm : s.method = m) (hk : s.index = k + (if m then 1 else 0)) :
    argumentLoop (f+10) i b nm m a k r = some (some i) := by
  cases m <;> simp_all [argumentLoop, wideName, «$block_stateful_argument_8$fuel», «$block_stateful_argument_9$fuel», «$block_stateful_argument_12$fuel», «$block_stateful_argument_14$fuel», «$block_stateful_argument_16$fuel», «$block_stateful_argument_17$fuel», «$block_stateful_argument_20$fuel», «$block_stateful_argument_21$fuel», «$block_stateful_argument_22$fuel», «$block_stateful_argument_19$fuel», Vesper.add, «$block_add_0»]

theorem argument_name_miss (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite) (s : Stateful)
    (hb : i < b) (hs : r.params[i.toNat]? = some s) (hn : wideName s.func_name ≠ nm) :
    argumentLoop (f+11) i b nm m a k r = argumentLoop f (i+1) b nm m a k r := by
  simp [argumentLoop, wideName] at *
  simp [«$block_stateful_argument_8$fuel», «$block_stateful_argument_9$fuel», «$block_stateful_argument_12$fuel», «$block_stateful_argument_15$fuel», «$block_stateful_argument_16$fuel», «$block_stateful_argument_18$fuel», «$block_stateful_argument_19$fuel», «$block_stateful_argument_24$fuel», «$block_stateful_argument_25$fuel», «$block_stateful_argument_11$fuel», «$block_stateful_argument_27$fuel», hb, hs, hn]

theorem argument_method_miss (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite) (s : Stateful)
    (hb : i < b) (hs : r.params[i.toNat]? = some s) (hn : wideName s.func_name = nm) (hm : s.method ≠ m) :
    argumentLoop (f+11) i b nm m a k r = argumentLoop f (i+1) b nm m a k r := by
  simp [wideName] at hn
  simp [argumentLoop, «$block_stateful_argument_8$fuel», «$block_stateful_argument_9$fuel», «$block_stateful_argument_12$fuel», «$block_stateful_argument_14$fuel», «$block_stateful_argument_16$fuel», «$block_stateful_argument_18$fuel», «$block_stateful_argument_19$fuel», «$block_stateful_argument_24$fuel», «$block_stateful_argument_25$fuel», «$block_stateful_argument_11$fuel», «$block_stateful_argument_27$fuel», hb, hs, hn, hm]

theorem argument_index_miss (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite) (s : Stateful)
    (hb : i < b) (hs : r.params[i.toNat]? = some s) (hn : wideName s.func_name = nm)
    (hm : s.method = m) (hk : s.index ≠ k + (if m then 1 else 0)) :
    argumentLoop (f+13) i b nm m a k r = argumentLoop f (i+1) b nm m a k r := by
  cases m <;> simp_all [argumentLoop, wideName, «$block_stateful_argument_8$fuel», «$block_stateful_argument_9$fuel», «$block_stateful_argument_12$fuel», «$block_stateful_argument_14$fuel», «$block_stateful_argument_16$fuel», «$block_stateful_argument_17$fuel», «$block_stateful_argument_20$fuel», «$block_stateful_argument_21$fuel», «$block_stateful_argument_22$fuel», «$block_stateful_argument_19$fuel», «$block_stateful_argument_24$fuel», «$block_stateful_argument_25$fuel», «$block_stateful_argument_11$fuel», «$block_stateful_argument_27$fuel», Vesper.add, «$block_add_0»]

theorem argument_missing (f : Nat) (i b nm : UInt64) (m : Bool) (a : Ast) (k : UInt64) (r : Rewrite)
    (hb : i < b) (hs : r.params[i.toNat]? = none) :
    argumentLoop (f+5) i b nm m a k r = argumentLoop f (i+1) b nm m a k r := by
  simp [argumentLoop, «$block_stateful_argument_8$fuel», «$block_stateful_argument_9$fuel», «$block_stateful_argument_13$fuel», «$block_stateful_argument_11$fuel», «$block_stateful_argument_27$fuel», hb, hs]

/-- A finite first-match trace. Each missed row is justified by its actual
name, method, or receiver-adjusted index (or absent row); the cost records
the concrete emitted path, not machine timing. -/
inductive ArgumentTrace (r : Rewrite) (b nm : UInt64) (m : Bool) (k : UInt64) :
    UInt64 → Option UInt64 → Nat → Prop
  | done {i} (h : ¬ i < b) : ArgumentTrace r b nm m k i none 2
  | hit {i s} (hb : i < b) (hs : r.params[i.toNat]? = some s)
      (hn : wideName s.func_name = nm) (hm : s.method = m)
      (hk : s.index = k + (if m then 1 else 0)) : ArgumentTrace r b nm m k i (some i) 10
  | missing {i out cost} (hb : i < b) (hs : r.params[i.toNat]? = none)
      (t : ArgumentTrace r b nm m k (i+1) out cost) : ArgumentTrace r b nm m k i out (cost+5)
  | nameMiss {i s out cost} (hb : i < b) (hs : r.params[i.toNat]? = some s)
      (hn : wideName s.func_name ≠ nm)
      (t : ArgumentTrace r b nm m k (i+1) out cost) : ArgumentTrace r b nm m k i out (cost+11)
  | methodMiss {i s out cost} (hb : i < b) (hs : r.params[i.toNat]? = some s)
      (hn : wideName s.func_name = nm) (hm : s.method ≠ m)
      (t : ArgumentTrace r b nm m k (i+1) out cost) : ArgumentTrace r b nm m k i out (cost+11)
  | indexMiss {i s out cost} (hb : i < b) (hs : r.params[i.toNat]? = some s)
      (hn : wideName s.func_name = nm) (hm : s.method = m) (hk : s.index ≠ k + (if m then 1 else 0))
      (t : ArgumentTrace r b nm m k (i+1) out cost) : ArgumentTrace r b nm m k i out (cost+13)

theorem argument_trace {r b nm m k i out cost} (t : ArgumentTrace r b nm m k i out cost) (a : Ast) (f : Nat) :
    argumentLoop (f+cost) i b nm m a k r = some out := by
  induction t with
  | done h => exact argument_done _ _ _ _ _ _ _ _ h
  | hit hb hs hn hm hk => exact argument_hit _ _ _ _ _ _ _ _ _ hb hs hn hm hk
  | @missing i out cost hb hs t ih =>
    rw [show f+(cost+5) = (f+cost)+5 by omega, argument_missing _ _ _ _ _ _ _ _ hb hs, ih]
  | @nameMiss i s out cost hb hs hn t ih =>
    rw [show f+(cost+11) = (f+cost)+11 by omega, argument_name_miss _ _ _ _ _ _ _ _ _ hb hs hn, ih]
  | @methodMiss i s out cost hb hs hn hm t ih =>
    rw [show f+(cost+11) = (f+cost)+11 by omega, argument_method_miss _ _ _ _ _ _ _ _ _ hb hs hn hm, ih]
  | @indexMiss i s out cost hb hs hn hm hk t ih =>
    rw [show f+(cost+13) = (f+cost)+13 by omega, argument_index_miss _ _ _ _ _ _ _ _ _ hb hs hn hm hk, ih]

theorem argument_plain_entry (a : Ast) (r : Rewrite) (x : ExprNode) (k : UInt64) (out : Option UInt64) (cost f : Nat)
    (kind : (expr_at a x.a).kind = 2)
    (t : ArgumentTrace r r.params.size.toUInt64 (wideName (expr_at a x.a).a) false k 0 out cost) :
    «stateful_argument$fuel» (m := Option) ((f+cost)+4) a r x k = some out := by
  simp [«stateful_argument$fuel», kind]
  exact argument_trace t a f

theorem argument_method_entry (a : Ast) (r : Rewrite) (x : ExprNode) (k : UInt64) (out : Option UInt64) (cost f : Nat)
    (kind : (expr_at a x.a).kind = 7)
    (t : ArgumentTrace r r.params.size.toUInt64 (wideName (expr_at a x.a).b) true k 0 out cost) :
    «stateful_argument$fuel» (m := Option) ((f+cost)+6) a r x k = some out := by
  simp [«stateful_argument$fuel», kind]
  exact argument_trace t a f

abbrev changingOuter (f : Nat) (b i : UInt64) (best : Option UInt64) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32) :=
  «$block_changing_1$fuel» (m := Option) f b i best bs e n r skip st
abbrev changingRow (f : Nat) (b i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32) :=
  «$block_changing_4$fuel» (m := Option) f b i i best bs e n r skip st c
abbrev changingInner (f : Nat) (b j jb i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32) :=
  «$block_changing_18$fuel» (m := Option) f b j jb i i best c bs e n r skip st

theorem changing_skip (f : Nat) (b i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (h : c.id = skip) :
    changingRow (f+8) b i best c bs e n r skip st = changingOuter f b (i+1) best bs e n r skip st := by
  simp [changingRow, changingOuter, «$block_changing_4$fuel», «$block_changing_8$fuel», «$block_changing_10$fuel», «$block_changing_11$fuel», «$block_changing_13$fuel», «$block_changing_14$fuel», «$block_changing_31$fuel», «$block_changing_32$fuel», h]

theorem changing_left_outside (f : Nat) (b i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (hs : c.id ≠ skip) (h : st < c.start) :
    changingRow (f+8) b i best c bs e n r skip st = changingOuter f b (i+1) best bs e n r skip st := by
  simp [changingRow, changingOuter, «$block_changing_4$fuel», «$block_changing_9$fuel», «$block_changing_10$fuel», «$block_changing_11$fuel», «$block_changing_13$fuel», «$block_changing_14$fuel», «$block_changing_31$fuel», «$block_changing_32$fuel», hs, h]

theorem changing_right_outside (f : Nat) (b i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (hs : c.id ≠ skip) (hl : ¬ st < c.start) (h : c.end < e) :
    changingRow (f+8) b i best c bs e n r skip st = changingOuter f b (i+1) best bs e n r skip st := by
  simp [changingRow, changingOuter, «$block_changing_4$fuel», «$block_changing_9$fuel», «$block_changing_10$fuel», «$block_changing_12$fuel», «$block_changing_13$fuel», «$block_changing_14$fuel», «$block_changing_31$fuel», «$block_changing_32$fuel», hs, hl, h]

theorem changing_eligible (f : Nat) (b i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (hs : c.id ≠ skip) (hl : ¬ st < c.start) (hr : ¬ c.end < e) :
    changingRow (f+7) b i best c bs e n r skip st = changingInner f b 0 c.count i best c bs e n r skip st := by
  simp [changingRow, changingInner, «$block_changing_4$fuel», «$block_changing_9$fuel», «$block_changing_10$fuel», «$block_changing_12$fuel», «$block_changing_13$fuel», «$block_changing_15$fuel», «$block_changing_16$fuel», hs, hl, hr]

theorem changing_found (f : Nat) (b j jb i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (h : j < jb) (hn : r.changed[(c.first+j).toNat]? = some n)
    (rank : best = none ∨ bs ≤ c.start) :
    changingInner (f+9) b j jb i best c bs e n r skip st =
      changingInner f b (j+1) jb i (some i) c c.start e n r skip st := by
  cases best <;> simp_all [changingInner, «$block_changing_18$fuel», «$block_changing_19$fuel», «$block_changing_21$fuel», «$block_changing_24$fuel», «$block_changing_25$fuel», «$block_changing_26$fuel», «$block_changing_23$fuel», «$block_changing_27$fuel», «$block_changing_29$fuel», «$block_changing_30$fuel», «Option::is_none», «$block_Option::is_none_0», Vesper.add, «$block_add_0»]

theorem changing_earlier (f : Nat) (b j jb i prev : UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (h : j < jb) (hn : r.changed[(c.first+j).toNat]? = some n)
    (rank : ¬ bs ≤ c.start) :
    changingInner (f+9) b j jb i (some prev) c bs e n r skip st =
      changingInner f b (j+1) jb i (some prev) c bs e n r skip st := by
  simp only [UInt64.toNat_add] at hn
  simp [changingInner, «$block_changing_18$fuel», «$block_changing_19$fuel», «$block_changing_21$fuel», «$block_changing_25$fuel», «$block_changing_26$fuel», «$block_changing_23$fuel», «$block_changing_28$fuel», «$block_changing_29$fuel», «$block_changing_30$fuel», «Option::is_none», «$block_Option::is_none_0», Vesper.add, «$block_add_0», h, hn, rank]

theorem changing_other (f : Nat) (b j jb i : UInt64) (best : Option UInt64) (c : Lent) (bs e n : UInt32) (r : Rewrite) (skip st : UInt32)
    (h : j < jb) (hn : r.changed[(c.first+j).toNat]? ≠ some n) :
    changingInner (f+7) b j jb i best c bs e n r skip st =
      changingInner f b (j+1) jb i best c bs e n r skip st := by
  simp only [UInt64.toNat_add] at hn
  simp [changingInner, «$block_changing_18$fuel», «$block_changing_19$fuel», «$block_changing_22$fuel», «$block_changing_23$fuel», «$block_changing_28$fuel», «$block_changing_29$fuel», «$block_changing_30$fuel», Vesper.add, «$block_add_0», h, hn]

def expr (kind : UInt8) (start endPos a b c : UInt32) : ExprNode :=
  { kind := kind, start := start, «end» := endPos, a := a, b := b, c := c, d := 0, e := 0 }
def fixture : Ast := {
  exprs := #[expr 2 11 12 10 0 0,
    expr 7 12 13 0 0 0,
    expr 8 13 14 1 0 0,
    expr 2 14 15 20 0 0,
    expr 2 15 16 30 0 0,
    expr 2 16 17 40 0 0,
    expr 2 80 81 50 0 0,
    expr 2 18 19 60 0 0,
    expr 7 20 21 7 99 0,
    expr 12 22 23 0 2 0,
    expr 12 24 25 0 4 0,
    expr 12 26 27 0 5 0,
    expr 12 80 82 0 6 0,
    expr 6 28 29 8 0 0,
    expr 2 1 2 100 0 0,
    expr 15 10 70 0 0 0,
    expr 6 1 75 14 0 1,
    expr 7 2 3 0 101 0,
    expr 6 2 75 17 0 1,
    expr 12 30 31 0 2 0,
    expr 2 34 35 70 0 0]
  pats := #[{ kind := 2, start := 10, «end» := 11, a := 30, b := 0, c := 0 }]
  params := #[some { name := 40, pass := 0, projections := 0, projection_passes := 0, ty := 0, start := 69, «end» := 70 }]
  fns := #[some { name := 100, fip := false, generics := 0, params := 0, result := 0, effects := 0, body := 15, start := 0, «end» := 100 }]
  args := #[{ pass := 1, explicit := true, expr := 3, projections := 0 },
    { pass := 0, explicit := true, expr := 20, projections := 0 },
    { pass := 1, explicit := true, expr := 15, projections := 0 }]
  lists := #[some { first := 0, len := 2 }, some { first := 2, len := 1 }]
  pool := #[0, 1, 2]
  mutators := #[99]
}
def rewriteFixture : Rewrite := {
  params := #[{ func := 0, func_name := 100, index := 0, name := 200, method := false },
    { func := 0, func_name := 101, index := 1, name := 201, method := true }]
  lent := #[], changed := #[], allowed := #[], renamed := #[], fresh := 7
}
def captured := «changed_captures$fuel» (m := Option) replayFuel fixture (expr_at fixture 15)
def admitted := («uses_are_direct$fuel» (m := Option) replayFuel fixture rewriteFixture).map Prod.fst
def published := («find_lent$fuel» (m := Option) replayFuel fixture rewriteFixture).map Prod.snd
def publishObservation : Option (Array UInt64) := published.map (fun r =>
  r.lent.foldl (fun acc c => acc ++ #[c.id.toUInt64,c.start.toUInt64,c.«end».toUInt64,c.first,c.count,c.number])
    (#[r.fresh] ++ r.changed.map UInt32.toUInt64))
def pick (name st en skip : UInt32) := published.bind (fun r => «changing$fuel» (m := Option) replayFuel r name st en skip)
def deeper := published.map (fun r => { r with lent := r.lent.push { id := 99, start := 20, «end» := 40, first := 0, count := 1, number := 9 } })
def deeperPick (name st en skip : UInt32) := deeper.bind (fun r => «changing$fuel» (m := Option) replayFuel r name st en skip)
def bare := { fixture with exprs := fixture.exprs.push (expr 2 90 91 100 0 0) }
def bareAdmission := («uses_are_direct$fuel» (m := Option) replayFuel bare rewriteFixture).map Prod.fst
def patternBinding := «binds_within$fuel» (m := Option) replayFuel fixture 30 10 70
def paramBinding := «binds_within$fuel» (m := Option) replayFuel fixture 40 10 70
def excludedBinding := «binds_within$fuel» (m := Option) replayFuel fixture 40 10 69
def methodArgument := «stateful_argument$fuel» (m := Option) replayFuel fixture rewriteFixture (expr_at fixture 18) 0

theorem observed_root : «root_of$fuel» (m := Option) replayFuel fixture 2 = some (some 10) := by decide +kernel
theorem observed_nonplace : «root_of$fuel» (m := Option) replayFuel fixture 999 = some none := by decide +kernel
theorem observed_pattern_binding : patternBinding = some true := by decide +kernel
theorem observed_parameter_binding : paramBinding = some true := by decide +kernel
theorem observed_half_open : excludedBinding = some false := by decide +kernel
theorem observed_capture_order : captured = some #[10,20,60] := by decide +kernel
theorem observed_plain_argument : «stateful_argument$fuel» (m := Option) replayFuel fixture rewriteFixture (expr_at fixture 16) 0 = some (some 0) := by decide +kernel
theorem observed_method_argument : methodArgument = some (some 1) := by decide +kernel
theorem observed_method_wrong_index : «stateful_argument$fuel» (m := Option) replayFuel fixture rewriteFixture (expr_at fixture 18) 1 = some none := by decide +kernel
theorem observed_admitted : admitted = some true := by decide +kernel
theorem observed_publication : publishObservation = some #[9,10,20,60,10,20,60,15,10,70,0,3,7,15,10,70,3,3,8] := by decide +kernel
theorem observed_tie : pick 10 30 31 999 = some (some 1) := by decide +kernel
theorem observed_skip : pick 10 30 31 15 = some none := by decide +kernel
theorem observed_missing : pick 50 30 31 999 = some none := by decide +kernel
theorem observed_deeper : deeperPick 10 30 31 999 = some (some 2) := by decide +kernel
theorem observed_span : deeperPick 10 30 45 999 = some (some 1) := by decide +kernel
theorem observed_window : deeperPick 20 30 31 999 = some (some 1) := by decide +kernel
theorem observed_bare_refused : bareAdmission = some false := by decide +kernel

end CaptureSelect

#print axioms CaptureSelect.root_name
#print axioms CaptureSelect.root_field_step
#print axioms CaptureSelect.root_index_step
#print axioms CaptureSelect.root_nonplace
#print axioms CaptureSelect.root_path
#print axioms CaptureSelect.root_entry
#print axioms CaptureSelect.note_write_nonplace
#print axioms CaptureSelect.note_write_duplicate
#print axioms CaptureSelect.note_write_local
#print axioms CaptureSelect.note_write_capture
#print axioms CaptureSelect.contains_done
#print axioms CaptureSelect.contains_found
#print axioms CaptureSelect.contains_next
#print axioms CaptureSelect.contains_scan
#print axioms CaptureSelect.contains_entry
#print axioms CaptureSelect.argument_done
#print axioms CaptureSelect.argument_hit
#print axioms CaptureSelect.argument_name_miss
#print axioms CaptureSelect.argument_method_miss
#print axioms CaptureSelect.argument_index_miss
#print axioms CaptureSelect.argument_missing
#print axioms CaptureSelect.argument_trace
#print axioms CaptureSelect.argument_plain_entry
#print axioms CaptureSelect.argument_method_entry
#print axioms CaptureSelect.changing_skip
#print axioms CaptureSelect.changing_left_outside
#print axioms CaptureSelect.changing_right_outside
#print axioms CaptureSelect.changing_eligible
#print axioms CaptureSelect.changing_found
#print axioms CaptureSelect.changing_earlier
#print axioms CaptureSelect.changing_other
#print axioms CaptureSelect.observed_root
#print axioms CaptureSelect.observed_nonplace
#print axioms CaptureSelect.observed_pattern_binding
#print axioms CaptureSelect.observed_parameter_binding
#print axioms CaptureSelect.observed_half_open
#print axioms CaptureSelect.observed_capture_order
#print axioms CaptureSelect.observed_plain_argument
#print axioms CaptureSelect.observed_method_argument
#print axioms CaptureSelect.observed_method_wrong_index
#print axioms CaptureSelect.observed_admitted
#print axioms CaptureSelect.observed_publication
#print axioms CaptureSelect.observed_tie
#print axioms CaptureSelect.observed_skip
#print axioms CaptureSelect.observed_missing
#print axioms CaptureSelect.observed_deeper
#print axioms CaptureSelect.observed_span
#print axioms CaptureSelect.observed_window
#print axioms CaptureSelect.observed_bare_refused
