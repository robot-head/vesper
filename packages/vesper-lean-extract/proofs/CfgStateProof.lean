import CfgExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Exact raw table reads and placement-bit state.
theorem no_member_add (s : Array UInt64) : set_add s none = ((),s) := rfl
theorem no_member_remove (s : Array UInt64) : set_remove s none = (false,s) := rfl
theorem set_add_exact (s : Array UInt64) (k : UInt64) :
    set_add s (some k) = ((),s.setIfInBounds (k/64).toNat (u64_at s (k/64) ||| bit k)) := rfl
theorem set_remove_exact (s : Array UInt64) (k : UInt64) :
    set_remove s (some k) =
    ((u64_at s (k/64) &&& bit k) != 0,
      s.setIfInBounds (k/64).toNat (u64_at s (k/64) &&& (bit k ^^^ 18446744073709551615))) := rfl
theorem block_has_sentinel (all : Array UInt64) (b sw : UInt64) :
    block_has all b sw 18446744073709551615 = false := rfl
theorem block_has_exact (all : Array UInt64) (b sw k : UInt64)
    (h : k ≠ 18446744073709551615) :
    block_has all b sw k = (u64_at all (add (b*sw) (k/64)) &&& bit k != 0) := by
  simp [block_has,h]

theorem arg_at_exact (pos k : UInt64) : arg_at pos k = add (inc pos) (k*4) := rfl
theorem args_end_exact (p : Program) (pos : UInt64) :
    args_end p pos = arg_at pos («Program::op» p pos) := rfl
theorem block_params_exact (p : Program) (b : BlockRow) :
    block_params p b = add (add b.ha 3) («Program::op» p (inc b.ha)*2) := rfl
theorem program_word_exact (p : Program) (i : UInt64) :
    «Program::op» p i = u64_at p.ops i := rfl

theorem fns_absent (f : Fns) (name : UInt32) (h : u32_at f.by_name (w name) = 0) :
    «Fns::find» f name = 4294967295 := by simp [«Fns::find»,h]
theorem fns_present (f : Fns) (name : UInt32) (h : u32_at f.by_name (w name) ≠ 0) :
    «Fns::find» f name = u32_at f.by_name (w name)-1 := by simp [«Fns::find»,h]
theorem local_bit_type (f : Fun) (k : UInt64) (h : k < f.local_names.size.toUInt64) :
    «Fun::bit_ty» f k = u32_at f.local_tys k := by simp [«Fun::bit_ty»,h]
theorem value_bit_type (f : Fun) (k : UInt64) (h : ¬ k < f.local_names.size.toUInt64) :
    «Fun::bit_ty» f k = u32_at f.value_tys (k-f.local_names.size.toUInt64) := by
  simp [«Fun::bit_ty»,h]

-- A local tail Exit is converted only from a nonempty unreachable block
-- whose last instruction bears the function's own symbol.
theorem local_exit_normalization (f : Fun) (p : Program) (k : UInt64) (b : BlockRow) (last : InstRow)
    (hb : «Program::block» p (add f.row.b0 k) = b)
    (ht : b.term = 4) (hi : b.ic ≠ 0)
    (hl : «Program::inst» p (add b.i0 (b.ic-1)) = last)
    (ho : last.op = 21) (hn : «Program::op» p (inc last.a) = w f.row.name) :
    «Fun::block» f p k = {b with ic := b.ic-1, term := 0, ta := last.a, tn := 1} := by
  simp [«Fun::block»,hb,ht,hi,hl,ho,hn]

theorem ordinary_block_unchanged (f : Fun) (p : Program) (k : UInt64) (b : BlockRow)
    (hb : «Program::block» p (add f.row.b0 k) = b) (ht : b.term ≠ 4) :
    «Fun::block» f p k = b := by simp [«Fun::block»,hb,ht]
theorem empty_unreachable_unchanged (f : Fun) (p : Program) (k : UInt64) (b : BlockRow)
    (hb : «Program::block» p (add f.row.b0 k) = b) (hi : b.ic = 0) :
    «Fun::block» f p k = b := by
  by_cases h : b.term = 4 <;> simp [«Fun::block»,hb,hi,h]
theorem foreign_exit_unchanged (f : Fun) (p : Program) (k : UInt64) (b : BlockRow) (last : InstRow)
    (hb : «Program::block» p (add f.row.b0 k) = b)
    (ht : b.term = 4) (hi : b.ic ≠ 0)
    (hl : «Program::inst» p (add b.i0 (b.ic-1)) = last)
    (ho : last.op = 21) (hn : «Program::op» p (inc last.a) ≠ w f.row.name) :
    «Fun::block» f p k = b := by simp [«Fun::block»,hb,ht,hi,hl,ho,hn]
theorem nonexit_last_unchanged (f : Fun) (p : Program) (k : UInt64) (b : BlockRow) (last : InstRow)
    (hb : «Program::block» p (add f.row.b0 k) = b)
    (ht : b.term = 4) (hi : b.ic ≠ 0)
    (hl : «Program::inst» p (add b.i0 (b.ic-1)) = last)
    (ho : last.op ≠ 21) : «Fun::block» f p k = b := by
  simp [«Fun::block»,hb,ht,hi,hl,ho]

-- Exact finite scanning edges. The caller supplies the actual word bounds;
-- no assumption of termination on malformed raw tables is made.
theorem slot_hit (fuel : Nat) (i bound : UInt64) (f : Fun) (sym : UInt32)
    (h : i < bound) (he : u32_at f.local_names i = sym) :
    «$block_Fun::slot_bit_1$fuel» (m:=Option) (fuel+3) i bound f sym = some (some i) := by
  rw [«$block_Fun::slot_bit_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_Fun::slot_bit_2$fuel»]
  simp only [he,beq_self_eq_true,ite_true]
  rfl

theorem slot_done (fuel : Nat) (i bound : UInt64) (f : Fun) (sym : UInt32)
    (h : ¬ i < bound) :
    «$block_Fun::slot_bit_1$fuel» (m:=Option) (fuel+2) i bound f sym = some none := by
  rw [«$block_Fun::slot_bit_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem slot_miss (fuel : Nat) (i bound : UInt64) (f : Fun) (sym : UInt32)
    (h : i < bound) (he : u32_at f.local_names i ≠ sym) :
    «$block_Fun::slot_bit_1$fuel» (m:=Option) (fuel+5) i bound f sym =
    «$block_Fun::slot_bit_1$fuel» (m:=Option) fuel (i+1) bound f sym := by
  rw [«$block_Fun::slot_bit_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_Fun::slot_bit_2$fuel»]
  simp only [beq_iff_eq,he,ite_false]
  rw [«$block_Fun::slot_bit_5$fuel»,«$block_Fun::slot_bit_6$fuel»,«$block_Fun::slot_bit_8$fuel»]

theorem union_word_step (fuel : Nat) (i bound b sw : UInt64) (all set : Array UInt64)
    (h : i < bound) :
    «$block_union_block_1$fuel» (m:=Option) (fuel+3) i bound all b set sw =
    «$block_union_block_1$fuel» (m:=Option) fuel (i+1) bound all b
      (set.setIfInBounds i.toNat (u64_at set i ||| u64_at all (add (b*sw) i))) sw := by
  rw [«$block_union_block_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_union_block_2$fuel»,«$block_union_block_4$fuel»]
theorem union_done (fuel : Nat) (i bound b sw : UInt64) (all set : Array UInt64)
    (h : ¬ i < bound) :
    «$block_union_block_1$fuel» (m:=Option) (fuel+2) i bound all b set sw = some ((),set) := by
  rw [«$block_union_block_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rfl

-- Ordered value-rank search: exact raw midpoint and branch update.
-- The actual input contract supplies sorted value IDs and fitting bounds;
-- the equations themselves do not claim search correctness on unsorted
-- raw rows.
theorem value_step_right (fuel : Nat) (lo hi value : UInt64) (f : Fun)
    (h : ¬ lo ≥ hi) (ht : u64_at f.value_ids (add lo ((hi-lo)/2)) < value) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+5) lo hi f value =
    «$block_Fun::value_bit_1$fuel» (m:=Option) fuel (inc (add lo ((hi-lo)/2))) hi f value := by
  rw [«$block_Fun::value_bit_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_Fun::value_bit_4$fuel»,«$block_Fun::value_bit_5$fuel»]
  simp only [ht,decide_true,ite_true]
  rw [«$block_Fun::value_bit_7$fuel»,«$block_Fun::value_bit_9$fuel»]

theorem value_step_left (fuel : Nat) (lo hi value : UInt64) (f : Fun)
    (h : ¬ lo ≥ hi) (ht : ¬ u64_at f.value_ids (add lo ((hi-lo)/2)) < value) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+5) lo hi f value =
    «$block_Fun::value_bit_1$fuel» (m:=Option) fuel lo (add lo ((hi-lo)/2)) f value := by
  rw [«$block_Fun::value_bit_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_Fun::value_bit_4$fuel»,«$block_Fun::value_bit_5$fuel»]
  simp only [ht,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_Fun::value_bit_8$fuel»,«$block_Fun::value_bit_9$fuel»]

theorem value_done_hit (fuel : Nat) (lo hi value : UInt64) (f : Fun)
    (h : lo ≥ hi) (hs : lo < f.value_ids.size.toUInt64) (ht : u64_at f.value_ids lo = value) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+7) lo hi f value =
    some (some (add f.local_names.size.toUInt64 lo)) := by
  rw [«$block_Fun::value_bit_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_Fun::value_bit_3$fuel»,«$block_Fun::value_bit_2$fuel»]
  simp only [hs,decide_true,ite_true]
  rw [«$block_Fun::value_bit_10$fuel»,«$block_Fun::value_bit_12$fuel»]
  simp only [ht,beq_self_eq_true,ite_true]
  rfl

theorem value_done_missing (fuel : Nat) (lo hi value : UInt64) (f : Fun)
    (h : lo ≥ hi) (hs : ¬ lo < f.value_ids.size.toUInt64) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+7) lo hi f value = some none := by
  rw [«$block_Fun::value_bit_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_Fun::value_bit_3$fuel»,«$block_Fun::value_bit_2$fuel»]
  simp only [hs,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem value_done_different (fuel : Nat) (lo hi value : UInt64) (f : Fun)
    (h : lo ≥ hi) (hs : lo < f.value_ids.size.toUInt64)
    (ht : u64_at f.value_ids lo ≠ value) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+7) lo hi f value = some none := by
  rw [«$block_Fun::value_bit_1$fuel»]
  simp only [h,decide_true,ite_true]
  rw [«$block_Fun::value_bit_3$fuel»,«$block_Fun::value_bit_2$fuel»]
  simp only [hs,decide_true,ite_true]
  rw [«$block_Fun::value_bit_10$fuel»,«$block_Fun::value_bit_12$fuel»]
  simp only [beq_iff_eq,ht,ite_false]
  rfl

inductive SlotScan (bound : UInt64) (f : Fun) (sym : UInt32) :
    Nat → UInt64 → Option UInt64 → Prop where
  | hit (i : UInt64) (h : i < bound) (he : u32_at f.local_names i = sym) :
      SlotScan bound f sym 3 i (some i)
  | done (i : UInt64) (h : ¬ i < bound) : SlotScan bound f sym 2 i none
  | miss (cost : Nat) (i : UInt64) (result : Option UInt64)
      (h : i < bound) (he : u32_at f.local_names i ≠ sym)
      (rest : SlotScan bound f sym cost (i+1) result) :
      SlotScan bound f sym (cost+5) i result

theorem slot_scan_exact (bound : UInt64) (f : Fun) (sym : UInt32)
    (cost : Nat) (i : UInt64) (result : Option UInt64)
    (run : SlotScan bound f sym cost i result) (fuel : Nat) :
    «$block_Fun::slot_bit_1$fuel» (m:=Option) (fuel+cost) i bound f sym = some result := by
  induction run with
  | hit i h he => exact slot_hit fuel i bound f sym h he
  | done i h => exact slot_done fuel i bound f sym h
  | miss cost i result h he rest ih =>
    rw [show fuel+(cost+5) = (fuel+cost)+5 by omega]
    rw [slot_miss (fuel+cost) i bound f sym h he]
    exact ih

theorem slot_entry_exact (f : Fun) (sym : UInt32) (cost fuel : Nat) (result : Option UInt64)
    (run : SlotScan f.local_names.size.toUInt64 f sym cost 0 result) :
    «Fun::slot_bit$fuel» (m:=Option) (fuel+cost+2) f sym = some result := by
  rw [«Fun::slot_bit$fuel»,«$block_Fun::slot_bit_0$fuel»]
  exact slot_scan_exact f.local_names.size.toUInt64 f sym cost 0 result run fuel

inductive ValueSearch (f : Fun) (value : UInt64) :
    Nat → UInt64 → UInt64 → Option UInt64 → Prop where
  | hit (lo hi : UInt64) (h : lo ≥ hi) (hs : lo < f.value_ids.size.toUInt64)
      (ht : u64_at f.value_ids lo = value) :
      ValueSearch f value 7 lo hi (some (add f.local_names.size.toUInt64 lo))
  | missing (lo hi : UInt64) (h : lo ≥ hi) (hs : ¬ lo < f.value_ids.size.toUInt64) :
      ValueSearch f value 7 lo hi none
  | different (lo hi : UInt64) (h : lo ≥ hi) (hs : lo < f.value_ids.size.toUInt64)
      (ht : u64_at f.value_ids lo ≠ value) :
      ValueSearch f value 7 lo hi none
  | right (cost : Nat) (lo hi : UInt64) (result : Option UInt64)
      (h : ¬ lo ≥ hi) (ht : u64_at f.value_ids (add lo ((hi-lo)/2)) < value)
      (rest : ValueSearch f value cost (inc (add lo ((hi-lo)/2))) hi result) :
      ValueSearch f value (cost+5) lo hi result
  | left (cost : Nat) (lo hi : UInt64) (result : Option UInt64)
      (h : ¬ lo ≥ hi) (ht : ¬ u64_at f.value_ids (add lo ((hi-lo)/2)) < value)
      (rest : ValueSearch f value cost lo (add lo ((hi-lo)/2)) result) :
      ValueSearch f value (cost+5) lo hi result

theorem value_search_exact (f : Fun) (value : UInt64) (cost : Nat) (lo hi : UInt64)
    (result : Option UInt64) (run : ValueSearch f value cost lo hi result) (fuel : Nat) :
    «$block_Fun::value_bit_1$fuel» (m:=Option) (fuel+cost) lo hi f value = some result := by
  induction run with
  | hit lo hi h hs ht => exact value_done_hit fuel lo hi value f h hs ht
  | missing lo hi h hs => exact value_done_missing fuel lo hi value f h hs
  | different lo hi h hs ht => exact value_done_different fuel lo hi value f h hs ht
  | right cost lo hi result h ht rest ih =>
    rw [show fuel+(cost+5) = (fuel+cost)+5 by omega]
    rw [value_step_right (fuel+cost) lo hi value f h ht]
    exact ih
  | left cost lo hi result h ht rest ih =>
    rw [show fuel+(cost+5) = (fuel+cost)+5 by omega]
    rw [value_step_left (fuel+cost) lo hi value f h ht]
    exact ih

theorem value_entry_exact (f : Fun) (value : UInt64) (cost fuel : Nat) (result : Option UInt64)
    (run : ValueSearch f value cost 0 f.value_ids.size.toUInt64 result) :
    «Fun::value_bit$fuel» (m:=Option) (fuel+cost+2) f value = some result := by
  rw [«Fun::value_bit$fuel»,«$block_Fun::value_bit_0$fuel»]
  exact value_search_exact f value cost 0 f.value_ids.size.toUInt64 result run fuel

inductive UnionPlan (bound b sw : UInt64) (all : Array UInt64) :
    Nat → UInt64 → Array UInt64 → Array UInt64 → Prop where
  | done (i : UInt64) (set : Array UInt64) (h : ¬ i < bound) :
      UnionPlan bound b sw all 2 i set set
  | step (cost : Nat) (i : UInt64) (set result : Array UInt64)
      (h : i < bound)
      (rest : UnionPlan bound b sw all cost (i+1)
        (set.setIfInBounds i.toNat (u64_at set i ||| u64_at all (add (b*sw) i))) result) :
      UnionPlan bound b sw all (cost+3) i set result

theorem union_plan_exact (bound b sw : UInt64) (all : Array UInt64)
    (cost : Nat) (i : UInt64) (set result : Array UInt64)
    (run : UnionPlan bound b sw all cost i set result) (fuel : Nat) :
    «$block_union_block_1$fuel» (m:=Option) (fuel+cost) i bound all b set sw = some ((),result) := by
  induction run with
  | done i set h => exact union_done fuel i bound b sw all set h
  | step cost i set result h rest ih =>
    rw [show fuel+(cost+3) = (fuel+cost)+3 by omega]
    rw [union_word_step (fuel+cost) i bound b sw all set h]
    exact ih

theorem union_entry_exact (b sw : UInt64) (all set result : Array UInt64)
    (cost fuel : Nat) (run : UnionPlan sw b sw all cost 0 set result) :
    «union_block$fuel» (m:=Option) (fuel+cost+2) set all b sw = some ((),result) := by
  rw [«union_block$fuel»,«$block_union_block_0$fuel»]
  exact union_plan_exact sw b sw all cost 0 set result run fuel
