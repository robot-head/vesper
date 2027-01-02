import RecoveryExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Raw machine-word guards, exact published state.
theorem charge_refuses (w n : UInt64) (h : n > w) :
    charge w n = (false,w) := by simp [charge,h]
theorem charge_accepts (w n : UInt64) (h : ¬ n > w) :
    charge w n = (true,w-n) := by simp [charge,h]

theorem masked_default (x mask d : UInt64) (h : x &&& mask = 0) :
    field_or x mask d = d := by simp [field_or,h]
theorem masked_explicit (x mask d : UInt64) (h : x &&& mask ≠ 0) :
    field_or x mask d = x &&& mask := by simp [field_or,h]

theorem kind_present (t : Tokens) (i : UInt64) (k : UInt8)
    (h : t.kind[i.toNat]? = some k) : kind_at t i = k := by simp [kind_at,h]
theorem kind_missing (t : Tokens) (i : UInt64) (h : t.kind[i.toNat]? = none) :
    kind_at t i = 70 := by simp [kind_at,h,k_eof]
theorem token_end_present (t : Tokens) (i : UInt64) (e : UInt32)
    (h : t.start[(inc i).toNat]? = some e) :
    token_end t i = UInt64.ofInt (Int.ofNat e.toNat) := by simp [token_end,h]
theorem token_end_missing (t : Tokens) (i : UInt64)
    (h : t.start[(inc i).toNat]? = none) :
    token_end t i = w32 t.start i := by simp [token_end,h]

theorem extent_absent (e n z : UInt64) (u : Bool) :
    extent_of e n none z u = ⟨e,n,none,none,u⟩ := rfl
theorem extent_present (e n s z : UInt64) (u : Bool) :
    extent_of e n (some s) z u = ⟨e,n,some s,some z,u⟩ := rfl

theorem site_refuses (sites lim : Array UInt64) (s e k o r : UInt64)
    (h : sites.size.toUInt64 ≥ l_sites lim * 5) :
    push_site sites lim s e k o r = (false,sites) := by simp [push_site,h]
theorem site_publishes (sites lim : Array UInt64) (s e k o r : UInt64)
    (h : ¬ sites.size.toUInt64 ≥ l_sites lim * 5) :
    push_site sites lim s e k o r = (true,((((sites.push s).push e).push k).push o).push r) := by
  simp [push_site,h]

theorem closer_paren : closing 32 = 33 := rfl
theorem closer_bracket : closing 36 = 37 := rfl
theorem closer_brace : closing 34 = 35 := rfl

-- The actual macro scan discards the previous stack and starts one
-- expectation at the next token. The mutable outputs are returned together.
theorem macro_initial (fuel : Nat) (lim : Array UInt64) (limit opn w : UInt64)
    (old : Array UInt8) (t : Tokens) :
    «$block_macro_end_0$fuel» (m:=Option) (fuel+1) lim limit opn old t w =
    «$block_macro_end_1$fuel» (m:=Option) fuel (inc opn) lim limit #[closing (kind_at t opn)] t w := rfl

theorem macro_bound (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : i ≥ limit) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+3) i lim limit stack t w =
    some ((0,none),w,stack) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_true,ite_true]
  rfl

theorem macro_work_refuses (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : ¬ i ≥ limit) (hw : 1 > w) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+4) i lim limit stack t w =
    some ((17,none),w,stack) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_4$fuel»,«$block_macro_end_5$fuel»]
  simp only [charge_refuses w 1 hw]
  rfl

theorem macro_plain_step (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
    (hc : closing (kind_at t i) = 255) (hn : is_closer (kind_at t i) = false) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+9) i lim limit stack t w =
    «$block_macro_end_1$fuel» (m:=Option) fuel (inc i) lim limit stack t (w-1) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_4$fuel»,«$block_macro_end_5$fuel»]
  simp only [charge_accepts w 1 hw]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [«$block_macro_end_8$fuel»,«$block_macro_end_9$fuel»]
  simp only [hc,bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_12$fuel»]
  simp only [hn,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_19$fuel»,«$block_macro_end_20$fuel»,«$block_macro_end_13$fuel»]

theorem macro_open_step (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
    (hc : closing (kind_at t i) ≠ 255) (hd : ¬ stack.size.toUInt64 ≥ l_depth lim) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+9) i lim limit stack t w =
    «$block_macro_end_1$fuel» (m:=Option) fuel (inc i) lim limit
      (stack.push (closing (kind_at t i))) t (w-1) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_4$fuel»,«$block_macro_end_5$fuel»]
  simp only [charge_accepts w 1 hw]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_8$fuel»,«$block_macro_end_9$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left hc]
  rw [«$block_macro_end_11$fuel»]
  simp only [hd,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_15$fuel»,«$block_macro_end_16$fuel»,«$block_macro_end_13$fuel»]

theorem macro_depth_refuses (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
    (hc : closing (kind_at t i) ≠ 255) (hd : stack.size.toUInt64 ≥ l_depth lim) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+7) i lim limit stack t w =
    some ((13,none),w-1,stack) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_4$fuel»,«$block_macro_end_5$fuel»]
  simp only [charge_accepts w 1 hw]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_8$fuel»,«$block_macro_end_9$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left hc]
  rw [«$block_macro_end_11$fuel»]
  simp only [hd,decide_true,ite_true]
  rfl

-- A nonempty expected-closer stack is popped even on a wrong closer.
-- These equations expose the exact modular recorded depth and slice operation.
theorem macro_mismatched_pop (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (k : UInt8)
    (hn : stack.size.toUInt64 ≠ 0)
    (hm : u8_at stack (stack.size.toUInt64-1) ≠ k) :
    «$block_macro_end_18$fuel» (m:=Option) (fuel+6) i k lim limit stack t w =
    some ((0,none),w,stack.extract 0 (stack.size.toUInt64-1).toNat) := by
  rw [«$block_macro_end_18$fuel»]
  simp only [beq_iff_eq,hn,ite_false]
  rw [«$block_macro_end_22$fuel»,«$block_macro_end_23$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left hn]
  rw [«$block_macro_end_24$fuel»,«$block_macro_end_26$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left hm]
  rfl

theorem macro_final_pop (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (k : UInt8)
    (hn : stack.size.toUInt64 = 1)
    (hm : u8_at stack (stack.size.toUInt64-1) = k) :
    «$block_macro_end_18$fuel» (m:=Option) (fuel+8) i k lim limit stack t w =
    some ((0,some (inc i)),w,stack.extract 0 (stack.size.toUInt64-1).toNat) := by
  have h1 : (1 : UInt64) ≠ 0 := by decide
  have hm' : u8_at stack ((1 : UInt64)-1) = k := by simpa only [hn] using hm
  rw [«$block_macro_end_18$fuel»]
  simp only [hn,beq_iff_eq,h1,ite_false]
  rw [«$block_macro_end_22$fuel»,«$block_macro_end_23$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left h1]
  rw [«$block_macro_end_24$fuel»,«$block_macro_end_26$fuel»]
  simp only [hm',bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_28$fuel»,«$block_macro_end_29$fuel»]
  simp only [beq_self_eq_true,ite_true]
  rfl

theorem macro_nested_pop (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (k : UInt8)
    (hn : stack.size.toUInt64 ≠ 0) (h1 : stack.size.toUInt64 ≠ 1)
    (hm : u8_at stack (stack.size.toUInt64-1) = k) :
    «$block_macro_end_18$fuel» (m:=Option) (fuel+11) i k lim limit stack t w =
    «$block_macro_end_1$fuel» (m:=Option) fuel (inc i) lim limit
      (stack.extract 0 (stack.size.toUInt64-1).toNat) t w := by
  rw [«$block_macro_end_18$fuel»]
  simp only [beq_iff_eq,hn,ite_false]
  rw [«$block_macro_end_22$fuel»,«$block_macro_end_23$fuel»]
  simp only [bne_iff_ne]
  rw [ite_eq_left hn]
  rw [«$block_macro_end_24$fuel»,«$block_macro_end_26$fuel»]
  simp only [hm,bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_28$fuel»,«$block_macro_end_29$fuel»]
  simp only [beq_iff_eq,h1,ite_false]
  rw [«$block_macro_end_32$fuel»,«$block_macro_end_33$fuel»,«$block_macro_end_20$fuel»,«$block_macro_end_13$fuel»]

-- One shared prefix consumes exactly one unit of work before dispatching a
-- closer. A failed work guard leaves the stack untouched (above).
theorem macro_dispatch_closer (fuel : Nat) (i limit w : UInt64) (lim : Array UInt64)
    (stack : Array UInt8) (t : Tokens) (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
    (hc : closing (kind_at t i) = 255) (hn : is_closer (kind_at t i) = true) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+6) i lim limit stack t w =
    «$block_macro_end_18$fuel» (m:=Option) fuel i (kind_at t i) lim limit stack t (w-1) := by
  rw [«$block_macro_end_1$fuel»]
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_4$fuel»,«$block_macro_end_5$fuel»]
  simp only [charge_accepts w 1 hw]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_8$fuel»,«$block_macro_end_9$fuel»]
  simp only [hc,bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [«$block_macro_end_12$fuel»]
  simp only [hn,ite_true]

abbrev MacroResult := (UInt64 × Option UInt64) × UInt64 × Array UInt8

-- Finite source scan certificate. At each dispatch the supplied token table,
-- bound, work balance and depth must justify the exact next pushed/popped
-- stack (or terminal disposition). Cost is actual emitted block fuel, not
-- source work. Distinguish missing limit, work/depth refusal and mismatch.
inductive MacroScan (lim : Array UInt64) (limit : UInt64) (t : Tokens) :
    Nat → UInt64 → UInt64 → Array UInt8 → MacroResult → Prop where
  | bound (i w : UInt64) (stack : Array UInt8) (h : i ≥ limit) :
      MacroScan lim limit t 3 i w stack ((0,none),w,stack)
  | noWork (i w : UInt64) (stack : Array UInt8)
      (h : ¬ i ≥ limit) (hw : 1 > w) :
      MacroScan lim limit t 4 i w stack ((17,none),w,stack)
  | noDepth (i w : UInt64) (stack : Array UInt8)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
      (hc : closing (kind_at t i) ≠ 255) (hd : stack.size.toUInt64 ≥ l_depth lim) :
      MacroScan lim limit t 7 i w stack ((13,none),w-1,stack)
  | mismatch (i w : UInt64) (stack : Array UInt8)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w) (hc : closing (kind_at t i) = 255)
      (hcl : is_closer (kind_at t i) = true)
      (hn : stack.size.toUInt64 ≠ 0)
      (hm : u8_at stack (stack.size.toUInt64-1) ≠ kind_at t i) :
      MacroScan lim limit t 12 i w stack
        ((0,none),w-1,stack.extract 0 (stack.size.toUInt64-1).toNat)
  | matched (i w : UInt64) (stack : Array UInt8)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w) (hc : closing (kind_at t i) = 255)
      (hcl : is_closer (kind_at t i) = true)
      (hn : stack.size.toUInt64 = 1)
      (hm : u8_at stack (stack.size.toUInt64-1) = kind_at t i) :
      MacroScan lim limit t 14 i w stack
        ((0,some (inc i)),w-1,stack.extract 0 (stack.size.toUInt64-1).toNat)
  | advance (cost : Nat) (i w : UInt64) (stack : Array UInt8) (result : MacroResult)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
      (hc : closing (kind_at t i) = 255) (hcl : is_closer (kind_at t i) = false)
      (rest : MacroScan lim limit t cost (inc i) (w-1) stack result) :
      MacroScan lim limit t (cost+9) i w stack result
  | push (cost : Nat) (i w : UInt64) (stack : Array UInt8) (result : MacroResult)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
      (hc : closing (kind_at t i) ≠ 255) (hd : ¬ stack.size.toUInt64 ≥ l_depth lim)
      (rest : MacroScan lim limit t cost (inc i) (w-1)
        (stack.push (closing (kind_at t i))) result) :
      MacroScan lim limit t (cost+9) i w stack result
  | pop (cost : Nat) (i w : UInt64) (stack : Array UInt8) (result : MacroResult)
      (h : ¬ i ≥ limit) (hw : ¬ 1 > w)
      (hc : closing (kind_at t i) = 255) (hcl : is_closer (kind_at t i) = true)
      (hn : stack.size.toUInt64 ≠ 0) (h1 : stack.size.toUInt64 ≠ 1)
      (hm : u8_at stack (stack.size.toUInt64-1) = kind_at t i)
      (rest : MacroScan lim limit t cost (inc i) (w-1)
        (stack.extract 0 (stack.size.toUInt64-1).toNat) result) :
      MacroScan lim limit t (cost+17) i w stack result

theorem macro_scan_exact (lim : Array UInt64) (limit : UInt64) (t : Tokens)
    (cost : Nat) (i w : UInt64) (stack : Array UInt8) (result : MacroResult)
    (run : MacroScan lim limit t cost i w stack result) (fuel : Nat) :
    «$block_macro_end_1$fuel» (m:=Option) (fuel+cost) i lim limit stack t w = some result := by
  induction run with
  | bound i w stack h => exact macro_bound fuel i limit w lim stack t h
  | noWork i w stack h hw => exact macro_work_refuses fuel i limit w lim stack t h hw
  | noDepth i w stack h hw hc hd => exact macro_depth_refuses fuel i limit w lim stack t h hw hc hd
  | mismatch i w stack h hw hc hcl hn hm =>
    rw [show fuel+12 = (fuel+6)+6 by omega]
    rw [macro_dispatch_closer (fuel+6) i limit w lim stack t h hw hc hcl]
    exact macro_mismatched_pop fuel i limit (w-1) lim stack t (kind_at t i) hn hm
  | matched i w stack h hw hc hcl hn hm =>
    rw [show fuel+14 = (fuel+8)+6 by omega]
    rw [macro_dispatch_closer (fuel+8) i limit w lim stack t h hw hc hcl]
    exact macro_final_pop fuel i limit (w-1) lim stack t (kind_at t i) hn hm
  | advance cost i w stack result h hw hc hcl rest ih =>
    rw [show fuel+(cost+9) = (fuel+cost)+9 by omega]
    rw [macro_plain_step (fuel+cost) i limit w lim stack t h hw hc hcl]
    exact ih
  | push cost i w stack result h hw hc hd rest ih =>
    rw [show fuel+(cost+9) = (fuel+cost)+9 by omega]
    rw [macro_open_step (fuel+cost) i limit w lim stack t h hw hc hd]
    exact ih
  | pop cost i w stack result h hw hc hcl hn h1 hm rest ih =>
    rw [show fuel+(cost+17) = ((fuel+cost)+11)+6 by omega]
    rw [macro_dispatch_closer ((fuel+cost)+11) i limit w lim stack t h hw hc hcl]
    rw [macro_nested_pop (fuel+cost) i limit (w-1) lim stack t (kind_at t i) hn h1 hm]
    exact ih

theorem macro_entry_exact (lim : Array UInt64) (limit opn w : UInt64)
    (t : Tokens) (old : Array UInt8) (cost fuel : Nat) (result : MacroResult)
    (run : MacroScan lim limit t cost (inc opn) w #[closing (kind_at t opn)] result) :
    «macro_end$fuel» (m:=Option) (fuel+cost+2) t lim opn limit w old = some result := by
  rw [«macro_end$fuel»]
  rw [macro_initial (fuel+cost) lim limit opn w old t]
  exact macro_scan_exact lim limit t cost (inc opn) w #[closing (kind_at t opn)] result run fuel

theorem packed_limits_exact (a b : UInt64) :
    editor_limits a b =
    #[131072, field_or (b >>> 32) 4294967295 16384,
      field_or a 255 64, field_or (a >>> 8) 255 48,
      field_or (a >>> 16) 65535 256, field_or (a >>> 32) 65535 256,
      field_or b 4294967295 16777216, field_or (a >>> 48) 65535 256] := rfl

-- Error precedence, including hard-limit rejection before source and work
-- limits, for arbitrary raw supplied limit rows.
theorem preflight_decision (lim : Array UInt64) (n w : UInt64) :
    preflight lim n w =
      if l_source lim > 1048576 ∨ l_tokens lim > 65536 ∨ l_diags lim > 128 ∨
        l_depth lim > 128 ∨ l_depth lim = 0 ∨ l_sites lim > 4096 ∨
        l_decls lim > 4096 ∨ w > 134217728 ∨ l_ident lim > 1024 then 1
      else if n > l_source lim then 10 else if n > w then 17 else 0 := by
  by_cases h0 : l_source lim > 1048576
  · simp [preflight,h0]
  by_cases h1 : l_tokens lim > 65536
  · simp [preflight,h0,h1]
  by_cases h2 : l_diags lim > 128
  · simp [preflight,h0,h1,h2]
  by_cases h3 : l_depth lim > 128
  · simp [preflight,h0,h1,h2,h3]
  by_cases h4 : l_depth lim = 0
  · simp [preflight,h0,h1,h2,h4]
  by_cases h5 : l_sites lim > 4096
  · simp [preflight,h0,h1,h2,h3,h4,h5]
  by_cases h6 : l_decls lim > 4096
  · simp [preflight,h0,h1,h2,h3,h4,h5,h6]
  by_cases h7 : w > 134217728
  · simp [preflight,h0,h1,h2,h3,h4,h5,h6,h7]
  by_cases h8 : l_ident lim > 1024
  · simp [preflight,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  by_cases hs : n > l_source lim
  · simp [preflight,h0,h1,h2,h3,h4,h5,h6,h7,h8,hs]
  by_cases hw : n > w
  · simp [preflight,h0,h1,h2,h3,h4,h5,h6,h7,h8,hs,hw]
  simp [preflight,h0,h1,h2,h3,h4,h5,h6,h7,h8,hs,hw]
