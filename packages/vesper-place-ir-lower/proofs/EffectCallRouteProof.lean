import EffectCallRouteExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem row_scan_exhausted (n : Nat) (count i row : UInt64) (calls : Array UInt64) (name : UInt32)
    (h : ¬ i < count) :
    «$block_row_var_1$fuel» (m:=Option) (n+2) count i calls name row = some none := by
  simp [«$block_row_var_1$fuel», «$block_row_var_3$fuel», h]

theorem row_scan_first_hit (n : Nat) (count i row : UInt64) (calls : Array UInt64) (name : UInt32)
    (h : i < count) (hexact : n32 (word calls (row+3+i*2)) = name) :
    «$block_row_var_1$fuel» (m:=Option) (n+3) count i calls name row =
      some (some (n32 (word calls (row+3+i*2+1)))) := by
  simp only [«$block_row_var_1$fuel», «$block_row_var_2$fuel», «$block_row_var_4$fuel», h, decide_true, ite_true, hexact, BEq.rfl]
  rfl

theorem row_starts_step (n : Nat) (i count offset : UInt64) (starts calls : Array UInt64) :
    «$block_call_row_starts_2$fuel» (m:=Option) (n+2) i count starts offset calls =
      «$block_call_row_starts_1$fuel» (m:=Option) n (i+1) count (starts.push offset)
        (offset+3+word calls (offset+2)*2) calls := by
  rfl

theorem row_starts_done (n : Nat) (i count offset : UInt64) (starts calls : Array UInt64)
    (h : ¬ i < count) :
    «$block_call_row_starts_1$fuel» (m:=Option) (n+2) i count starts offset calls = some starts := by
  simp [«$block_call_row_starts_1$fuel», «$block_call_row_starts_3$fuel», h]

theorem row_exact_span (n : Nat) (lo s0 s1 : UInt64) (calls starts : Array UInt64)
    (h0 : word calls (word starts lo) = s0)
    (h1 : word calls (word starts lo + 1) = s1) :
    «$block_find_call_row_18$fuel» (m:=Option) (n+5) lo calls s0 s1 starts =
      some (some (word starts lo)) := by
  simp only [«$block_find_call_row_18$fuel», «$block_find_call_row_20$fuel», «$block_find_call_row_22$fuel»,
    «$block_find_call_row_23$fuel», «$block_find_call_row_25$fuel», h0, h1, BEq.rfl, ite_true]
  rfl

theorem enclosing_done (n : Nat) (count i width s0 s1 : UInt64) (best : Option Hd)
    (a : Ast) (ef : Ef) (h : ¬ i < count) :
    «$block_enclosing_handler_1$fuel» (m:=Option) (n+2) count i best width a ef s0 s1 =
      some best := by
  simp [«$block_enclosing_handler_1$fuel», «$block_enclosing_handler_3$fuel», h]

theorem instance_wrong_arity (n : Nat) (a : Ast) (h : Hd) (tys : Array UInt32)
    (hne : h.arg_ty_count ≠ tys.size.toUInt64) :
    «handles_instance$fuel» (m:=Option) (n+3) a h tys = some false := by
  simp [«handles_instance$fuel», «$block_handles_instance_0$fuel», «$block_handles_instance_1$fuel», hne]

theorem instance_scan_done (n : Nat) (i count : UInt64) (a : Ast) (h : Hd) (tys : Array UInt32)
    (hdone : ¬ i < count) :
    «$block_handles_instance_5$fuel» (m:=Option) (n+2) i count a h tys = some true := by
  simp [«$block_handles_instance_5$fuel», «$block_handles_instance_7$fuel», hdone]

theorem route_nearest (n : Nat) (a : Ast) (e : Ex) (ef : Ef) (tys : Array UInt32) (h : Hd)
    (hnear : «enclosing_handler$fuel» (m:=Option) (n+1) a ef e.s0 e.s1 = some (some h)) :
    «routes_by_name$fuel» (m:=Option) (n+3) a ef e tys =
      «handles_instance$fuel» (m:=Option) n a h tys := by
  simp only [«routes_by_name$fuel», «$block_routes_by_name_0$fuel», hnear, option_bind_some, «$block_routes_by_name_2$fuel»]

theorem fallback_done (n : Nat) (i count : UInt64) (a : Ast) (ef : Ef) (tys : Array UInt32)
    (h : ¬ i < count) :
    «$block_routes_by_name_5$fuel» (m:=Option) (n+2) i count a ef tys = some true := by
  simp [«$block_routes_by_name_5$fuel», «$block_routes_by_name_7$fuel», h]

theorem fallback_wrong_instance (n : Nat) (i count : UInt64) (a : Ast) (ef : Ef) (tys : Array UInt32) (h : Hd)
    (hne : «handles_instance$fuel» (m:=Option) (n+2) a h tys = some false) :
    «$block_routes_by_name_8$fuel» (m:=Option) (n+3) i count h a ef tys = some false := by
  simp only [«$block_routes_by_name_8$fuel», hne, option_bind_some, Bool.not_false, «$block_routes_by_name_10$fuel», ite_true, «$block_routes_by_name_11$fuel»]
  rfl
theorem vars_replace_state (n : Nat) (v : Vars) (i : UInt64) (value : UInt32) :
    «$block_Vars::set_4$fuel» (m:=Option) (n+1) i v value =
      some ((), { v with vals := v.vals.setIfInBounds i.toNat value }) := by
  rfl

theorem producer_uses_updated_map (n : Nat) (i count : UInt64) (v v' : Vars) (r : CallRow)
    (p : Pair) (pairs : Array Pair) (rows : Array CallRow)
    (h : «Vars::set$fuel» (m:=Option) n v p.name p.ty = some ((), v')) :
    «$block_call_vars_33$fuel» (m:=Option) (n+1) i count v r p pairs rows =
      «$block_call_vars_32$fuel» (m:=Option) n i count v' r pairs rows := by
  simp only [«$block_call_vars_33$fuel», h, option_bind_some]

#print axioms row_scan_exhausted
#print axioms row_scan_first_hit
#print axioms row_starts_step
#print axioms row_starts_done
#print axioms row_exact_span
#print axioms enclosing_done
#print axioms instance_wrong_arity
#print axioms instance_scan_done
#print axioms route_nearest
#print axioms fallback_done
#print axioms fallback_wrong_instance
#print axioms vars_replace_state
#print axioms producer_uses_updated_map
