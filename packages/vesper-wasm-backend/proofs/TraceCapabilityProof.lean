import TraceCapabilityExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem absent_decl_ref (n : Nat) (ctx : Cx) (e : EffInst)
    (h : «Facts::decl_of» ctx.facts e.name = 0) :
    «trace_capability$fuel» (m:=Option) (n+7) ctx e = some false := by
  simp only [«trace_capability$fuel», «$block_trace_capability_0$fuel», h, BEq.rfl, ite_true,
    «$block_trace_capability_1$fuel», «$block_trace_capability_3$fuel», «$block_trace_capability_4$fuel»,
    «$block_trace_capability_6$fuel», «$block_trace_capability_7$fuel»]
  rfl

theorem explicit_inactive (n : Nat) (ctx : Cx) (ref : UInt64) (h : ctx.facts.trace_active = some false) :
    «$block_trace_capability_9$fuel» (m:=Option) (n+4) ref ctx = some false := by
  simp only [«$block_trace_capability_9$fuel», h, «$block_trace_capability_12$fuel», «$block_trace_capability_11$fuel»,
    Bool.not_false, ite_true, «$block_trace_capability_14$fuel»]
  rfl

theorem explicit_active_continuation (n : Nat) (ctx : Cx) (ref : UInt64)
    (h : ctx.facts.trace_active = some true) :
    «$block_trace_capability_9$fuel» (m:=Option) (n+4) ref ctx =
      «$block_trace_capability_16$fuel» (m:=Option) n ref ctx := by
  simp only [«$block_trace_capability_9$fuel», h, «$block_trace_capability_12$fuel», «$block_trace_capability_11$fuel»,
    Bool.not_true, Bool.false_eq_true, ite_false, «$block_trace_capability_15$fuel»]

theorem implicit_inactive (n : Nat) (ctx : Cx) (ref : UInt64) (h : ctx.facts.trace_active = none)
    (hrecords : «trace_records$fuel» (m:=Option) (n+2) ctx = some false) :
    «$block_trace_capability_9$fuel» (m:=Option) (n+4) ref ctx = some false := by
  simp only [«$block_trace_capability_9$fuel», h, «$block_trace_capability_13$fuel», hrecords, option_bind_some,
    «$block_trace_capability_11$fuel», Bool.not_false, ite_true, «$block_trace_capability_14$fuel»]
  rfl

theorem implicit_active_continuation (n : Nat) (ctx : Cx) (ref : UInt64) (h : ctx.facts.trace_active = none)
    (hrecords : «trace_records$fuel» (m:=Option) (n+2) ctx = some true) :
    «$block_trace_capability_9$fuel» (m:=Option) (n+4) ref ctx =
      «$block_trace_capability_16$fuel» (m:=Option) n ref ctx := by
  simp only [«$block_trace_capability_9$fuel», h, «$block_trace_capability_13$fuel», hrecords, option_bind_some,
    «$block_trace_capability_11$fuel», Bool.not_true, Bool.false_eq_true, ite_false, «$block_trace_capability_15$fuel»]

theorem param_scan_done (n : Nat) (i count : UInt64) (first second third : UInt32) (sig : Sig) (ctx : Cx)
    (h : ¬ i < count) :
    «$block_trace_op_24$fuel» (m:=Option) (n+2) i count first second third sig ctx = some true := by
  simp [«$block_trace_op_24$fuel», «$block_trace_op_26$fuel», h]

#print axioms absent_decl_ref
#print axioms explicit_inactive
#print axioms explicit_active_continuation
#print axioms implicit_inactive
#print axioms implicit_active_continuation
#print axioms param_scan_done
