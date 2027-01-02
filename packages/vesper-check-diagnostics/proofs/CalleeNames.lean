import CalleeFull
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem actual_spend_word {p : Prover} (work : p.fuel≠0) :
    spend p=(true,{p with fuel:=p.fuel-1}) := by
  simp [spend,«$block_spend_0»,«$block_spend_2»,«$block_spend_3»,work,Id.run,pure]
#print axioms actual_spend_word

-- Actual source step dispatch for visible ordinary names. The lookup
-- is a genuine emitted result, not a supplied descriptor oracle.
-- No unsupported callback participates.
theorem actual_visible_name_step
    {n : Nat} {a : Ast} {p : Prover} {fr : Frame} {entry : Array Local}
    {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode} {slot : UInt64} {holder : Local}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=2) (lookupRead : «lookup$fuel» (m:=Option) (n+2) fr.locals e.a=some slot)
    (holderRead : fr.locals[slot.toNat]?=some holder) :
    «step$fuel» (m:=Option) (n+15) a p fr entry id want depth=
      some (holder.val,{p with fuel:=p.fuel-1},fr) := by
  have depthNo : ¬64≤depth:=UInt64.not_le.mpr depthOK
  simp only [«step$fuel»,«$block_step_0$fuel»,present,beq_iff_eq,Bool.false_eq_true,ite_false,
    «$block_step_2$fuel»,«$block_step_3$fuel»,depthNo,decide_false,«$block_step_6$fuel»,
    actual_spend_word work,«$block_step_7$fuel»,Bool.not_true,«$block_step_9$fuel»,«$block_step_10$fuel»,
    expression,suffix,«$block_step_14$fuel»,«$block_step_12$fuel»,kind,
    «$block_step_24$fuel»,«$block_step_25$fuel»,decide_true,ite_true,«$block_step_45$fuel»,
    lookupRead,«$block_step_49$fuel»,«$block_step_48$fuel»]
  simp only [show (2:UInt8)≠1 by decide,ite_false]
  change (match fr.locals[slot.toNat]? with
    | some l=>some (l.val,{p with fuel:=p.fuel-1},fr)
    | Option.none=>«$block_step_50$fuel» (m:=Option) (n+2) e a fr {p with fuel:=p.fuel-1}) = _
  rw [holderRead]
#print axioms actual_visible_name_step

theorem actual_evaluate_known_step {n : Nat} {a p fr entry id want depth v q out}
    (stepRead : «step$fuel» (m:=Option) (n+2) a p fr entry id want depth=some (v,q,out))
    (known : v.kind≠5) :
    «evaluate$fuel» (m:=Option) (n+4) a p fr entry id want depth=some (v,q,out) := by
  simp only [«evaluate$fuel»,«$block_evaluate_0$fuel»,stepRead]
  change (if v.kind==5 then _ else _)=_
  simp [known,«$block_evaluate_2$fuel»,«$block_evaluate_3$fuel»]
  try rfl
#print axioms actual_evaluate_known_step

theorem actual_visible_name_evaluate
    {n : Nat} {a : Ast} {p : Prover} {fr : Frame} {entry : Array Local}
    {id : UInt32} {want : Shape} {depth : UInt64} {e : ExprNode} {slot : UInt64} {holder : Local}
    (present : id≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (expression : expr_at a id=e) (suffix : fold_integer_suffix_kind a id=Option.none)
    (kind : e.kind=2) (lookupRead : «lookup$fuel» (m:=Option) (n+2) fr.locals e.a=some slot)
    (holderRead : fr.locals[slot.toNat]?=some holder) (known : holder.val.kind≠5) :
    «evaluate$fuel» (m:=Option) (n+17) a p fr entry id want depth=
      some (holder.val,{p with fuel:=p.fuel-1},fr) :=
  actual_evaluate_known_step (n:=n+13)
    (actual_visible_name_step present depthOK work expression suffix kind lookupRead holderRead) known
#print axioms actual_visible_name_evaluate
end Vesper.CalleeActual
