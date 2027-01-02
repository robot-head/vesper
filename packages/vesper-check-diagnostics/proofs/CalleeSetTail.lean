import CalleePublish
import CalleeSettle
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem actual_empty_invariant (n : Nat) (a : Ast) (p : Prover) (reach : UInt64) (v : Val) (e : ExprNode) :
    «keeps_field_invariant$fuel» (m:=Option) (n+3) a p reach #[] v e=some (true,p) := by
  rfl
#print axioms actual_empty_invariant

theorem actual_empty_project (n : Nat) (p : Prover) (v : Val) :
    «project$fuel» (m:=Option) (n+4) p v #[]=some v := by
  rfl
#print axioms actual_empty_project

-- Actual source SET path after RHS evaluation, with real current
-- local descriptor reread by the earlier source cut. No fit/settle
-- callback: use the actual source nonliteral same-shape identity.
theorem actual_scalar_set_tail {n : Nat} {a : Ast} {e : ExprNode}
    {p : Prover} {fr : Frame} {slot : UInt64} {holder : Local} {value : Val} {hasPost : Bool}
    (inside : slot.toNat<fr.locals.size)
    (nonliteral : value.kind≠3) (known : value.kind≠5) (scalar : holder.val.kind≠7)
    (sameKind : value.kind=holder.val.kind) (sameWidth : value.width=holder.val.width)
    (post : «post_slot$fuel» (m:=Option) (n+2) p slot=some hasPost) :
    «$block_assign_value_21$fuel» (m:=Option) (n+12) #[] value slot holder holder.val a e fr p=
      some (unit,(if hasPost then {p with dirty:=true} else p),
        {fr with locals:=fr.locals.setIfInBounds slot.toNat ⟨holder.name,value⟩}) := by
  simp only [«$block_assign_value_21$fuel»,settle_scalar_identity (n+1) p value holder.val nonliteral scalar sameKind sameWidth]
  change (if value.kind==5 then _ else _)=_
  simp only [known,beq_iff_eq,Bool.false_eq_true,ite_false,«$block_assign_value_25$fuel»,«$block_assign_value_26$fuel»,
    «$block_assign_value_23$fuel»,actual_empty_invariant,«$block_assign_value_50$fuel»]
  change «$block_assign_value_51$fuel» (m:=Option) (n+7) #[] value slot holder a fr p=_
  exact actual_direct_assignment_publish inside known post
#print axioms actual_scalar_set_tail

-- Reread the actual holder AFTER evaluating RHS; project empty path
-- and select actual SET spelling before the exact source SET tail.
theorem actual_direct_set_after_rhs {n : Nat} {a : Ast} {e : ExprNode} {p : Prover}
    {fr : Frame} {s : Shape} {slot : UInt64} {holder : Local} {value : Val}
    {root : UInt32} {hasPost : Bool}
    (lookupRead : «lookup$fuel» (m:=Option) (n+14) fr.locals root=some slot)
    (holderRead : fr.locals[slot.toNat]?=some holder)
    (inside : slot.toNat<fr.locals.size)
    (setName : «named$fuel» (m:=Option) (n+12) a e.a "="=some true)
    (nonliteral : value.kind≠3) (known : value.kind≠5) (scalar : holder.val.kind≠7)
    (sameKind : value.kind=holder.val.kind) (sameWidth : value.width=holder.val.width)
    (post : «post_slot$fuel» (m:=Option) (n+2) p slot=some hasPost) :
    «$block_assign_value_15$fuel» (m:=Option) (n+15) #[] s value root a e fr p=
      some (unit,(if hasPost then {p with dirty:=true} else p),
        {fr with locals:=fr.locals.setIfInBounds slot.toNat ⟨holder.name,value⟩}) := by
  simp only [«$block_assign_value_15$fuel»,lookupRead]
  change (match fr.locals[slot.toNat]? with
    | some l=>«$block_assign_value_18$fuel» (m:=Option) (n+14) #[] s value slot l a e fr p
    | Option.none=>«$block_assign_value_19$fuel» (m:=Option) (n+14) a fr p)=_
  rw [holderRead]
  simp only [«$block_assign_value_18$fuel»,«$block_assign_value_17$fuel»,actual_empty_project,setName]
  change «$block_assign_value_21$fuel» (m:=Option) (n+12) #[] value slot holder holder.val a e fr p=_
  exact actual_scalar_set_tail inside nonliteral known scalar sameKind sameWidth post
#print axioms actual_direct_set_after_rhs
end Vesper.CalleeActual
