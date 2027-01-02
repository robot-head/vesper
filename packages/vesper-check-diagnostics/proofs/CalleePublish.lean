import CalleeNames
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem actual_empty_update (n : Nat) (p : Prover) (old new : Val) :
    «update$fuel» (m:=Option) (n+3) p old #[] 0 new=some (new,p) := by
  rfl
#print axioms actual_empty_update

-- This exact emitted cut starts after RHS evaluation and successful
-- invariant guard. The empty direct source place cannot rebuild the
-- product arena. The actual try_set preserves lexical holder name,
-- and the actual post_slot read controls dirty publication.
theorem actual_direct_assignment_publish {n : Nat} {a : Ast} {p : Prover} {fr : Frame}
    {slot : UInt64} {holder : Local} {value : Val} {hasPost : Bool}
    (inside : slot.toNat<fr.locals.size) (known : value.kind≠5)
    (post : «post_slot$fuel» (m:=Option) (n+2) p slot=some hasPost) :
    «$block_assign_value_51$fuel» (m:=Option) (n+7) #[] value slot holder a fr p=
      some (unit,(if hasPost then {p with dirty:=true} else p),
        {fr with locals:=fr.locals.setIfInBounds slot.toNat ⟨holder.name,value⟩}) := by
  simp only [«$block_assign_value_51$fuel»,actual_empty_update,«$block_assign_value_54$fuel»,
    «$block_assign_value_55$fuel»,«$block_assign_value_58$fuel»,«$block_assign_value_59$fuel»]
  change (if value.kind==5 then _ else _)=_
  simp only [known,beq_iff_eq,Bool.false_eq_true,ite_false,inside,decide_true,Bool.not_true,post]
  cases hasPost <;> rfl
#print axioms actual_direct_assignment_publish

theorem actual_direct_assignment_selected {n a p fr slot holder value hasPost}
    (inside : slot.toNat<fr.locals.size) (known : value.kind≠5)
    (post : «post_slot$fuel» (m:=Option) (n+2) p slot=some hasPost)
    {ret after out}
    (run : «$block_assign_value_51$fuel» (m:=Option) (n+7) #[] value slot holder a fr p=some (ret,after,out)) :
    ret=unit ∧ after.wires=p.wires ∧ after.kids=p.kids ∧ after.labels=p.labels ∧
    out.locals[slot.toNat]?=some ⟨holder.name,value⟩ ∧
    (∀ j : Nat,j≠slot.toNat→out.locals[j]?=fr.locals[j]?) ∧ out.reach=fr.reach := by
  rw [actual_direct_assignment_publish inside known post] at run
  have eq:=Option.some.inj run
  cases eq
  cases hasPost <;> simp [Array.setIfInBounds,inside]
  all_goals intro j ne
  all_goals simp [Array.getElem?_set,ne,Ne.symm ne]
#print axioms actual_direct_assignment_selected

end Vesper.CalleeActual
