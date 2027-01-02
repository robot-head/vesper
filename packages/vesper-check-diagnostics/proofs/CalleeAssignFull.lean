import CalleeSetTail
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Exact full original direct scalar assignment, including actual root
-- extraction, first read/shape, actual visible-name RHS evaluation and
-- source post-RHS holder lookup, SET settle and final publication.
-- Different fuel-indexed actual lookup results are explicit; the
-- original lookup's deterministic finite reverse-scan proof can
-- discharge equality at a selected lexical slot.
theorem actual_direct_name_assignment
    {n : Nat} {a : Ast} {p : Prover} {fr : Frame} {entry : Array Local}
    {e rhsExpr : ExprNode} {depth : UInt64} {root : UInt32}
    {firstSlot slot rhsSlot : UInt64} {first holder rhs : Local} {hasPost : Bool}
    (rootRead : «place_root$fuel» (m:=Option) (n+23) a e.b #[]=some (root,#[]))
    (rootKnown : root≠Vesper.none)
    (firstRead : «lookup$fuel» (m:=Option) (n+21) fr.locals root=some firstSlot)
    (firstHolder : fr.locals[firstSlot.toNat]?=some first)
    (firstSupported : supported (shape_of first.val)=true)
    (rhsKnown : e.c≠Vesper.none) (depthOK : depth<64) (work : p.fuel≠0)
    (rhsExpression : expr_at a e.c=rhsExpr)
    (rhsSuffix : fold_integer_suffix_kind a e.c=Option.none) (rhsKind : rhsExpr.kind=2)
    (rhsLookup : «lookup$fuel» (m:=Option) (n+2) fr.locals rhsExpr.a=some rhsSlot)
    (rhsHolder : fr.locals[rhsSlot.toNat]?=some rhs)
    (notDeclined : p.declined=false)
    (secondRead : «lookup$fuel» (m:=Option) (n+15) fr.locals root=some slot)
    (secondHolder : fr.locals[slot.toNat]?=some holder)
    (inside : slot.toNat<fr.locals.size)
    (setName : «named$fuel» (m:=Option) (n+13) a e.a "="=some true)
    (nonliteral : rhs.val.kind≠3) (known : rhs.val.kind≠5) (scalar : holder.val.kind≠7)
    (sameKind : rhs.val.kind=holder.val.kind) (sameWidth : rhs.val.width=holder.val.width)
    (post : «post_slot$fuel» (m:=Option) (n+3) {p with fuel:=p.fuel-1} slot=some hasPost) :
    «assign_value$fuel» (m:=Option) (n+25) a p fr entry e depth=
      some (unit,(if hasPost then {p with fuel:=p.fuel-1,dirty:=true}
                  else {p with fuel:=p.fuel-1}),
        {fr with locals:=fr.locals.setIfInBounds slot.toNat ⟨holder.name,rhs.val⟩}) := by
  simp only [«assign_value$fuel»,«$block_assign_value_0$fuel»]
  rw [show Array.emptyWithCapacity 0=(#[] : Array Step) from rfl,rootRead]
  change (if root==Vesper.none then _ else _)=_
  simp only [rootKnown,beq_iff_eq,Bool.false_eq_true,ite_false,
    «$block_assign_value_2$fuel»,«$block_assign_value_3$fuel»,firstRead]
  change (match fr.locals[firstSlot.toNat]? with
    | some l=>«$block_assign_value_6$fuel» (m:=Option) (n+21) #[] l root a depth e entry fr p
    | Option.none=>«$block_assign_value_7$fuel» (m:=Option) (n+21) a fr p)=_
  rw [firstHolder]
  simp only [«$block_assign_value_6$fuel»,actual_empty_project,«$block_assign_value_5$fuel»,firstSupported,
    Bool.not_true, Bool.false_eq_true,ite_false,«$block_assign_value_10$fuel»,«$block_assign_value_11$fuel»]
  simp only [Bind.bind,Option.bind,firstSupported,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [actual_visible_name_evaluate (want:=shape_of first.val) (entry:=entry) rhsKnown depthOK work
    rhsExpression rhsSuffix rhsKind rhsLookup rhsHolder known]
  change (if p.declined then _ else _)=_
  simp only [notDeclined,Bool.false_eq_true,ite_false,«$block_assign_value_14$fuel»]
  have h:=actual_direct_set_after_rhs (s:=shape_of first.val) secondRead secondHolder inside setName nonliteral known scalar sameKind sameWidth post
  simpa [notDeclined] using h
#print axioms actual_direct_name_assignment

end Vesper.CalleeActual
