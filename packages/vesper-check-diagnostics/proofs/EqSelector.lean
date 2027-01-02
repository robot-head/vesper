import EqFull
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

inductive OldLookupTrace (old : Array Local) (name : UInt32) :
    UInt64→UInt64→Nat→Prop
| found {i : UInt64} {l : Local} (nonzero : i≠0)
    (row : old[(i-1).toNat]?=some l) (matchName : l.name=name) :
      OldLookupTrace old name i (i-1) 0
| skip {i selected : UInt64} {l : Local} {k : Nat} (nonzero : i≠0)
    (row : old[(i-1).toNat]?=some l) (other : l.name≠name)
    (rest : OldLookupTrace old name (i-1) selected k) :
      OldLookupTrace old name i selected (k+1)

theorem actual_lookup_found {old : Array Local} {name : UInt32} {i : UInt64} {l : Local}
    (n : Nat) (nonzero : i≠0) (row : old[(i-1).toNat]?=some l)
    (matchName : l.name=name) :
    «$block_lookup_1$fuel» (m:=Option) (n+4) i old name=some (i-1) := by
  simp only [«$block_lookup_1$fuel»,bne_iff_ne,nonzero,ite_true,«$block_lookup_3$fuel»,row,
    «$block_lookup_7$fuel»,matchName,beq_self_eq_true,«$block_lookup_9$fuel»]
  simp [nonzero]
#print axioms actual_lookup_found

theorem actual_lookup_skip {old : Array Local} {name : UInt32} {i : UInt64} {l : Local}
    (n : Nat) (nonzero : i≠0) (row : old[(i-1).toNat]?=some l)
    (other : l.name≠name) :
    «$block_lookup_1$fuel» (m:=Option) (n+7) i old name=
      «$block_lookup_1$fuel» (m:=Option) n (i-1) old name := by
  simp only [«$block_lookup_1$fuel»,bne_iff_ne,nonzero,ite_true,«$block_lookup_3$fuel»,row,
    «$block_lookup_7$fuel»,beq_iff_eq,other,ite_false,
    «$block_lookup_10$fuel»,«$block_lookup_11$fuel»,«$block_lookup_6$fuel»,«$block_lookup_5$fuel»]
  simp [nonzero]
#print axioms actual_lookup_skip

theorem actual_lookup_trace {old name i selected k}
    (trace : OldLookupTrace old name i selected k) (n : Nat) :
    «$block_lookup_1$fuel» (m:=Option) (n+7*k+4) i old name=some selected := by
  induction trace with
  | found nonzero row matchName=>simpa using actual_lookup_found n nonzero row matchName
  | @skip i selected l k nonzero row other rest ih =>
    have fuelEq:n+7*(k+1)+4=(n+7*k+4)+7:=by omega
    rw [fuelEq,actual_lookup_skip _ nonzero row other]
    exact ih
#print axioms actual_lookup_trace

theorem actual_lookup_selected {old name selected k}
    (trace : OldLookupTrace old name old.size.toUInt64 selected k) (n : Nat) :
    «lookup$fuel» (m:=Option) (n+7*k+6) old name=some selected := by
  change «$block_lookup_1$fuel» (m:=Option) (n+7*k+4) old.size.toUInt64 old name=_
  exact actual_lookup_trace trace n
#print axioms actual_lookup_selected

theorem actual_lookup_empty_end {old : Array Local} {name : UInt32} (n : Nat) :
    «$block_lookup_1$fuel» (m:=Option) (n+3) 0 old name=some old.size.toUInt64 := by rfl
#print axioms actual_lookup_empty_end

theorem actual_env_binder {pred : Pred} {value : Val} {old : Array Local} {sym : UInt32}
    (n : Nat) (binder : sym=pred.binder) :
    «env_value$fuel» (m:=Option) (n+3) pred value old sym=some value := by
  simp [«env_value$fuel»,binder]
#print axioms actual_env_binder

theorem actual_env_old {pred : Pred} {value : Val} {old : Array Local} {sym : UInt32}
    {selected : UInt64} {l : Local} (n : Nat) (other : sym≠pred.binder)
    (lookupRead : «lookup$fuel» (m:=Option) (n+2) old sym=some selected)
    (row : old[selected.toNat]?=some l) :
    «env_value$fuel» (m:=Option) (n+6) pred value old sym=some l.val := by
  simp [«env_value$fuel»,other,lookupRead,row]
#print axioms actual_env_old

theorem actual_env_missing {pred : Pred} {value : Val} {old : Array Local} {sym : UInt32}
    {selected : UInt64} (n : Nat) (other : sym≠pred.binder)
    (lookupRead : «lookup$fuel» (m:=Option) (n+2) old sym=some selected)
    (row : old[selected.toNat]?=Option.none) :
    «env_value$fuel» (m:=Option) (n+6) pred value old sym=some unknown := by
  simp [«env_value$fuel»,other,lookupRead,row]
#print axioms actual_env_missing

theorem actual_name_root {a : Ast} {id : UInt32} {e : ExprNode} (n : Nat)
    (expression : expr_at a id=e) (kind : e.kind=2) :
    «place_root$fuel» (m:=Option) (n+3) a id #[]=some (e.a,#[]) := by
  simp [«place_root$fuel»,«$block_place_root_0$fuel»,expression,kind]
#print axioms actual_name_root

theorem actual_empty_project (p : Prover) (v : Val) (n : Nat) :
    «project$fuel» (m:=Option) (n+4) p v #[]=some v := by rfl
#print axioms actual_empty_project

theorem actual_scalar_content (p : Prover) (v : Val) (scalar : v.kind≠7) :
    read_content p v=v := by
  simp [read_content,«$block_read_content_0»,is_cell,«$block_is_cell_0»,scalar]
#print axioms actual_scalar_content

theorem actual_name_place {a : Ast} {p : Prover} {pred : Pred} {value selected : Val}
    {old : Array Local} {id : UInt32} {e : ExprNode} (n : Nat)
    (expression : expr_at a id=e) (kind : e.kind=2) (known : e.a≠Vesper.none)
    (resolved : «env_value$fuel» (m:=Option) (n+5) pred value old e.a=some selected)
    (scalar : selected.kind≠7) :
    «place_value$fuel» (m:=Option) (n+9) a p pred value old id=some selected := by
  have root:=actual_name_root (n+4) expression kind
  simp only [«place_value$fuel»,«$block_place_value_0$fuel»,Bind.bind,Option.bind]
  rw [show Array.emptyWithCapacity 0=(#[] : Array Step) by rfl,root]
  change (if e.a==Vesper.none then _ else _)=_
  simp only [beq_iff_eq,known,ite_false,«$block_place_value_2$fuel»,«$block_place_value_3$fuel»,
    resolved,Bind.bind,Option.bind,actual_empty_project,actual_scalar_content p selected scalar]
  rfl
#print axioms actual_name_place

end Vesper.EqActual
