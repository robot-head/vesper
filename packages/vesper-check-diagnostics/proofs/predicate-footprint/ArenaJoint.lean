import ArenaPack
import FreshFamilyPartJoin
namespace Vesper
set_option maxRecDepth 32000
theorem enum_terminal_projected (fuel : Nat) (mark : UInt64) (a : Ast) (p : Prover) :
    «$block_enum_fresh_19$fuel» (m:=Option) (fuel+1) mark a p =
      let z := make_product p mark
      some (z.1,{p with kids:=z.2.kids,labels:=z.2.labels,pending_kids:=z.2.pending_kids,pending_labels:=z.2.pending_labels}) := rfl
theorem enum_terminal_exact (fuel : Nat) (a : Ast) (p : Prover) (ks : Array Val) (ls : Array UInt32)
    (hc : 0<ks.size) (hl : ks.size≤256) (hr : ks.size=ls.size)
    (hb : p.pending_kids.size=p.pending_labels.size)
    (hn : p.pending_kids.size+ks.size<2^64) (hp : p.kids.size≤65536) :
    «$block_enum_fresh_19$fuel» (m:=Option) (fuel+1) p.pending_kids.size.toUInt64 a (appendRows p ks ls) =
      some (⟨7,ks.size.toUInt64,p.kids.size.toUInt64⟩,publishRows p ks ls) := by
  rw [enum_terminal_projected,publish_many_exact p ks ls hc hl hr hb hn hp]
  rfl
theorem fresh_child_custody (fuel : Nat) (a : Ast) (p : Prover) (ty : UInt32) (depth : UInt64)
    (v : Val) (q : Prover)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p ty depth = some (v,q)) : FreshCustody p q := by
  have h0 := (FreshFamily_fresh_typed fuel a p ty depth v q h).symm
  simpa only [FreshCustody,freshProtected,Prod.mk.injEq] using h0
theorem fresh_child_prefix_from_pending (fuel : Nat) (a : Ast) (p : Prover) (ty : UInt32) (depth : UInt64)
    (v : Val) (q : Prover)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p ty depth = some (v,q))
    (hk : q.pending_kids=p.pending_kids) (hl : q.pending_labels=p.pending_labels) :
    InitPrefix p q := by
  have grow := ArenaFamily_fresh_typed fuel a p ty depth v q h
  exact ⟨grow.1,grow.2.1,grow.2.2,hk,hl⟩
theorem ordinary_rows_next_actual {a ty depth bound mark fuel i p q tail j final ks ls}
    (item : Val) (hi : i<bound)
    (child : «fresh_typed$fuel» (m:=Option) (fuel+3) a p (element_type a ty i) (depth+1)=some (item,q))
    (healthy : item.kind≠5)
    (pk : q.pending_kids=p.pending_kids) (pl : q.pending_labels=p.pending_labels)
    (rest : OrdinaryRowsTrace a ty depth bound mark fuel (i+1)
      (appendChild q item (element_label a ty i)) tail j final ks ls) :
    OrdinaryRowsTrace a ty depth bound mark (fuel+5) i p tail j final (item::ks) (element_label a ty i::ls) :=
  OrdinaryRowsTrace.next item hi child healthy
    (fresh_child_prefix_from_pending _ _ _ _ _ _ _ child pk pl)
    (fresh_child_custody _ _ _ _ _ _ _ child) rest
end Vesper
#print axioms Vesper.enum_terminal_projected
#print axioms Vesper.enum_terminal_exact
#print axioms Vesper.fresh_child_custody
#print axioms Vesper.fresh_child_prefix_from_pending
#print axioms Vesper.ordinary_rows_next_actual
