import FreshOrdinaryLoop
namespace Vesper
set_option maxRecDepth 32000

-- These are the actual projected result copies in emitted blocks65 and66.
theorem fresh_terminal_projected (fuel : Nat) (mark : UInt64) (a : Ast) (p : Prover) :
    «$block_fresh_typed_65$fuel» (m:=Option) (fuel+1) mark a p =
      let v := make_product p mark
      some (v.1,{p with kids:=v.2.kids,labels:=v.2.labels,pending_kids:=v.2.pending_kids,pending_labels:=v.2.pending_labels}) := rfl

theorem fresh_failed_projected (fuel : Nat) (mark : UInt64) (a : Ast) (p : Prover) :
    «$block_fresh_typed_66$fuel» (m:=Option) (fuel+1) mark a p =
      let v := abandon_product p mark
      some (v.1,{p with pending_kids:=v.2.pending_kids,pending_labels:=v.2.pending_labels}) := rfl

theorem fresh_terminal_exact (fuel : Nat) (a : Ast) (p : Prover) (ks : Array Val) (ls : Array UInt32)
    (hcount : 0<ks.size) (hlimit : ks.size≤256) (hrows : ks.size=ls.size)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+ks.size<2^64) (hpool : p.kids.size≤65536) :
    «$block_fresh_typed_65$fuel» (m:=Option) (fuel+1) p.pending_kids.size.toUInt64 a (appendRows p ks ls) =
      some (⟨7,ks.size.toUInt64,p.kids.size.toUInt64⟩,publishRows p ks ls) := by
  rw [fresh_terminal_projected,publish_many_exact p ks ls hcount hlimit hrows hpend hmax hpool]
  rfl

theorem fresh_failed_exact (fuel : Nat) (a : Ast) (p : Prover) (ks : Array Val) (ls : Array UInt32)
    (hpend : p.pending_kids.size=p.pending_labels.size) (hfit : p.pending_kids.size<2^64) :
    «$block_fresh_typed_66$fuel» (m:=Option) (fuel+1) p.pending_kids.size.toUInt64 a (appendRows p ks ls) =
      some (unknown,p) := by
  rw [fresh_failed_projected,abandon_known_prefix p ks ls hpend hfit]
  rfl

theorem ordinary_rows_equal_counts {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    ks.length=ls.length := by
  induction trace with
  | done => rfl
  | next item hi child healthy pref cust tail ih => simp [ih]

def restorePending (p q : Prover) : Prover :=
  {q with pending_kids:=p.pending_kids,pending_labels:=p.pending_labels}

theorem ordinary_rows_pending_exact {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    final = appendRows (restorePending p final) ks.toArray ls.toArray := by
  obtain ⟨hk,hl⟩ := ordinary_rows_pending_order trace
  have hk' : final.pending_kids = p.pending_kids++ks.toArray := by
    apply Array.toList_inj.mp
    simpa using hk
  have hl' : final.pending_labels = p.pending_labels++ls.toArray := by
    apply Array.toList_inj.mp
    simpa using hl
  cases final
  simp [appendRows,restorePending] at hk' hl' ⊢
  exact ⟨hk',hl'⟩

-- Exact end of an admitted ordinary loop: publication restores the
-- original pending rows and keeps every previously allocated child arena.
theorem ordinary_rows_terminal_publish {a ty depth bound fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound p.pending_kids.size.toUInt64 fuel i p (tail+2) j final ks ls)
    (done : ¬ j < bound) (hcount : 0<ks.length) (hlimit : ks.length≤256)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+ks.length<2^64) (hpool : final.kids.size≤65536) :
    «$block_fresh_typed_63$fuel» (m:=Option) fuel i bound p.pending_kids.size.toUInt64 ty a depth p =
      some (⟨7,ks.length.toUInt64,final.kids.size.toUInt64⟩,publishRows (restorePending p final) ks.toArray ls.toArray) := by
  rw [ordinary_rows_replay trace]
  rw [fresh_ordinary_terminal_dispatch (tail+1) j bound _ ty a depth final done]
  let b := restorePending p final
  have he : final = appendRows b ks.toArray ls.toArray := ordinary_rows_pending_exact trace
  have hrow : ks.toArray.size=ls.toArray.size := by simpa using ordinary_rows_equal_counts trace
  have hc : 0<ks.toArray.size := by simpa using hcount
  have hl : ks.toArray.size≤256 := by simpa using hlimit
  have hp : b.pending_kids.size=b.pending_labels.size := hpend
  have hm : b.pending_kids.size+ks.toArray.size<2^64 := by simpa [b,restorePending] using hmax
  have hb : b.kids.size≤65536 := hpool
  have ht := congrArg (fun q => «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) p.pending_kids.size.toUInt64 a q) he
  exact ht.trans (by simpa [b,restorePending] using fresh_terminal_exact tail a b ks.toArray ls.toArray hc hl hrow hp hm hb)

end Vesper
#print axioms Vesper.fresh_terminal_projected
#print axioms Vesper.fresh_failed_projected
#print axioms Vesper.fresh_terminal_exact
#print axioms Vesper.fresh_failed_exact
#print axioms Vesper.ordinary_rows_equal_counts
#print axioms Vesper.ordinary_rows_pending_exact
#print axioms Vesper.ordinary_rows_terminal_publish
