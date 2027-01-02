import Recursion
namespace Vesper
set_option maxRecDepth 16000

-- The shape proof depends only on the actual append-only arenas, not
-- the pending builder stack. This supports the second child being
-- constructed while the first child's row is pending.
def InitArenaPrefix (p q : Prover) : Prop :=
  (∃ w : Array UInt64, q.wires=p.wires++w) ∧
  (∃ k : Array Val, q.kids=p.kids++k) ∧
  (∃ l : Array UInt32, q.labels=p.labels++l)

theorem arena_shape_prefix {p q v tree} (h : InitShape p v tree) (hp : InitArenaPrefix p q) :
    InitShape q v tree := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩⟩ := hp
  induction h with
  | atom hkind hwidth htyped hspan =>
    exact .atom hkind hwidth htyped (by rw [hw,Array.size_append]; omega)
  | @pair v left right ll lr tl tr hv hwidth hbound hlabelBound hnonwrap hleft hright hll hlr left_shape right_shape ihl ihr =>
    have he1 : (v.at+1).toNat=v.at.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hnonwrap]
    have hread0 : kid q v 0=kid p v 0 := by
      simp [kid,hv,hwidth,hk,Array.getElem?_append_left (show v.at.toNat<p.kids.size by omega)]
    have hread1 : kid q v 1=kid p v 1 := by
      simp [kid,hv,hwidth,hk,he1,Array.getElem?_append_left (show v.at.toNat+1<p.kids.size by omega)]
    exact .pair hv hwidth (by rw [hk,Array.size_append]; omega)
      (by rw [hl,Array.size_append]; omega) hnonwrap (hread0.trans hleft) (hread1.trans hright)
      (by rw [hl,Array.getElem?_append_left (by omega)]; exact hll)
      (by rw [hl,Array.getElem?_append_left (by omega)]; exact hlr) ihl ihr
#print axioms arena_shape_prefix

def restorePending (p q : Prover) : Prover :=
  {q with pending_kids:=p.pending_kids,pending_labels:=p.pending_labels}

theorem actual_child_shape_publication (p p1 p2 : Prover) (left right : Val) (ll lr : UInt32)
    (tl tr : InitTree)
    (hprefix1 : InitPrefix p p1) (hleft : InitShape p1 left tl)
    (hprefix2 : InitPrefix (appendPending p1 left ll) p2) (hright : InitShape p2 right tr)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hpmax : p.pending_kids.size+2<2^64)
    (hbal : p2.kids.size=p2.labels.size) (hmax : p2.kids.size≤65536) :
    projectedProduct (appendPending p2 right lr) p.pending_kids.size.toUInt64 =
      (⟨7,2,p2.kids.size.toUInt64⟩,publishPair (restorePending p p2) left right ll lr) ∧
    InitShape (publishPair (restorePending p p2) left right ll lr) ⟨7,2,p2.kids.size.toUInt64⟩ (.pair ll lr tl tr) ∧
    InitPrefix p (publishPair (restorePending p p2) left right ll lr) := by
  let base := restorePending p p2
  obtain ⟨hw1,hk1,hl1,hpending1,hpl1⟩ := hprefix1
  obtain ⟨hw2,hk2,hl2,hpending2,hpl2⟩ := hprefix2
  have hprefixBase : InitPrefix p1 base := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [base,restorePending,appendPending] using hw2
    · simpa [base,restorePending,appendPending] using hk2
    · simpa [base,restorePending,appendPending] using hl2
    · simp [base,restorePending,hpending1]
    · simp [base,restorePending,hpl1]
  have hleft' := init_shape_prefix hleft hprefixBase
  have hright' : InitShape base right tr := by
    apply arena_shape_prefix hright
    exact ⟨⟨#[],by simp [base,restorePending]⟩,⟨#[],by simp [base,restorePending]⟩,⟨#[],by simp [base,restorePending]⟩⟩
  have hstate : p2=appendPending base left ll := by
    cases p2
    simp [base,restorePending,appendPending] at *
    exact ⟨hpending2.trans (congrArg (fun a : Array Val => a.push left) hpending1),
      hpl2.trans (congrArg (fun a : Array UInt32 => a.push ll) hpl1)⟩
  have hpend' : base.pending_kids.size=base.pending_labels.size := by simpa [base,restorePending] using hpend
  have hpmax' : base.pending_kids.size+2<2^64 := by simpa [base,restorePending] using hpmax
  have hmax' : base.kids.size≤65536 := hmax
  have hbal' : base.kids.size=base.labels.size := hbal
  have hpub := publish_two_exact base left right ll lr hpend' hpmax' hmax'
  have hshape := publish_pair_shape base left right ll lr tl tr hleft' hright' hbal' hmax'
  have hprefix := InitPrefix.trans (show InitPrefix p p1 from ⟨hw1,hk1,hl1,hpending1,hpl1⟩) (hprefixBase.trans (publish_pair_prefix base left right ll lr))
  refine ⟨?_,hshape,hprefix⟩
  rw [hstate]
  change projectedProduct (appendPending (appendPending base left ll) right lr) base.pending_kids.size.toUInt64 = (⟨7,2,base.kids.size.toUInt64⟩,publishPair base left right ll lr)
  simp only [projectedProduct,hpub]
  rfl
#print axioms actual_child_shape_publication

theorem actual_fresh_pair_shape (a : Ast) (written : UInt32) (depth : UInt64) (p p1 p2 : Prover) (n : Nat)
    (leftTy rightTy : UInt32) (left right : Val) (ll lr : UInt32) (tl tr : InitTree)
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=shape 7 0)
    (hd : depth<6)
    (hc : «element_count$fuel» (m := Option) (n+12) a (resolvedType a written)=some 2)
    (ht0 : «element_type$fuel» (m := Option) (n+10) a (resolvedType a written) 0=some leftTy)
    (hf0 : «fresh_typed$fuel» (m := Option) (n+10) a p leftTy (depth+1)=some (left,p1))
    (hl0 : «element_label$fuel» (m := Option) (n+8) a (resolvedType a written) 0=some ll)
    (ht1 : «element_type$fuel» (m := Option) (n+5) a (resolvedType a written) 1=some rightTy)
    (hf1 : «fresh_typed$fuel» (m := Option) (n+5) a (appendPending p1 left ll) rightTy (depth+1)=some (right,p2))
    (hl1 : «element_label$fuel» (m := Option) (n+3) a (resolvedType a written) 1=some lr)
    (hprefix1 : InitPrefix p p1) (hleft : InitShape p1 left tl)
    (hprefix2 : InitPrefix (appendPending p1 left ll) p2) (hright : InitShape p2 right tr)
    (hpend : p.pending_kids.size=p.pending_labels.size) (hpmax : p.pending_kids.size+2<2^64)
    (hbal : p2.kids.size=p2.labels.size) (hmax : p2.kids.size≤65536) :
    ∃ v out, «fresh_typed$fuel» (m := Option) (n+28) a p written depth=some (v,out) ∧
      InitShape out v (.pair ll lr tl tr) ∧ InitPrefix p out := by
  have hresult := actual_fresh_dispatch_pair a written depth p p1 p2 n leftTy rightTy left right ll lr
    ho hs hd hc ht0 hf0 (init_shape_known hleft) hl0 ht1 hf1 (init_shape_known hright) hl1
  obtain ⟨hpub,hshape,hprefix⟩ := actual_child_shape_publication p p1 p2 left right ll lr tl tr hprefix1 hleft hprefix2 hright hpend hpmax hbal hmax
  rw [hpub] at hresult
  exact ⟨_,_,hresult,hshape,hprefix⟩
#print axioms actual_fresh_pair_shape
end Vesper
