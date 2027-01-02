import Publish
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

def productLoop (a : Ast) (ty : UInt32) (depth : UInt64) (fuel : Nat)
    (i count mark : UInt64) (p : Prover) : Option (Val × Prover) :=
  «$block_fresh_typed_63$fuel» (m := Option) fuel i count mark ty a depth p

theorem ordinary_leaf_dispatch (a : Ast) (written : UInt32) (depth : UInt64) (p : Prover) (n : Nat) (s : Shape)
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=s)
    (ht : typed s=true) :
    «fresh_typed$fuel» (m := Option) (n+11) a p written depth = (do let (v,q) ← «fresh_val$fuel» (m := Option) n p s; pure (v,{p with ctx:=q.ctx,wires:=q.wires})) := by
  obtain ⟨hop,hen,hseq,hres,_,_⟩ := ho
  have hty : base a (resolve a written)=resolvedType a written := rfl
  have hleaf : leaf s=true := by simp [leaf,ht]
  simp only [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hty,hs,hop,bne,beq_self_eq_true,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,hen,
    «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,hseq,
    «$block_fresh_typed_24$fuel»,«$block_fresh_typed_25$fuel»,hres,«$block_fresh_typed_32$fuel»,
    «$block_fresh_typed_33$fuel»,hleaf,ite_true,«$block_fresh_typed_52$fuel»]
#print axioms ordinary_leaf_dispatch

theorem ordinary_product_dispatch (a : Ast) (written : UInt32) (depth : UInt64) (p : Prover) (n : Nat)
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=shape 7 0)
    (hd : depth<6)
    (hc : «element_count$fuel» (m := Option) n a (resolvedType a written)=some 2) :
    «fresh_typed$fuel» (m := Option) (n+16) a p written depth =
      productLoop a (resolvedType a written) depth n 0 2 p.pending_kids.size.toUInt64 p := by
  obtain ⟨hop,hen,hseq,hres,_,_⟩ := ho
  have hty : base a (resolve a written)=resolvedType a written := rfl
  have hleaf : leaf (shape 7 0)=false := by decide +kernel
  have hd' : ¬ (6:UInt64)≤depth := UInt64.not_le.mpr hd
  simp only [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hty,hs,hop,bne,beq_self_eq_true,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,hen,
    «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,hseq,«$block_fresh_typed_24$fuel»,
    «$block_fresh_typed_25$fuel»,hres,«$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
    «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,shape,
    «$block_fresh_typed_57$fuel»,hd',decide_false,«$block_fresh_typed_58$fuel»,«$block_fresh_typed_60$fuel»,
    «$block_fresh_typed_61$fuel»,hc,productLoop]
  rfl
#print axioms ordinary_product_dispatch

theorem actual_product_step (a : Ast) (ty : UInt32) (depth : UInt64) (n : Nat)
    (i count mark : UInt64) (p q : Prover) (childTy : UInt32) (child : Val) (label : UInt32)
    (hi : i<count)
    (ht : «element_type$fuel» (m := Option) (n+3) a ty i=some childTy)
    (hf : «fresh_typed$fuel» (m := Option) (n+3) a p childTy (depth+1)=some (child,q))
    (hk : child.kind≠5)
    (hl : «element_label$fuel» (m := Option) (n+1) a ty i=some label) :
    productLoop a ty depth (n+5) i count mark p =
      productLoop a ty depth n (i+1) count mark (appendPending q child label) := by
  simp [productLoop,«$block_fresh_typed_63$fuel»,hi,«$block_fresh_typed_64$fuel»,ht,hf,hk,
    «$block_fresh_typed_67$fuel»,«$block_fresh_typed_68$fuel»,hl,«$block_fresh_typed_70$fuel»,appendPending]
#print axioms actual_product_step

def projectedProduct (p : Prover) (mark : UInt64) : Val × Prover :=
  let (v,q) := make_product p mark
  (v,{p with kids:=q.kids,labels:=q.labels,pending_kids:=q.pending_kids,pending_labels:=q.pending_labels})

theorem actual_product_exit (a : Ast) (ty : UInt32) (depth : UInt64) (n : Nat)
    (i count mark : UInt64) (p : Prover) (hi : ¬ i<count) :
    productLoop a ty depth (n+2) i count mark p=some (projectedProduct p mark) := by
  simp [productLoop,«$block_fresh_typed_63$fuel»,hi,«$block_fresh_typed_65$fuel»,projectedProduct]
#print axioms actual_product_exit

theorem actual_fresh_dispatch_pair (a : Ast) (written : UInt32) (depth : UInt64) (p p1 p2 : Prover) (n : Nat)
    (leftTy rightTy : UInt32) (left right : Val) (ll lr : UInt32)
    (ho : ordinary a (resolvedType a written))
    (hs : type_shape a (resolvedType a written)=shape 7 0)
    (hd : depth<6)
    (hc : «element_count$fuel» (m := Option) (n+12) a (resolvedType a written)=some 2)
    (ht0 : «element_type$fuel» (m := Option) (n+10) a (resolvedType a written) 0=some leftTy)
    (hf0 : «fresh_typed$fuel» (m := Option) (n+10) a p leftTy (depth+1)=some (left,p1))
    (hk0 : left.kind≠5)
    (hl0 : «element_label$fuel» (m := Option) (n+8) a (resolvedType a written) 0=some ll)
    (ht1 : «element_type$fuel» (m := Option) (n+5) a (resolvedType a written) 1=some rightTy)
    (hf1 : «fresh_typed$fuel» (m := Option) (n+5) a (appendPending p1 left ll) rightTy (depth+1)=some (right,p2))
    (hk1 : right.kind≠5)
    (hl1 : «element_label$fuel» (m := Option) (n+3) a (resolvedType a written) 1=some lr) :
    «fresh_typed$fuel» (m := Option) (n+28) a p written depth =
      some (projectedProduct (appendPending p2 right lr) p.pending_kids.size.toUInt64) := by
  rw [ordinary_product_dispatch a written depth p (n+12) ho hs hd hc]
  rw [actual_product_step a (resolvedType a written) depth (n+7) 0 2 p.pending_kids.size.toUInt64
    p p1 leftTy left ll (by decide) ht0 hf0 hk0 hl0]
  rw [show (0:UInt64)+1=1 from rfl]
  rw [actual_product_step a (resolvedType a written) depth (n+2) 1 2 p.pending_kids.size.toUInt64
    (appendPending p1 left ll) p2 rightTy right lr (by decide) ht1 hf1 hk1 hl1]
  rw [show (1:UInt64)+1=2 from rfl]
  exact actual_product_exit a (resolvedType a written) depth n 2 2 p.pending_kids.size.toUInt64
    (appendPending p2 right lr) (by decide)
#print axioms actual_fresh_dispatch_pair

end Vesper
