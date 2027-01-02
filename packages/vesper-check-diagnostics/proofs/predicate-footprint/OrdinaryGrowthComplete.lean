import OrdinaryGrowthTrace
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem ordinary_actual_growth (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover)
    (domain : OrdinaryDomain a written depth) (hb : PendingBudget p fuel)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) :
    OrdinaryGrowth p q (OrdinaryAllocBound depth) := by
  induction fuel using Nat.strongRecOn generalizing written depth p v q with
  | ind fuel ih =>
    cases domain with
    | @unsigned written depth width metadata hs =>
      obtain ⟨f,he,hop,hres,h32⟩:=ordinary_prefix_inverse fuel a written depth p q v metadata h
      have hleaf : leaf (shape 1 width)=true := by simp [leaf,typed,shape]
      rw [hs] at h32
      obtain ⟨k,item,p1,he2,hval,hproj⟩:=ordinary_leaf_branch_inverse f a (normalizedTy a written) (shape 1 width) depth p q v hleaf h32
      have hitem : item.kind≠5 := by
        intro bad
        apply healthy
        exact (congrArg Val.kind (congrArg Prod.fst hproj)).symm.trans bad
      obtain ⟨tail,t,ctx,hk,hfresh,hret⟩:=fresh_val_unsigned_inverse k p p1 width item hval hitem
      have hfinal : projectedScalar p (intern {p with ctx:=ctx} t)=(v,q) := by rw [←hret]; exact hproj
      have hw := congrArg (fun row : Val × Prover=>row.2.wires.size) hfinal
      have hw' : p.wires.size+t.bits.size=q.wires.size := by simpa [projectedScalar,intern_exact_descriptor] using hw
      have hr := congrArg (fun row : Val × Prover=>row.2.kids.size) hfinal
      have hk' : p.kids.size=q.kids.size := hr
      have hf := fresh_unsigned_success (tail+2) p.ctx width t ctx hfresh
      have hwidth := hf.2.2.2.1
      have hmax := hf.2.1
      have alloc := ordinary_alloc_positive depth
      unfold OrdinaryGrowth
      rw [←hw',←hk',hwidth]
      exact ⟨by omega,by omega⟩
    | @product written depth metadata hleaf hkind domains =>
      let ty:=normalizedTy a written
      let s:=type_shape a ty
      obtain ⟨f,he,hop,hres,h32⟩:=ordinary_prefix_inverse fuel a written depth p q v metadata h
      obtain ⟨k,he2,hdepth,hloop⟩:=ordinary_product_branch_inverse f a ty s depth p q v hleaf hkind h32 healthy
      have hbLoop := pending_budget_weaken hb (show k≤fuel by omega)
      obtain ⟨tail,j,final,ks,ls,trace,done,cost,terminal⟩ :=
        ordinary_actual_rows_inverse k a ty depth 0 (element_count a ty) p.pending_kids.size.toUInt64 p q v hbLoop hloop healthy
      obtain ⟨pos,limit,markFit,hw,hkid⟩:=actual_terminal_count_guards trace hbLoop cost v q terminal healthy
      have hchild:=actual_rows_growth trace hbLoop domains
        (fun n hn written depth p v q dom hb ret healthy=>ih n (by omega) written depth p v q dom hb ret healthy)
      have hc : ks.length*OrdinaryAllocBound (depth+1)≤256*OrdinaryAllocBound (depth+1) :=
        Nat.mul_le_mul_right _ limit
      have grow:=ordinary_alloc_step depth hdepth
      have hcw:=hchild.1
      have hck:=hchild.2
      unfold OrdinaryGrowth
      rw [hw,hkid]
      exact ⟨by omega,by omega⟩

-- A healthy actual returned ordinary producer over capacity-bounded input
-- now derives final representability: it is no longer an independent
-- statement about the returned arena.
theorem ordinary_actual_fits (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover)
    (domain : OrdinaryDomain a written depth) (hb : PendingBudget p fuel)
    (wireRoom : p.wires.size+OrdinaryAllocBound depth≤2^64)
    (kidRoom : p.kids.size+OrdinaryAllocBound depth<2^64)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) : OrdinaryFits q := by
  obtain ⟨hw,hk⟩:=ordinary_actual_growth fuel a written depth p v q domain hb h healthy
  exact ⟨by omega,by omega⟩

theorem ordinary_actual_realization_bounded (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover)
    (domain : OrdinaryDomain a written depth) (hb : PendingBudget p fuel)
    (wireRoom : p.wires.size+OrdinaryAllocBound depth≤2^64)
    (kidRoom : p.kids.size+OrdinaryAllocBound depth<2^64)
    (aligned : StoredAligned p)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) :
    ∃ schema, RealizesOrdinary q schema v ∧ StoredAligned q := by
  have fit:=ordinary_actual_fits fuel a written depth p v q domain hb wireRoom kidRoom h healthy
  exact ordinary_actual_realization fuel a written depth p v q domain hb fit aligned h healthy

-- This is a statement about actual initial zero arrays, not a claim that
-- the whole verify_pass literal was already extracted into Common Prover.
theorem ordinary_empty_arena_room (p : Prover) (fuel : Nat)
    (hk : p.kids=#[]) (hl : p.labels=#[]) (hw : p.wires=#[])
    (hpk : p.pending_kids=#[]) (hpl : p.pending_labels=#[])
    (fuelBound : 3*fuel<2^64) :
    StoredAligned p ∧ PendingBudget p fuel ∧
    p.wires.size+OrdinaryAllocBound 0≤2^64 ∧ p.kids.size+OrdinaryAllocBound 0<2^64 := by
  simp [StoredAligned,PendingBudget,PendingShape,hk,hl,hw,hpk,hpl,OrdinaryAllocBound,fuelBound]

end Vesper
#print axioms Vesper.ordinary_actual_growth
#print axioms Vesper.ordinary_actual_fits
#print axioms Vesper.ordinary_actual_realization_bounded
#print axioms Vesper.ordinary_empty_arena_room
