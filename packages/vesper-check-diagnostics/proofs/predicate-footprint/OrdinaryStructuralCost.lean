import OrdinaryGrowthComplete
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Ordered finite natural-number sum over actual metadata ordinals.
def ordinaryCostSum (cost : Nat → Nat × Nat) (start : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let tail:=ordinaryCostSum cost (start+1) n
    ((cost start).1+tail.1,(cost start).2+tail.2)

-- Independent finite metadata tree: each unsigned leaf charges exactly
-- its source width; every product charges its direct row count plus
-- recursively charged child allocations. Costs count physical wire
-- and kid rows, not evaluator fuel, source values or returned descriptors.
inductive OrdinaryStaticCost (a : Ast) : UInt32 → UInt64 → Nat → Nat → Prop where
  | unsigned {written depth width} :
      OrdinaryQueries a (normalizedTy a written) depth →
      type_shape a (normalizedTy a written)=shape 1 width →
      OrdinaryStaticCost a written depth width.toNat 0
  | product {written depth} (cost : Nat → Nat × Nat) :
      OrdinaryQueries a (normalizedTy a written) depth →
      leaf (type_shape a (normalizedTy a written))=false →
      (type_shape a (normalizedTy a written)).kind=7 →
      (∀ i : UInt64, i<element_count a (normalizedTy a written) →
        OrdinaryStaticCost a (element_type a (normalizedTy a written) i) (depth+1)
          (cost i.toNat).1 (cost i.toNat).2) →
      OrdinaryStaticCost a written depth
        (ordinaryCostSum cost 0 (element_count a (normalizedTy a written)).toNat).1
        ((ordinaryCostSum cost 0 (element_count a (normalizedTy a written)).toNat).2+
          (element_count a (normalizedTy a written)).toNat)

theorem ordinary_cost_domain {a written depth w k} (cost : OrdinaryStaticCost a written depth w k) :
    OrdinaryDomain a written depth := by
  induction cost with
  | unsigned h hs => exact .unsigned h hs
  | product cost h hl hk hc ih => exact .product h hl hk ih

def OrdinaryExactCost (p q : Prover) (w k : Nat) : Prop :=
  q.wires.size=p.wires.size+w ∧ q.kids.size=p.kids.size+k

-- Actual inverse trace consumes the cost row of each visited ordinal.
-- The child equation is the smaller-fuel induction hypothesis; only
-- the static metadata cost is supplied, never a returned child shape.
theorem actual_rows_exact_cost {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls)
    (hb : PendingBudget p fuel) (cost : Nat → Nat × Nat)
    (domain : ∀ k : UInt64, k<bound →
      OrdinaryStaticCost a (element_type a ty k) (depth+1) (cost k.toNat).1 (cost k.toNat).2)
    (childCost : ∀ n, n<fuel → ∀ written depth p v q w k,
      OrdinaryStaticCost a written depth w k → PendingBudget p n →
      «fresh_typed$fuel» (m:=Option) n a p written depth=some (v,q) → v.kind≠5 →
      OrdinaryExactCost p q w k) :
    OrdinaryExactCost p final (ordinaryCostSum cost i.toNat ks.length).1
      (ordinaryCostSum cost i.toNat ks.length).2 := by
  induction trace with
  | done => simp [OrdinaryExactCost,ordinaryCostSum]
  | @next n i p q tail j final ks ls item hi child healthy pref cust rest ih =>
    have hcb : PendingBudget p (n+3) := pending_budget_weaken hb (by omega)
    have hq : PendingBudget q (n+1) := by
      constructor
      · rw [PendingShape,pref.2.2.2.1,pref.2.2.2.2]
        exact hb.1
      · rw [pref.2.2.2.1]
        have hh:=hb.2
        omega
    have hn := pending_budget_push item (element_label a ty i) hq
    have hchild:=childCost (n+3) (by omega) (element_type a ty i) (depth+1) p item q
      (cost i.toNat).1 (cost i.toNat).2 (domain i hi) hcb child healthy
    have htail:=ih hn (fun m hm=>childCost m (by omega))
    have hnwrap : i.toNat+1<2^64 := by
      have h:=UInt64.lt_iff_toNat_lt.mp hi
      have hs:=UInt64.toNat_lt bound
      omega
    have hindex : (i+1).toNat=i.toNat+1 := by
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hnwrap]
    have hw:=hchild.1
    have hk:=hchild.2
    have hw2:=htail.1
    have hk2:=htail.2
    simp [appendChild,hindex] at hw2 hk2
    unfold OrdinaryExactCost
    simp only [List.length_cons,ordinaryCostSum]
    exact ⟨by omega,by omega⟩

theorem ordinary_actual_exact_cost (fuel : Nat) (a : Ast)
    (written : UInt32) (depth : UInt64) (p : Prover) (v : Val) (q : Prover)
    (w k : Nat) (domain : OrdinaryStaticCost a written depth w k)
    (hb : PendingBudget p fuel)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) : OrdinaryExactCost p q w k := by
  induction fuel using Nat.strongRecOn generalizing written depth p v q w k with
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
      unfold OrdinaryExactCost
      rw [←hw',←hk',hwidth]
      exact ⟨rfl,by simp⟩
    | @product written depth cost metadata hleaf hkind domains =>
      let ty:=normalizedTy a written
      let s:=type_shape a ty
      obtain ⟨f,he,hop,hres,h32⟩:=ordinary_prefix_inverse fuel a written depth p q v metadata h
      obtain ⟨k,he2,hdepth,hloop⟩:=ordinary_product_branch_inverse f a ty s depth p q v hleaf hkind h32 healthy
      have hbLoop := pending_budget_weaken hb (show k≤fuel by omega)
      obtain ⟨tail,j,final,ks,ls,trace,done,fuelCost,terminal⟩ :=
        ordinary_actual_rows_inverse k a ty depth 0 (element_count a ty) p.pending_kids.size.toUInt64 p q v hbLoop hloop healthy
      obtain ⟨pos,limit,markFit,hw,hkid⟩:=actual_terminal_count_guards trace hbLoop fuelCost v q terminal healthy
      have hlen:=actual_rows_complete_count trace done
      have hc:=actual_rows_exact_cost trace hbLoop cost domains
        (fun n hn written depth p v q w k dom hb ret healthy=>ih n (by omega) written depth p v q w k dom hb ret healthy)
      have hcw:=hc.1
      have hck:=hc.2
      simp only [UInt64.toNat_zero,hlen] at hcw hck
      unfold OrdinaryExactCost
      rw [hw,hkid,hlen,hcw,hck]
      exact ⟨rfl,by simp [ty,Nat.add_assoc]⟩

theorem ordinary_cost_fits (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover) (w k : Nat)
    (cost : OrdinaryStaticCost a written depth w k) (hb : PendingBudget p fuel)
    (wireRoom : p.wires.size+w≤2^64) (kidRoom : p.kids.size+k<2^64)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) : OrdinaryFits q := by
  obtain ⟨hw,hk⟩:=ordinary_actual_exact_cost fuel a written depth p v q w k cost hb h healthy
  exact ⟨by omega,by omega⟩

-- Every finite OrdinaryDomain witness yields static costs, not a
-- premise independent of its actual child domains. Choice selects
-- only natural cost pairs from those finite source metadata proofs.
theorem ordinary_domain_cost {a written depth}
    (domain : OrdinaryDomain a written depth) :
    ∃ w k, OrdinaryStaticCost a written depth w k := by
  induction domain with
  | @unsigned written depth width h hs =>
    exact ⟨width.toNat,0,.unsigned h hs⟩
  | @product written depth h hl hk domains ih =>
    let ty:=normalizedTy a written
    let bound:=element_count a ty
    have pair : ∀ i : UInt64, i<bound →
        ∃ c : Nat×Nat, OrdinaryStaticCost a (element_type a ty i) (depth+1) c.1 c.2 := by
      intro i hi
      obtain ⟨w,k,hc⟩:=ih i hi
      exact ⟨(w,k),hc⟩
    classical
    let cost : Nat→Nat×Nat := fun n =>
      if hn : n.toUInt64<bound then Classical.choose (pair n.toUInt64 hn) else (0,0)
    have pc : ∀ i : UInt64, i<bound →
      OrdinaryStaticCost a (element_type a ty i) (depth+1) (cost i.toNat).1 (cost i.toNat).2 := by
      intro i hi
      have he : i.toNat.toUInt64=i := by
        apply UInt64.toNat_inj.mp
        simp
      simp only [cost,he,dite_eq_left hi]
      exact Classical.choose_spec (pair i hi)
    exact ⟨_,_,.product cost h hl hk pc⟩

-- Actual label growth matches direct child rows, from actual alignment,
-- not a separate unverified assumption about labels.
theorem ordinary_cost_label_rows (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover) (w k : Nat)
    (cost : OrdinaryStaticCost a written depth w k) (hb : PendingBudget p fuel)
    (wireRoom : p.wires.size+w≤2^64) (kidRoom : p.kids.size+k<2^64)
    (aligned : StoredAligned p)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) : q.labels.size=p.labels.size+k := by
  have grow:=ordinary_actual_exact_cost fuel a written depth p v q w k cost hb h healthy
  have fit:=ordinary_cost_fits fuel a written depth p v q w k cost hb wireRoom kidRoom h healthy
  obtain ⟨schema,real,al⟩:=ordinary_actual_realization fuel a written depth p v q (ordinary_cost_domain cost) hb fit aligned h healthy
  unfold StoredAligned at aligned al
  have hk:=grow.2
  omega

end Vesper
#print axioms Vesper.ordinary_cost_domain
#print axioms Vesper.actual_rows_exact_cost
#print axioms Vesper.ordinary_actual_exact_cost
#print axioms Vesper.ordinary_cost_fits
#print axioms Vesper.ordinary_domain_cost
#print axioms Vesper.ordinary_cost_label_rows
