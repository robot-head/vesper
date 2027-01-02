import OrdinaryInverseDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Full inverse of any healthy actual returned ordinary source call in
-- the finite metadata domain. The only state premises are the input
-- aligned pending budget and final physical representability.
theorem ordinary_run_complete (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover)
    (domain : OrdinaryDomain a written depth) (hb : PendingBudget p fuel)
    (hfit : OrdinaryFits q)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) :
    ∃ schema, OrdinaryRun a written depth fuel p schema v q := by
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
      have hf : fuel=tail+19 := by omega
      have hop' : «option_payload$fuel» (m:=Option) (tail+17) a (normalizedTy a written)=some none := by
        have hn : f+6=tail+17 := by omega
        rwa [hn] at hop
      have hres' : «result_type$fuel» (m:=Option) (tail+11) a (normalizedTy a written)=some false := by
        have hn : f=tail+11 := by omega
        rwa [hn] at hres
      have hfinal : projectedScalar p (intern {p with ctx:=ctx} t)=(v,q) := by rw [←hret]; exact hproj
      have hw := congrArg (fun row : Val × Prover=>row.2.wires.size) hfinal
      have hw' : p.wires.size+t.bits.size=q.wires.size := by
        simpa [projectedScalar,intern_exact_descriptor] using hw
      have wireFit : p.wires.size+t.bits.size≤2^64 := hw'.symm ▸ hfit.1
      have hrun := OrdinaryRun.unsigned (fuel:=tail) (ty:=normalizedTy a written) (p:=p)
        (t:=t) (ctx:=ctx) rfl hs hop' metadata.2.1 metadata.2.2.1 hres' hfresh wireFit
      refine ⟨.unsigned width.toNat,?_⟩
      rw [hf]
      obtain ⟨hv,hq⟩:=Prod.mk.inj hfinal
      rw [←hv,←hq]
      exact hrun
    | @product written depth metadata hleaf hkind domains =>
      let ty:=normalizedTy a written
      let s:=type_shape a ty
      obtain ⟨f,he,hop,hres,h32⟩:=ordinary_prefix_inverse fuel a written depth p q v metadata h
      obtain ⟨k,he2,hdepth,hloop⟩:=ordinary_product_branch_inverse f a ty s depth p q v hleaf hkind h32 healthy
      have hf : fuel=k+16 := by omega
      have hbLoop := pending_budget_weaken hb (show k≤fuel by omega)
      have hop' : «option_payload$fuel» (m:=Option) (k+14) a ty=some none := by
        have hn : f+6=k+14 := by omega
        rwa [hn] at hop
      have hres' : «result_type$fuel» (m:=Option) (k+8) a ty=some false := by
        rwa [he2] at hres
      obtain ⟨tail,j,final,ks,ls,trace,done,count,pos,limit,markFit,pool,hv,hq⟩:=
        actual_rows_success_publication hbLoop hloop healthy hfit.2
      have finalFit : OrdinaryFits final := by
        constructor
        · have hw := congrArg Prover.wires hq
          have he : q.wires=final.wires := hw
          rw [←he]
          exact hfit.1
        · omega
      obtain ⟨fields,rows,labels⟩:=actual_rows_to_run trace hbLoop finalFit domains
        (fun n hn written depth p v q dom hb hfit ret healthy=>ih n (by omega) written depth p v q dom hb hfit ret healthy)
      have hrun := OrdinaryRun.product (written:=written) (ty:=ty) (s:=s) (fuel:=k) (p:=p)
        rfl rfl hop' metadata.2.1 metadata.2.2.1 hres' hleaf hkind hdepth rows done pos limit hb.1 markFit pool
      refine ⟨.product fields,?_⟩
      rw [hf,hv,hq,←labels]
      exact hrun

theorem ordinary_actual_realization (fuel : Nat) (a : Ast) (written : UInt32) (depth : UInt64)
    (p : Prover) (v : Val) (q : Prover)
    (domain : OrdinaryDomain a written depth) (hb : PendingBudget p fuel)
    (hfit : OrdinaryFits q) (aligned : StoredAligned p)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q))
    (healthy : v.kind≠5) :
    ∃ schema, RealizesOrdinary q schema v ∧ StoredAligned q := by
  obtain ⟨schema,run⟩:=ordinary_run_complete fuel a written depth p v q domain hb hfit h healthy
  exact ⟨schema,(ordinary_run_sound run aligned).2⟩
end Vesper
#print axioms Vesper.ordinary_run_complete
#print axioms Vesper.ordinary_actual_realization
