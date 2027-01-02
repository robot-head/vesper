import OrdinaryInverseScalar
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem actual_rows_index {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls) :
    OrdinaryRowsIndex bound i j ks := by
  induction trace with
  | done => exact ordinary_rows_index_done
  | next item hi child healthy pref cust tail ih => exact ordinary_rows_index_next hi ih

theorem actual_rows_complete_count {a ty depth bound mark fuel p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel 0 p tail j final ks ls)
    (done : ¬j<bound) : ks.length=bound.toNat := by
  have h0 : (0:UInt64)≤bound := UInt64.le_iff_toNat_le.mpr (by simp)
  obtain ⟨hj,hlen⟩ := actual_rows_index trace h0
  have he : j=bound := by
    apply UInt64.toNat_inj.mp
    have h1 := UInt64.le_iff_toNat_le.mp hj
    have h2 : ¬j.toNat<bound.toNat := fun h=>done (UInt64.lt_iff_toNat_lt.mpr h)
    omega
  simpa [he] using hlen

theorem actual_terminal_nat_guards {a ty depth bound fuel p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound p.pending_kids.size.toUInt64 fuel 0 p (tail+2) j final ks ls)
    (hb : PendingBudget p fuel)
    (cost : fuel=tail+2+5*ks.length)
    (storeFit : final.kids.size<2^64)
    (v : Val) (q : Prover)
    (terminal : «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) p.pending_kids.size.toUInt64 a final=some (v,q))
    (healthy : v.kind≠5) :
    0<ks.length ∧ ks.length≤256 ∧ p.pending_kids.size+ks.length<2^64 ∧ final.kids.size≤65536 := by
  have hpre := hb.2
  have hm : p.pending_kids.size+ks.length<2^64 := by omega
  have hs : p.pending_kids.size<2^64 := by omega
  have hk : ks.length<2^64 := by omega
  have hp : final.pending_kids.size=p.pending_kids.size+ks.length := by
    have h := congrArg List.length (ordinary_rows_pending_order trace).1
    simpa using h
  have hwidth : final.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64=ks.length.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [hp,UInt64.toNat_sub,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hk]
    omega
  obtain ⟨hn,hw,hpool⟩ := ordinary_terminal_healthy_guards tail a final q p.pending_kids.size.toUInt64 v terminal healthy
  rw [hwidth] at hn hw
  have hpos : 0<ks.length := by
    by_cases z : ks.length=0
    · simp [z] at hn
    · omega
  have hlimit := UInt64.le_iff_toNat_le.mp hw
  have hlimit' : ks.length≤256 := by simpa [Nat.mod_eq_of_lt hk] using hlimit
  have hstore := UInt64.le_iff_toNat_le.mp hpool
  have hstore' : final.kids.size≤65536 := by simpa [Nat.mod_eq_of_lt storeFit] using hstore
  exact ⟨hpos,hlimit',hm,hstore'⟩

-- Genuine run-driven loop trace/terminal inversion. Only the physical
-- store representability of the reached terminal is an external capacity
-- premise. No schema or child realization is assumed by this theorem.
theorem actual_rows_success_publication {a ty depth bound fuel p q v}
    (hb : PendingBudget p fuel)
    (h : «$block_fresh_typed_63$fuel» (m:=Option) fuel 0 bound p.pending_kids.size.toUInt64 ty a depth p=some (v,q))
    (healthy : v.kind≠5)
    (storeFit : q.kids.size<2^64) :
    ∃ tail j final ks ls,
      OrdinaryRowsTrace a ty depth bound p.pending_kids.size.toUInt64 fuel 0 p (tail+2) j final ks ls ∧
      ¬j<bound ∧ ks.length=bound.toNat ∧ 0<ks.length ∧ ks.length≤256 ∧
      p.pending_kids.size+ks.length<2^64 ∧ final.kids.size≤65536 ∧
      v=⟨7,ks.length.toUInt64,final.kids.size.toUInt64⟩ ∧
      q=publishRows (restorePending p final) ks.toArray ls.toArray := by
  obtain ⟨tail,j,final,ks,ls,trace,done,cost,terminal⟩ :=
    ordinary_actual_rows_inverse fuel a ty depth 0 bound p.pending_kids.size.toUInt64 p q v hb h healthy
  have hstoreFit : final.kids.size<2^64 := by
    rw [fresh_terminal_projected] at terminal
    have hq := (Prod.mk.inj (Option.some.inj terminal)).2
    have hn : (make_product final p.pending_kids.size.toUInt64).1.kind≠5 :=
      (show (make_product final p.pending_kids.size.toUInt64).1=v from (Prod.mk.inj (Option.some.inj terminal)).1) ▸ healthy
    obtain ⟨hn0,hw,hpool⟩ := make_product_healthy_guards final p.pending_kids.size.toUInt64 hn
    have hp := product_publish final p.pending_kids.size.toUInt64 hn0 hw hpool
    rw [hp] at hq
    have hk := congrArg (fun p : Prover => p.kids.size) hq
    simp at hk
    omega
  obtain ⟨pos,limit,markFit,pool⟩ := actual_terminal_nat_guards trace hb cost hstoreFit v q terminal healthy
  have hp := ordinary_rows_terminal_publish trace done pos limit hb.1 markFit pool
  rw [h] at hp
  obtain ⟨hv,hq⟩ := Prod.mk.inj (Option.some.inj hp)
  exact ⟨tail,j,final,ks,ls,trace,done,actual_rows_complete_count trace done,pos,limit,markFit,pool,hv,hq⟩
end Vesper
#print axioms Vesper.actual_rows_index
#print axioms Vesper.actual_rows_complete_count
#print axioms Vesper.actual_terminal_nat_guards
#print axioms Vesper.actual_rows_success_publication
