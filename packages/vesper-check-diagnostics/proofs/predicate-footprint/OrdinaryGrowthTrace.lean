import OrdinaryInverseComplete
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Bound depends on the original depth cap, not the emitted evaluator fuel.
-- Fuel is reused between child calls; multiplying fuel by 128 would not
-- bound all visited children. Each successful product has <=256 children.
def OrdinaryAllocBound (depth : UInt64) : Nat :=
  128 * 512^(6-depth.toNat)

def OrdinaryGrowth (p q : Prover) (cap : Nat) : Prop :=
  q.wires.size≤p.wires.size+cap ∧ q.kids.size≤p.kids.size+cap

theorem ordinary_alloc_positive (depth : UInt64) : 128≤OrdinaryAllocBound depth := by
  unfold OrdinaryAllocBound
  have h : 0 < (512:Nat)^(6-depth.toNat) := Nat.pow_pos (by decide)
  omega

theorem ordinary_alloc_step (depth : UInt64) (hd : depth<6) :
    256*OrdinaryAllocBound (depth+1)+256≤OrdinaryAllocBound depth := by
  have hd' : depth.toNat<6 := UInt64.lt_iff_toNat_lt.mp hd
  have hfit : depth.toNat+1<2^64 := by omega
  have hs : (depth+1).toNat=depth.toNat+1 := by
    simp [UInt64.toNat_add,Nat.mod_eq_of_lt hfit]
  have he : 6-depth.toNat=(6-(depth.toNat+1))+1 := by omega
  have hp := ordinary_alloc_positive (depth+1)
  unfold OrdinaryAllocBound at hp ⊢
  rw [hs] at hp
  rw [hs,he,Nat.pow_succ]
  rw [←Nat.mul_assoc]
  omega

-- Actual terminal count guard, independent of store size. It is essential
-- that the real terminal's pending mark is representable and the trace
-- accounted for each actual appended child.
theorem actual_terminal_count_guards {a ty depth bound fuel p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound p.pending_kids.size.toUInt64 fuel 0 p (tail+2) j final ks ls)
    (hb : PendingBudget p fuel) (cost : fuel=tail+2+5*ks.length)
    (v : Val) (q : Prover)
    (terminal : «$block_fresh_typed_65$fuel» (m:=Option) (tail+1) p.pending_kids.size.toUInt64 a final=some (v,q))
    (healthy : v.kind≠5) :
    0<ks.length ∧ ks.length≤256 ∧ p.pending_kids.size+ks.length<2^64 ∧
      q.wires.size=final.wires.size ∧ q.kids.size=final.kids.size+ks.length := by
  have hpre:=hb.2
  have hm : p.pending_kids.size+ks.length<2^64 := by omega
  have hs : p.pending_kids.size<2^64 := by omega
  have hk : ks.length<2^64 := by omega
  have hp : final.pending_kids.size=p.pending_kids.size+ks.length := by
    have he:=congrArg List.length (ordinary_rows_pending_order trace).1
    simpa using he
  have hwidth : final.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64=ks.length.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [hp,UInt64.toNat_sub,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hk]
    omega
  obtain ⟨hn,hw,hpool⟩:=ordinary_terminal_healthy_guards tail a final q p.pending_kids.size.toUInt64 v terminal healthy
  have pub:=product_publish final p.pending_kids.size.toUInt64 hn hw hpool
  rw [fresh_terminal_projected,pub] at terminal
  have hq:=(Prod.mk.inj (Option.some.inj terminal)).2
  have hwire : q.wires.size=final.wires.size :=
    (congrArg (fun x : Prover=>x.wires.size) hq).symm
  have hg:=congrArg (fun x : Prover=>x.kids.size) hq
  have hg' : q.kids.size=final.kids.size+ks.length := by
    have hstart : p.pending_kids.size.toUInt64.toNat=p.pending_kids.size := by
      simp [Nat.mod_eq_of_lt hs]
    simp [hstart,hp] at hg
    omega
  rw [hwidth] at hn hw
  have hpos : 0<ks.length := by by_cases hz : ks.length=0; simp [hz] at hn; omega
  have hlimit : ks.length≤256 := by
    have hh:=UInt64.le_iff_toNat_le.mp hw
    simpa [Nat.mod_eq_of_lt hk] using hh
  exact ⟨hpos,hlimit,hm,hwire,hg'⟩

-- Actual ordered child growth from the genuine trace, with the smaller
-- fuel theorem as IH. No final store/arena representability premise.
theorem actual_rows_growth {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls)
    (hb : PendingBudget p fuel)
    (domains : ∀ k : UInt64, k<bound → OrdinaryDomain a (element_type a ty k) (depth+1))
    (childGrowth : ∀ n, n<fuel → ∀ written depth p v q,
      OrdinaryDomain a written depth → PendingBudget p n →
      «fresh_typed$fuel» (m:=Option) n a p written depth=some (v,q) → v.kind≠5 →
      OrdinaryGrowth p q (OrdinaryAllocBound depth)) :
    OrdinaryGrowth p final (ks.length*OrdinaryAllocBound (depth+1)) := by
  induction trace with
  | done => simp [OrdinaryGrowth]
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
    have hchild:=childGrowth (n+3) (by omega) (element_type a ty i) (depth+1) p item q
      (domains i hi) hcb child healthy
    have htail:=ih hn (fun m hm=>childGrowth m (by omega))
    have hw:=hchild.1
    have hk:=hchild.2
    have hw2:=htail.1
    have hk2:=htail.2
    simp [appendChild] at hw2 hk2
    unfold OrdinaryGrowth
    simp [List.length_cons,Nat.add_mul]
    exact ⟨by omega,by omega⟩

end Vesper
#print axioms Vesper.ordinary_alloc_positive
#print axioms Vesper.ordinary_alloc_step
#print axioms Vesper.actual_terminal_count_guards
#print axioms Vesper.actual_rows_growth
