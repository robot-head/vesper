import OrdinaryInverseBranch
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Finite external ordinary metadata tree, independent of state, fuel and
-- returned value. It excludes special forms and identifies actual types
-- at each ordinal. No successful-run schedule is a premise.
inductive OrdinaryDomain (a : Ast) : UInt32 → UInt64 → Prop where
  | unsigned {written depth width} :
      OrdinaryQueries a (normalizedTy a written) depth →
      type_shape a (normalizedTy a written)=shape 1 width →
      OrdinaryDomain a written depth
  | product {written depth} :
      OrdinaryQueries a (normalizedTy a written) depth →
      leaf (type_shape a (normalizedTy a written))=false →
      (type_shape a (normalizedTy a written)).kind=7 →
      (∀ i : UInt64, i<element_count a (normalizedTy a written) →
        OrdinaryDomain a (element_type a (normalizedTy a written) i) (depth+1)) →
      OrdinaryDomain a written depth

-- Explicit final physical representability only; preserved backward
-- through the actual already-proved arena prefix.
def OrdinaryFits (p : Prover) : Prop :=
  p.wires.size≤2^64 ∧ p.kids.size<2^64

theorem ordinary_fits_prefix {p q : Prover} (h : ArenaPrefix p q) (hq : OrdinaryFits q) :
    OrdinaryFits p := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,_⟩:=h
  constructor
  · have h1:=hq.1
    rw [hw] at h1
    simp at h1
    omega
  · have h2:=hq.2
    rw [hk] at h2
    simp at h2
    omega

-- Generic actual trace conversion with a strictly smaller fuel child
-- theorem. Proof premises are the induction hypothesis for all genuine
-- child evaluations, never supplied child descriptor realization.
theorem actual_rows_to_run {a ty depth bound mark fuel i p tail j final ks ls}
    (trace : OrdinaryRowsTrace a ty depth bound mark fuel i p tail j final ks ls)
    (hb : PendingBudget p fuel)
    (hfit : OrdinaryFits final)
    (domains : ∀ k : UInt64, k<bound → OrdinaryDomain a (element_type a ty k) (depth+1))
    (childInv : ∀ n, n<fuel → ∀ written depth p v q,
      OrdinaryDomain a written depth → PendingBudget p n → OrdinaryFits q →
      «fresh_typed$fuel» (m:=Option) n a p written depth=some (v,q) → v.kind≠5 →
      ∃ schema, OrdinaryRun a written depth n p schema v q) :
    ∃ fields, OrdinaryRowsRun a ty depth bound mark fuel i p tail j final fields ks ∧
      fields.map Prod.fst=ls := by
  induction trace with
  | done => exact ⟨[],.done,rfl⟩
  | @next n i p q tail j final ks ls item hi child healthy pref cust rest ih =>
    have hcBudget : PendingBudget p (n+3) := pending_budget_weaken hb (by omega)
    have hqBudget : PendingBudget q (n+1) := by
      constructor
      · rw [PendingShape,pref.2.2.2.1,pref.2.2.2.2]
        exact hb.1
      · rw [pref.2.2.2.1]
        have hn:=hb.2
        omega
    have hnextBudget := pending_budget_push item (element_label a ty i) hqBudget
    have hpref : ArenaPrefix q final :=
      arena_prefix_trans (append_child_arena q item (element_label a ty i))
        (ordinary_rows_custody_prefix rest).2
    have hqFit:=ordinary_fits_prefix hpref hfit
    obtain ⟨schema,crun⟩:=childInv (n+3) (by omega) (element_type a ty i) (depth+1) p item q
      (domains i hi) hcBudget hqFit child healthy
    obtain ⟨fields,rrun,hlabels⟩:=ih hnextBudget hfit (fun m hm => childInv m (by omega))
    exact ⟨(element_label a ty i,schema)::fields,.next hi hcBudget crun rrun,by simp [hlabels]⟩
end Vesper
#print axioms Vesper.ordinary_fits_prefix
#print axioms Vesper.actual_rows_to_run
