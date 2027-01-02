import Invariant
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

-- Only the loan path, fuel, and decline fields are allowed to change on
-- the actual call admission path. The product and pending arenas are the
-- precise fixed source pool for every admitted row.
def productPools (p : Prover) : Array Val × Array UInt32 × Array Val × Array UInt32 :=
  (p.kids,p.labels,p.pending_kids,p.pending_labels)

def SamePools (p q : Prover) : Prop := productPools p=productPools q

theorem SamePools.trans {p q r : Prover} (h : SamePools p q) (h' : SamePools q r) :
    SamePools p r := Eq.trans h h'
#print axioms SamePools.trans

theorem SamePools.symm {p q : Prover} (h : SamePools p q) : SamePools q p := Eq.symm h
#print axioms SamePools.symm

theorem spent_pools (p : Prover) : SamePools p (spentState p) := rfl
#print axioms spent_pools

theorem push_pools (p : Prover) (index : UInt64) : SamePools p (pushOrdinal p index) := rfl
#print axioms push_pools

theorem resolved_path_pools {steps bound j p v inds q w}
    (h : ResolvedPath steps bound j p v inds q w) : SamePools p q := by
  induction h with
  | done => rfl
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    exact (push_pools p idx).trans ih
#print axioms resolved_path_pools

-- Keep the exact known ordinal path in the same immutable product pool.
-- The source label/ordinal selection stays in ResolvedPath; this relation
-- additionally states the actual kid reader from one fixed pool.
inductive OrdinalPath (base : Prover) : Val → List UInt64 → Val → Prop
  | done (v : Val) : OrdinalPath base v [] v
  | more {v index rest w}
      (known : (kid base v index).kind≠5)
      (tail : OrdinalPath base (kid base v index) rest w) :
      OrdinalPath base v (index::rest) w

theorem pool_kids_eq {p q : Prover} (h : SamePools p q) : p.kids=q.kids :=
  congrArg Prod.fst h
#print axioms pool_kids_eq

theorem pool_labels_eq {p q : Prover} (h : SamePools p q) : p.labels=q.labels :=
  congrArg (fun t => t.2.1) h
#print axioms pool_labels_eq

theorem same_pool_kid {p q : Prover} (h : SamePools p q) (v : Val) (idx : UInt64) :
    kid p v idx=kid q v idx := by
  have hk := pool_kids_eq h
  simp [kid,hk]
#print axioms same_pool_kid

theorem resolved_path_fixed_pool {steps bound j p v inds q w}
    (h : ResolvedPath steps bound j p v inds q w) (base : Prover)
    (hb : SamePools p base) : OrdinalPath base v inds w := by
  induction h with
  | done => exact .done _
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    have he := same_pool_kid hb v idx
    have hnext := (push_pools p idx).symm.trans hb
    have ht := ih hnext
    rw [he] at hk ht
    exact .more hk ht
#print axioms resolved_path_fixed_pool


theorem actual_compare_accepts_pools :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ j count i bound : UInt64,
    ∀ next : ContractLoan, ∀ loans : Array ContractLoan, ∀ p after : Prover,
    j ≤ count →
    compareCall c fuel j count i bound next loans p = some (true,after) →
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧ SamePools p q ∧
      outerCall c f (i+1) bound (loans.push next) q = some (true,after) ∧
      (∀ k : UInt64, j ≤ k → k < count → ∃ prior : ContractLoan,
        loans[k.toNat]? = some prior ∧
        (∃ sepFuel : Nat, «separate_loans$fuel» (m := Option) sepFuel p.loan_path prior next = some true)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c j count i bound next loans p after hle ha
    by_cases hj : j < count
    · have hf : 9 ≤ fuel := by
        by_cases hn : 9 ≤ fuel
        · exact hn
        · exact False.elim (compare_small_no_accept c fuel j count i bound next loans p after hj (by omega) ha)
      let f := fuel-9
      have hfeq : fuel = f+9 := by omega
      rw [hfeq,compare_step_exact c f j count i bound next loans p hj] at ha
      cases hrow : loans[j.toNat]? with
      | none => simp [hrow] at ha
      | some prior =>
        simp [hrow] at ha
        cases hs : (spend p).1 <;> simp [hs] at ha
        cases hsep : «separate_loans$fuel» (m := Option) (f+4) p.loan_path prior next with
        | none => simp [hsep] at ha
        | some ok =>
          cases ok <;> simp [hsep] at ha
          have hj' : j+1 ≤ count := by
            have hn : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hj
            have hmax := count.toNat_lt
            apply UInt64.le_iff_toNat_le.mpr
            simp
            omega
          obtain ⟨f',q,hf',hq,hpools,hcont,hall⟩ := ih f (by omega) c (j+1) count i bound next loans (spentState p) after hj' ha
          refine ⟨f',q,by omega,by simpa [spentState] using hq,(spent_pools p).trans hpools,hcont,?_⟩
          intro k hjk hkc
          by_cases heq : k=j
          · subst k
            exact ⟨prior,hrow,f+4,hsep⟩
          · have hjk' : j+1 ≤ k := by
              have hn := UInt64.le_iff_toNat_le.mp hjk
              have hn' : k.toNat ≠ j.toNat := fun h => heq (UInt64.toNat_inj.mp h)
              have hmax := k.toNat_lt
              apply UInt64.le_iff_toNat_le.mpr
              simp
              omega
            obtain ⟨l,hl,sf,hsf⟩ := hall k hjk' hkc
            exact ⟨l,hl,sf,by simpa [spentState] using hsf⟩
    · have hf : 4 ≤ fuel := by
        by_cases hn : 4 ≤ fuel
        · exact hn
        · exact False.elim (compare_exit_small_no_accept c fuel j count i bound next loans p after hj (by omega) ha)
      let f := fuel-4
      have hfeq : fuel = f+4 := by omega
      rw [hfeq,compare_exit_exact c f j count i bound next loans p hj] at ha
      refine ⟨f,p,by omega,rfl,rfl,ha,?_⟩
      intro k hjk hkc
      have h : j < count := UInt64.lt_of_le_of_lt hjk hkc
      exact False.elim (hj h)
#print axioms actual_compare_accepts_pools

theorem accepted_next_allowed_pools (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p after : Prover)
    (ha : compareCall c fuel 0 loans.size.toUInt64 i bound next loans p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧ SamePools p q ∧
      outerCall c f (i+1) bound (loans.push next) q = some (true,after) ∧
      (∀ k : UInt64, k < loans.size.toUInt64 → ∃ prior : ContractLoan,
        loans[k.toNat]? = some prior ∧ PackedAllowed p.loan_path prior next) := by
  obtain ⟨f,q,hf,hpath,hpools,hcont,hall⟩ :=
    actual_compare_accepts_pools fuel c 0 loans.size.toUInt64 i bound next loans p after (by simp) ha
  refine ⟨f,q,hf,hpath,hpools,hcont,?_⟩
  intro k hk
  obtain ⟨prior,hr,sf,hs⟩ := hall k (by simp) hk
  exact ⟨prior,hr,actual_separation_allowed sf p.loan_path prior next hs⟩
#print axioms accepted_next_allowed_pools

theorem finish_accepts_pools (c : PlaceCall) (fuel : Nat) (v : Val) (p after : Prover)
    (ha : finishCall c fuel v p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path=p.loan_path ∧ SamePools p q ∧
      outerCall c.input f (c.i+1) c.bound (c.loans.push (resolvedLoan c)) q = some (true,after) ∧
      (c.writes=true → ∃ saved : Local, c.input.old[c.arg.toNat]?=some saved ∧ saved.val=v) ∧
      (∀ k : UInt64, k < c.loans.size.toUInt64 → ∃ prior : ContractLoan,
        c.loans[k.toNat]?=some prior ∧ PackedAllowed p.loan_path prior (resolvedLoan c)) := by
  cases hw : c.writes
  · have hge : 3 ≤ fuel := by
      by_cases h : 3≤fuel
      · exact h
      · exact False.elim (finish_shared_small c fuel v p after hw (by omega) ha)
    let f := fuel-3
    have he : fuel=f+3 := by omega
    rw [he,finish_shared_exact c f v p hw] at ha
    obtain ⟨f',q,hf,hp,hpools,ho,hall⟩ := accepted_next_allowed_pools c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
    refine ⟨f',q,by omega,hp,hpools,ho,?_,hall⟩
    simp
  · have hge : 7 ≤ fuel := by
      by_cases h : 7≤fuel
      · exact h
      · exact False.elim (finish_exclusive_small c fuel v p after hw (by omega) ha)
    let f := fuel-7
    have he : fuel=f+7 := by omega
    rw [he,finish_exclusive_exact c f v p hw] at ha
    cases hs : c.input.old[c.arg.toNat]? with
    | none => simp [hs] at ha
    | some saved =>
      simp [hs] at ha
      cases hv : update_same_version saved.val.kind saved.val.width saved.val.at v.kind v.width v.at <;> simp [hv] at ha
      have hv' := (call_version_exact saved.val v).mp hv
      obtain ⟨f',q,hf,hp,hpools,ho,hall⟩ := accepted_next_allowed_pools c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
      exact ⟨f',q,by omega,hp,hpools,ho,fun _ => ⟨saved,rfl,hv'⟩,hall⟩
#print axioms finish_accepts_pools

theorem actual_outer_step_accepts_pools (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p after : Prover)
    (hi : i<bound) (ha : outerCall c fuel i bound loans p = some (true,after)) :
    ∃ f : Nat, ∃ nextLoans : Array ContractLoan, ∃ q : Prover,
      f<fuel ∧ CallTraceStep c i bound loans p nextLoans q ∧ SamePools p q ∧
      outerCall c f (i+1) bound nextLoans q = some (true,after) := by
  have hf : 10≤fuel := by
    by_cases h : 10≤fuel
    · exact h
    · exact False.elim (outer_small_no_accept c fuel i bound loans p after hi (by omega) ha)
  let f := fuel-10
  have hfeq : fuel=f+10 := by omega
  rw [hfeq,outer_step_exact c f i bound loans p hi] at ha
  cases harg : c.args[i.toNat]? with
  | none => simp [harg] at ha
  | some arg =>
    simp [harg] at ha
    cases hroot : «place_root$fuel» (m := Option) (f+6) c.ast arg.expr #[] with
    | none => simp [hroot] at ha
    | some pair =>
      obtain ⟨root,steps⟩ := pair
      simp [hroot] at ha
      by_cases hs : root=none ∧ argumentWrites c i=false
      · simp [hs] at ha
        exact ⟨f+1,loans,p,by omega,.computed harg (hs.1 ▸ hroot) hs.2,rfl,ha⟩
      · simp [hs] at ha
        cases hslot : «lookup$fuel» (m := Option) (f+2) c.frame.locals root with
        | none => simp [hslot] at ha
        | some slot =>
          simp [hslot] at ha
          cases hl : c.frame.locals[slot.toNat]? with
          | none => simp [hl] at ha
          | some l =>
            simp [hl] at ha
            let pc := makePlaceCall c i bound loans steps slot p
            obtain ⟨f',pathState,current,inds,hf',hp,hfinish⟩ :=
              actual_path_accepts f pc 0 steps.size.toUInt64 l.val p after ha
            obtain ⟨f'',q,hf'',hq,hpools,hcont,hfresh,hall⟩ := finish_accepts_pools pc f' current pathState after hfinish
            exact ⟨f'',loans.push (resolvedLoan pc),q,by omega,
              .admitted harg hroot hs hslot hl hp hq hfresh hall,(resolved_path_pools hp).trans hpools,hcont⟩
#print axioms actual_outer_step_accepts_pools


-- The stronger trace has the same actual CallTraceStep and continuation,
-- with pool preservation proved on the very same chosen witnesses.
inductive CallPoolTrace (c : CallInput) (bound : UInt64) :
    UInt64 → Array ContractLoan → Prover → Array ContractLoan → Prover → Prop
  | done {i loans p} (h : ¬ i<bound) : CallPoolTrace c bound i loans p loans p
  | more {i loans p nextLoans q finalLoans after} (h : i<bound)
      (step : CallTraceStep c i bound loans p nextLoans q)
      (same : SamePools p q)
      (tail : CallPoolTrace c bound (i+1) nextLoans q finalLoans after) :
      CallPoolTrace c bound i loans p finalLoans after

theorem actual_outer_pool_trace :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ i bound : UInt64,
    ∀ loans : Array ContractLoan, ∀ p after : Prover,
      outerCall c fuel i bound loans p = some (true,after) →
      ∃ finalLoans : Array ContractLoan, CallPoolTrace c bound i loans p finalLoans after := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c i bound loans p after ha
    by_cases hi : i<bound
    · obtain ⟨f,nextLoans,q,hf,hstep,hpools,hcont⟩ :=
        actual_outer_step_accepts_pools c fuel i bound loans p after hi ha
      obtain ⟨finalLoans,htrace⟩ := ih f hf c (i+1) bound nextLoans q after hcont
      exact ⟨finalLoans,.more hi hstep hpools htrace⟩
    · rcases fuel with _ | ⟨_ | f⟩
      all_goals simp [outerCall, «$block_call_places_1$fuel»,hi] at ha
      subst after
      exact ⟨loans,.done hi⟩
#print axioms actual_outer_pool_trace

theorem pool_trace_erase {c bound i loans p finalLoans after}
    (h : CallPoolTrace c bound i loans p finalLoans after) : CallTrace c bound i loans p finalLoans after := by
  induction h with
  | done hd => exact .done hd
  | more hi step same tail ih => exact .more hi step ih
#print axioms pool_trace_erase

theorem pool_trace_fixed {c bound i loans p finalLoans after}
    (h : CallPoolTrace c bound i loans p finalLoans after) : SamePools p after := by
  induction h with
  | done => rfl
  | more hi step same tail ih => exact same.trans ih
#print axioms pool_trace_fixed

theorem actual_call_pool_trace (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after)) :
    ∃ rows : Array ContractLoan, CallPoolTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} rows after ∧ SamePools p after := by
  rcases fuel with _ | ⟨_ | f⟩
  all_goals simp [«call_places$fuel»] at ha
  obtain ⟨rows,h⟩ := actual_outer_pool_trace f c 0 c.old.size.toUInt64 #[] {p with loan_path := #[]} after ha
  have hp := pool_trace_fixed h
  exact ⟨rows,h,by simpa [SamePools,productPools] using hp⟩
#print axioms actual_call_pool_trace

-- A strengthened origin records the exact row and the *same* resolved
-- source state in the fixed final product pool, rather than an unrelated
-- existential source state with equal-looking values.
def FinalPoolOrigin (c : CallInput) (bound : UInt64) (after : Prover) (row : ContractLoan) : Prop :=
  ∃ i : UInt64, ∃ prior : Array ContractLoan, ∃ p q : Prover,
    i<bound ∧ CallTraceStep c i bound prior p (prior.push row) q ∧
      PathExtension q after ∧ SamePools p after

def AllFinalPoolOrigins (c : CallInput) (bound : UInt64) (after : Prover)
    (loans : Array ContractLoan) : Prop :=
  ∀ j : Nat, ∀ row : ContractLoan, loans[j]?=some row → FinalPoolOrigin c bound after row

theorem trace_final_pool_origins {c bound i loans p finalLoans after}
    (h : CallPoolTrace c bound i loans p finalLoans after)
    (initial : AllFinalPoolOrigins c bound after loans) :
    AllFinalPoolOrigins c bound after finalLoans := by
  induction h with
  | done => exact initial
  | @more i loans p nextLoans q finalLoans after hi step same tail ih =>
    have hstep := step
    have hsuffix := (trace_extensions (pool_trace_erase tail)).1
    have hpools := same.trans (pool_trace_fixed tail)
    cases step with
    | computed => exact ih initial
    | @admitted q pathState arg root steps slot l current inds rf lf ha hroot hskip hslot hl hpath hfinal hfresh hall =>
      let row := resolvedLoan (makePlaceCall c i bound loans steps slot p)
      apply ih
      intro j r hread
      have hj := get_some_in_range (loans.push row) j r hread
      by_cases he : j=loans.size
      · subst j
        rw [Array.getElem?_push_size] at hread
        have heq : row=r := Option.some.inj hread
        subst r
        exact ⟨i,loans,p,q,hi,hstep,hsuffix,hpools⟩
      · have hjlt : j<loans.size := by simp at hj; omega
        rw [Array.getElem?_push_lt hjlt,← Array.getElem?_eq_getElem hjlt] at hread
        exact initial j r hread
#print axioms trace_final_pool_origins

theorem actual_call_pool_pairwise (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after))
    (hsmallPath : after.loan_path.size<2^64) :
    ∃ rows : Array ContractLoan,
      CallPoolTrace c c.old.size.toUInt64 0 #[] {p with loan_path := #[]} rows after ∧
      SamePools p after ∧ AllSpans after.loan_path rows ∧ PairwisePacked after.loan_path rows ∧
      AllFinalPoolOrigins c c.old.size.toUInt64 after rows := by
  obtain ⟨rows,htrace,hpool⟩ := actual_call_pool_trace c fuel p after ha
  have ht := pool_trace_erase htrace
  have hcount := trace_count_bound ht (by simp)
  simp at hcount
  have hb := c.old.size.toUInt64.toNat_lt
  simp at hb
  have hrows : rows.size<2^64 := by omega
  obtain ⟨hspans,hpair,_⟩ := trace_invariants ht (by simp [AllSpans]) (by simp [PairwisePacked])
    (by simp [AllOrigins]) hsmallPath hrows
  exact ⟨rows,htrace,hpool,hspans,hpair,trace_final_pool_origins htrace (by simp [AllFinalPoolOrigins])⟩
#print axioms actual_call_pool_pairwise
end Vesper
