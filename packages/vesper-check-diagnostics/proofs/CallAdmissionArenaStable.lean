import Invariant
namespace VesperActualAdmission
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

-- Only the source path pool, fuel and decline can change across actual
-- admission. The value/label/pending arenas remain the entry arenas.
def ArenaEq (p q : Prover) : Prop :=
  q.kids=p.kids ∧ q.labels=p.labels ∧ q.pending_kids=p.pending_kids ∧ q.pending_labels=p.pending_labels

theorem arena_refl (p : Prover) : ArenaEq p p := ⟨rfl,rfl,rfl,rfl⟩
theorem arena_trans {p q r : Prover} (a : ArenaEq p q) (b : ArenaEq q r) : ArenaEq p r :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩
theorem spent_arena (p : Prover) : ArenaEq p (spentState p) := ⟨rfl,rfl,rfl,rfl⟩
theorem ordinal_arena (p : Prover) (idx : UInt64) : ArenaEq p (pushOrdinal p idx) := ⟨rfl,rfl,rfl,rfl⟩

theorem resolved_path_arena {steps bound j p v inds q w}
    (h : ResolvedPath steps bound j p v inds q w) : ArenaEq p q := by
  induction h with
  | done => exact arena_refl _
  | more h hs hi hk tail ih => exact arena_trans (ordinal_arena _ _) ih

#print axioms arena_refl
#print axioms arena_trans
#print axioms spent_arena
#print axioms ordinal_arena
#print axioms resolved_path_arena

theorem actual_compare_arena_accepts :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ j count i bound : UInt64,
    ∀ next : ContractLoan, ∀ loans : Array ContractLoan, ∀ p after : Prover,
    j ≤ count →
    compareCall c fuel j count i bound next loans p = some (true,after) →
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧ ArenaEq p q ∧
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
          obtain ⟨f',q,hf',hq,hstable,hcont,hall⟩ := ih f (by omega) c (j+1) count i bound next loans (spentState p) after hj' ha
          refine ⟨f',q,by omega,by simpa [spentState] using hq,arena_trans (spent_arena p) hstable,hcont,?_⟩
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
      refine ⟨f,p,by omega,rfl,arena_refl p,ha,?_⟩
      intro k hjk hkc
      have h : j < count := UInt64.lt_of_le_of_lt hjk hkc
      exact False.elim (hj h)
#print axioms actual_compare_arena_accepts

-- For a scan starting at zero and the real array size, all previous rows
-- are checked. We state the accepted continuation with its actual pushed
-- row and unchanged path, plus the pairwise relation on each old row.
theorem accepted_next_arena_allowed (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p after : Prover)
    (ha : compareCall c fuel 0 loans.size.toUInt64 i bound next loans p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧ ArenaEq p q ∧
      outerCall c f (i+1) bound (loans.push next) q = some (true,after) ∧
      (∀ k : UInt64, k < loans.size.toUInt64 → ∃ prior : ContractLoan,
        loans[k.toNat]? = some prior ∧ PackedAllowed p.loan_path prior next) := by
  obtain ⟨f,q,hf,hpath,hstable,hcont,hall⟩ :=
    actual_compare_arena_accepts fuel c 0 loans.size.toUInt64 i bound next loans p after (by simp) ha
  refine ⟨f,q,hf,hpath,hstable,hcont,?_⟩
  intro k hk
  obtain ⟨prior,hr,sf,hs⟩ := hall k (by simp) hk
  exact ⟨prior,hr,actual_separation_allowed sf p.loan_path prior next hs⟩
#print axioms accepted_next_arena_allowed


theorem finish_arena_accepts (c : PlaceCall) (fuel : Nat) (v : Val) (p after : Prover)
    (ha : finishCall c fuel v p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path=p.loan_path ∧ ArenaEq p q ∧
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
    obtain ⟨f',q,hf,hp,hstable,ho,hall⟩ := accepted_next_arena_allowed c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
    refine ⟨f',q,by omega,hp,hstable,ho,?_,hall⟩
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
      obtain ⟨f',q,hf,hp,hstable,ho,hall⟩ := accepted_next_arena_allowed c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
      exact ⟨f',q,by omega,hp,hstable,ho,fun _ => ⟨saved,rfl,hv'⟩,hall⟩
#print axioms finish_arena_accepts


theorem actual_outer_arena_step_accepts (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p after : Prover)
    (hi : i<bound) (ha : outerCall c fuel i bound loans p = some (true,after)) :
    ∃ f : Nat, ∃ nextLoans : Array ContractLoan, ∃ q : Prover,
      f<fuel ∧ CallTraceStep c i bound loans p nextLoans q ∧ ArenaEq p q ∧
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
        exact ⟨f+1,loans,p,by omega,.computed harg (hs.1 ▸ hroot) hs.2,arena_refl p,ha⟩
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
            obtain ⟨f'',q,hf'',hq,hstable,hcont,hfresh,hall⟩ := finish_arena_accepts pc f' current pathState after hfinish
            exact ⟨f'',loans.push (resolvedLoan pc),q,by omega,
              .admitted harg hroot hs hslot hl hp hq hfresh hall,arena_trans (resolved_path_arena hp) hstable,hcont⟩
#print axioms actual_outer_arena_step_accepts


-- The original emitted scan supplies the stronger trace; it does not
-- assume arena preservation in the original weaker CallTrace type.
inductive ArenaTrace (c : CallInput) (bound : UInt64) :
    UInt64 → Array ContractLoan → Prover → Array ContractLoan → Prover → Prop
  | done {i loans p} (h : ¬ i<bound) : ArenaTrace c bound i loans p loans p
  | more {i loans p nextLoans q finalLoans after} (h : i<bound)
      (step : CallTraceStep c i bound loans p nextLoans q)
      (stable : ArenaEq p q)
      (tail : ArenaTrace c bound (i+1) nextLoans q finalLoans after) :
      ArenaTrace c bound i loans p finalLoans after

theorem arena_trace_original {c bound i loans p finalLoans after}
    (trace : ArenaTrace c bound i loans p finalLoans after) :
    CallTrace c bound i loans p finalLoans after := by
  induction trace with
  | done h => exact .done h
  | more h step stable tail ih => exact .more h step ih

theorem arena_trace_stable {c bound i loans p finalLoans after}
    (trace : ArenaTrace c bound i loans p finalLoans after) : ArenaEq p after := by
  induction trace with
  | done => exact arena_refl _
  | more h step stable tail ih => exact arena_trans stable ih

theorem actual_outer_arena_accepts :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ i bound : UInt64,
    ∀ loans : Array ContractLoan, ∀ p after : Prover,
      outerCall c fuel i bound loans p = some (true,after) →
      ∃ finalLoans : Array ContractLoan, ArenaTrace c bound i loans p finalLoans after := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c i bound loans p after ha
    by_cases hi : i<bound
    · obtain ⟨f,nextLoans,q,hf,hstep,stable,hcont⟩ :=
        actual_outer_arena_step_accepts c fuel i bound loans p after hi ha
      obtain ⟨finalLoans,htrace⟩ := ih f hf c (i+1) bound nextLoans q after hcont
      exact ⟨finalLoans,.more hi hstep stable htrace⟩
    · rcases fuel with _ | ⟨_ | f⟩
      all_goals simp [outerCall, «$block_call_places_1$fuel»,hi] at ha
      subst after
      exact ⟨loans,.done hi⟩

theorem actual_call_arena_trace (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved = some (true,after)) :
    ∃ finalLoans : Array ContractLoan, ArenaTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} finalLoans after ∧ ArenaEq p after := by
  rcases fuel with _ | ⟨_ | f⟩
  all_goals simp [«call_places$fuel»] at ha
  obtain ⟨loans,trace⟩:=actual_outer_arena_accepts f c 0 c.old.size.toUInt64 #[] {p with loan_path := #[]} after ha
  exact ⟨loans,trace,arena_trans (show ArenaEq p {p with loan_path:=#[]} from ⟨rfl,rfl,rfl,rfl⟩) (arena_trace_stable trace)⟩

#print axioms arena_trace_original
#print axioms arena_trace_stable
#print axioms actual_outer_arena_accepts
#print axioms actual_call_arena_trace
end VesperActualAdmission
