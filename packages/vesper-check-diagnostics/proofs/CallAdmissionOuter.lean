import Path
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

def argumentWrites (c : CallInput) (i : UInt64) : Bool :=
  «Option::unwrap_or» c.moved[i.toNat]? true

def makePlaceCall (c : CallInput) (i bound : UInt64) (loans : Array ContractLoan)
    (steps : Array Step) (slot : UInt64) (p : Prover) : PlaceCall :=
  ⟨c, i, bound, i, loans, argumentWrites c i, steps, slot, p.loan_path.size.toUInt64⟩

theorem outer_step_exact (c : CallInput) (f : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p : Prover) (hi : i < bound) :
    outerCall c (f+10) i bound loans p =
    (match c.args[i.toNat]? with
     | Option.none => some (false,p)
     | some arg =>
       match «place_root$fuel» (m := Option) (f+6) c.ast arg.expr #[] with
       | Option.none => Option.none
       | some (root,steps) =>
         if root = none ∧ argumentWrites c i = false then
           outerCall c (f+1) (i+1) bound loans p
         else
           match «lookup$fuel» (m := Option) (f+2) c.frame.locals root with
           | Option.none => Option.none
           | some slot =>
             match c.frame.locals[slot.toNat]? with
             | Option.none => some (false,p)
             | some l =>
               pathCall (makePlaceCall c i bound loans steps slot p) f 0 steps.size.toUInt64 l.val p) := by
  simp [outerCall, «$block_call_places_1$fuel»,hi, «$block_call_places_2$fuel»,
    «$block_call_places_5$fuel», «$block_call_places_4$fuel», «$block_call_places_8$fuel»,
    «$block_call_places_9$fuel», «$block_call_places_10$fuel», «$block_call_places_11$fuel»,
    «$block_call_places_12$fuel», «$block_call_places_13$fuel», «$block_call_places_16$fuel»,
    «$block_call_places_15$fuel», «$block_call_places_57$fuel», «$block_call_places_58$fuel»,
    argumentWrites,makePlaceCall,pathCall]
  cases hs : c.args[i.toNat]? <;> simp [hs]
  rename_i arg
  cases hp : «place_root$fuel» (m := Option) (f+6) c.ast arg.expr #[] <;> simp [hp]
  rename_i pair
  obtain ⟨root,steps⟩ := pair
  by_cases hr : root = none <;> simp [hr]
  all_goals cases hw : «Option::unwrap_or» c.moved[i.toNat]? true <;> try simp [hw]
  all_goals cases hl : «lookup$fuel» (m := Option) (f+2) c.frame.locals root <;> try simp [hl]
  all_goals first | rfl | (split <;> simp_all)
  all_goals split <;> simp_all
#print axioms outer_step_exact

theorem outer_small_no_accept (c : CallInput) (f : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p after : Prover) (hi : i<bound) (hf : f<10) :
    outerCall c f i bound loans p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [outerCall, «$block_call_places_1$fuel»,hi, «$block_call_places_2$fuel»,
    «$block_call_places_5$fuel», «$block_call_places_4$fuel», «$block_call_places_8$fuel»,
    «$block_call_places_9$fuel», «$block_call_places_10$fuel», «$block_call_places_11$fuel»,
    «$block_call_places_12$fuel», «$block_call_places_13$fuel», «$block_call_places_16$fuel»,
    «$block_call_places_15$fuel», «$block_call_places_57$fuel», «$block_call_places_58$fuel»]
  all_goals split <;> simp_all
  all_goals simp [Option.bind]
  all_goals split <;> simp_all
  all_goals try split <;> simp_all
  all_goals try split <;> simp_all
  all_goals try simp [Option.bind]
  all_goals try split <;> simp_all
  all_goals try split <;> simp_all
  all_goals simp [«lookup$fuel», show (VesperDiverge.diverge : Option UInt64) = Option.none from rfl,
    show (VesperDiverge.diverge : Option (Bool × Prover)) = Option.none from rfl]
#print axioms outer_small_no_accept

-- A trace step has the exact argument and actual root/slot/projection
-- resolution evidence. The row is the compiler's actual constructed row.
inductive CallTraceStep (c : CallInput) (i bound : UInt64) :
    Array ContractLoan → Prover → Array ContractLoan → Prover → Prop
  | computed {loans p arg steps rf}
      (ha : c.args[i.toNat]? = some arg)
      (hr : «place_root$fuel» (m := Option) rf c.ast arg.expr #[] = some (none,steps))
      (hw : argumentWrites c i = false) :
      CallTraceStep c i bound loans p loans p
  | admitted {loans p q pathState arg root steps slot l current inds rf lf}
      (ha : c.args[i.toNat]?=some arg)
      (hroot : «place_root$fuel» (m := Option) rf c.ast arg.expr #[] = some (root,steps))
      (hnotSkip : ¬ (root=none ∧ argumentWrites c i=false))
      (hslot : «lookup$fuel» (m := Option) lf c.frame.locals root = some slot)
      (hl : c.frame.locals[slot.toNat]? = some l)
      (hpath : ResolvedPath steps steps.size.toUInt64 0 p l.val inds pathState current)
      (hfinal : q.loan_path=pathState.loan_path)
      (hfresh : argumentWrites c i=true →
        ∃ saved : Local, c.old[i.toNat]?=some saved ∧ saved.val=current)
      (hall : ∀ k : UInt64, k < loans.size.toUInt64 → ∃ prior : ContractLoan,
        loans[k.toNat]?=some prior ∧ PackedAllowed pathState.loan_path prior
          (resolvedLoan (makePlaceCall c i bound loans steps slot p))) :
      CallTraceStep c i bound loans p
        (loans.push (resolvedLoan (makePlaceCall c i bound loans steps slot p))) q

theorem actual_outer_step_accepts (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p after : Prover)
    (hi : i<bound) (ha : outerCall c fuel i bound loans p = some (true,after)) :
    ∃ f : Nat, ∃ nextLoans : Array ContractLoan, ∃ q : Prover,
      f<fuel ∧ CallTraceStep c i bound loans p nextLoans q ∧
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
        exact ⟨f+1,loans,p,by omega,.computed harg (hs.1 ▸ hroot) hs.2,ha⟩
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
            obtain ⟨f'',q,hf'',hq,hcont,hfresh,hall⟩ := finish_accepts pc f' current pathState after hfinish
            exact ⟨f'',loans.push (resolvedLoan pc),q,by omega,
              .admitted harg hroot hs hslot hl hp hq hfresh hall,hcont⟩
#print axioms actual_outer_step_accepts

inductive CallTrace (c : CallInput) (bound : UInt64) :
    UInt64 → Array ContractLoan → Prover → Array ContractLoan → Prover → Prop
  | done {i loans p} (h : ¬ i<bound) : CallTrace c bound i loans p loans p
  | more {i loans p nextLoans q finalLoans after} (h : i<bound)
      (step : CallTraceStep c i bound loans p nextLoans q)
      (tail : CallTrace c bound (i+1) nextLoans q finalLoans after) :
      CallTrace c bound i loans p finalLoans after

theorem actual_outer_accepts :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ i bound : UInt64,
    ∀ loans : Array ContractLoan, ∀ p after : Prover,
      outerCall c fuel i bound loans p = some (true,after) →
      ∃ finalLoans : Array ContractLoan, CallTrace c bound i loans p finalLoans after := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c i bound loans p after ha
    by_cases hi : i<bound
    · obtain ⟨f,nextLoans,q,hf,hstep,hcont⟩ :=
        actual_outer_step_accepts c fuel i bound loans p after hi ha
      obtain ⟨finalLoans,htrace⟩ := ih f hf c (i+1) bound nextLoans q after hcont
      exact ⟨finalLoans,.more hi hstep htrace⟩
    · rcases fuel with _ | ⟨_ | f⟩
      all_goals simp [outerCall, «$block_call_places_1$fuel»,hi] at ha
      subst after
      exact ⟨loans,.done hi⟩
#print axioms actual_outer_accepts

theorem actual_call_trace (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved = some (true,after)) :
    ∃ finalLoans : Array ContractLoan, CallTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} finalLoans after := by
  rcases fuel with _ | ⟨_ | f⟩
  all_goals simp [«call_places$fuel»] at ha
  exact actual_outer_accepts f c 0 c.old.size.toUInt64 #[] {p with loan_path := #[]} after ha
#print axioms actual_call_trace
end Vesper
