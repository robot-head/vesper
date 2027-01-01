import Pair
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
-- Inputs and actual emitted phase aliases. All continuations remain the
-- normal emitted definitions, not a substitute checker.
structure CallInput where
  ast : Ast
  args : Array ArgNode
  frame : Frame
  moved : Array Bool
  old : Array Local

def outerCall (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (loans : Array ContractLoan) (p : Prover) : Option (Bool × Prover) :=
  «$block_call_places_1$fuel» (m := Option) fuel i bound loans c.ast c.args c.frame c.moved c.old p

def compareCall (c : CallInput) (fuel : Nat) (j count i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p : Prover) : Option (Bool × Prover) :=
  «$block_call_places_42$fuel» (m := Option) fuel j count i bound next loans c.ast c.args c.frame c.moved c.old p

def spentState (p : Prover) : Prover :=
  { p with
    fuel := (spend p).2.fuel,
    declined := (spend p).2.declined }

theorem spent_path (p : Prover) : (spentState p).loan_path = p.loan_path := rfl
#print axioms spent_path

theorem compare_step_exact (c : CallInput) (f : Nat) (j count i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p : Prover) (hj : j < count) :
    compareCall c (f+9) j count i bound next loans p =
      (match loans[j.toNat]? with
      | Option.none => some (false,p)
      | some prior =>
        if (spend p).1 then
          match «separate_loans$fuel» (m := Option) (f+4) p.loan_path prior next with
          | Option.none => Option.none
          | some false => some (false,spentState p)
          | some true => compareCall c f (j+1) count i bound next loans (spentState p)
        else some (false,spentState p)) := by
  simp [compareCall, «$block_call_places_42$fuel», hj,
    «$block_call_places_43$fuel», «$block_call_places_46$fuel», «$block_call_places_45$fuel»,
    «$block_call_places_49$fuel», «$block_call_places_50$fuel», «$block_call_places_51$fuel»,
    «$block_call_places_53$fuel», «$block_call_places_54$fuel», «$block_call_places_56$fuel»,spentState]
  cases hrow : loans[j.toNat]? <;> simp [hrow]
  rename_i prior
  cases hs : (spend p).1 <;> simp [hs]
  cases he : «separate_loans$fuel» (m := Option) (f+4) p.loan_path prior next <;> simp [he]
  rename_i b
  cases b <;> rfl
#print axioms compare_step_exact

theorem compare_exit_exact (c : CallInput) (f : Nat) (j count i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p : Prover)
    (hj : ¬ j < count) :
    compareCall c (f+4) j count i bound next loans p =
      outerCall c f (i+1) bound (loans.push next) p := by
  simp [compareCall,outerCall, «$block_call_places_42$fuel», hj,
    «$block_call_places_44$fuel», «$block_call_places_57$fuel», «$block_call_places_58$fuel»]
#print axioms compare_exit_exact

theorem compare_small_no_accept (c : CallInput) (f : Nat) (j count i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p after : Prover)
    (hj : j < count) (hf : f < 9) :
    compareCall c f j count i bound next loans p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [compareCall, «$block_call_places_42$fuel», hj,
    «$block_call_places_43$fuel», «$block_call_places_46$fuel», «$block_call_places_45$fuel»,
    «$block_call_places_49$fuel», «$block_call_places_50$fuel», «$block_call_places_51$fuel»,
    «$block_call_places_53$fuel», «$block_call_places_54$fuel», «$block_call_places_56$fuel»]
  all_goals split <;> simp_all
  all_goals try split <;> simp_all
  all_goals try split <;> simp_all
  all_goals simp [Option.bind]
  all_goals split <;> simp_all
  all_goals try split <;> simp_all
#print axioms compare_small_no_accept

theorem compare_exit_small_no_accept (c : CallInput) (f : Nat) (j count i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p after : Prover)
    (hj : ¬ j < count) (hf : f < 4) :
    compareCall c f j count i bound next loans p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩
  all_goals try omega
  all_goals simp [compareCall, «$block_call_places_42$fuel», hj,
    «$block_call_places_44$fuel», «$block_call_places_57$fuel», «$block_call_places_58$fuel»]
#print axioms compare_exit_small_no_accept

-- The accepted actual prior scan returns the exact outer continuation,
-- not an invented rows list. Every traversed index has an actual separation.
theorem actual_compare_accepts :
    ∀ fuel : Nat, ∀ c : CallInput, ∀ j count i bound : UInt64,
    ∀ next : ContractLoan, ∀ loans : Array ContractLoan, ∀ p after : Prover,
    j ≤ count →
    compareCall c fuel j count i bound next loans p = some (true,after) →
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧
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
          obtain ⟨f',q,hf',hq,hcont,hall⟩ := ih f (by omega) c (j+1) count i bound next loans (spentState p) after hj' ha
          refine ⟨f',q,by omega,by simpa [spentState] using hq,hcont,?_⟩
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
      refine ⟨f,p,by omega,rfl,ha,?_⟩
      intro k hjk hkc
      have h : j < count := UInt64.lt_of_le_of_lt hjk hkc
      exact False.elim (hj h)
#print axioms actual_compare_accepts

-- For a scan starting at zero and the real array size, all previous rows
-- are checked. We state the accepted continuation with its actual pushed
-- row and unchanged path, plus the pairwise relation on each old row.
theorem accepted_next_allowed (c : CallInput) (fuel : Nat) (i bound : UInt64)
    (next : ContractLoan) (loans : Array ContractLoan) (p after : Prover)
    (ha : compareCall c fuel 0 loans.size.toUInt64 i bound next loans p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path = p.loan_path ∧
      outerCall c f (i+1) bound (loans.push next) q = some (true,after) ∧
      (∀ k : UInt64, k < loans.size.toUInt64 → ∃ prior : ContractLoan,
        loans[k.toNat]? = some prior ∧ PackedAllowed p.loan_path prior next) := by
  obtain ⟨f,q,hf,hpath,hcont,hall⟩ :=
    actual_compare_accepts fuel c 0 loans.size.toUInt64 i bound next loans p after (by simp) ha
  refine ⟨f,q,hf,hpath,hcont,?_⟩
  intro k hk
  obtain ⟨prior,hr,sf,hs⟩ := hall k (by simp) hk
  exact ⟨prior,hr,actual_separation_allowed sf p.loan_path prior next hs⟩
#print axioms accepted_next_allowed

end Vesper
