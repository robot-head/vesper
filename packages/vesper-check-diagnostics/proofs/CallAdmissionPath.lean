import Inner
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

structure PlaceCall where
  input : CallInput
  i : UInt64
  bound : UInt64
  arg : UInt64
  loans : Array ContractLoan
  writes : Bool
  steps : Array Step
  slot : UInt64
  first : UInt64

def pathCall (c : PlaceCall) (fuel : Nat) (j count : UInt64) (v : Val) (p : Prover) : Option (Bool × Prover) :=
  «$block_call_places_19$fuel» (m := Option) fuel j count c.i c.bound c.arg c.loans c.writes c.steps c.slot v c.first
    c.input.ast c.input.args c.input.frame c.input.moved c.input.old p

def finishCall (c : PlaceCall) (fuel : Nat) (v : Val) (p : Prover) : Option (Bool × Prover) :=
  «$block_call_places_21$fuel» (m := Option) fuel c.i c.bound c.arg c.loans c.writes c.steps c.slot v c.first
    c.input.ast c.input.args c.input.frame c.input.moved c.input.old p

def pushOrdinal (p : Prover) (idx : UInt64) : Prover :=
  {p with loan_path := p.loan_path.push idx}

-- Every trace edge is a successful invocation of the actual selector and kid reader.
inductive ResolvedPath (steps : Array Step) (bound : UInt64) :
    UInt64 → Prover → Val → List UInt64 → Prover → Val → Prop
  | done {j p v} (h : ¬ j < bound) : ResolvedPath steps bound j p v [] p v
  | more {j p v step idx f rest q w} (h : j < bound)
      (hs : steps[j.toNat]? = some step)
      (hi : «kid_index$fuel» (m := Option) f p v step = some idx)
      (hk : (kid p v idx).kind ≠ 5)
      (tail : ResolvedPath steps bound (j+1) (pushOrdinal p idx) (kid p v idx) rest q w) :
      ResolvedPath steps bound j p v (idx::rest) q w

theorem resolved_path_append {steps bound j p v inds q w}
    (h : ResolvedPath steps bound j p v inds q w) :
    q.loan_path = p.loan_path ++ inds.toArray := by
  induction h with
  | done => simp
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    rw [ih]
    simp only [pushOrdinal]
    rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]
#print axioms resolved_path_append

theorem path_step_exact (c : PlaceCall) (f : Nat) (j count : UInt64) (v : Val) (p : Prover)
    (hj : j < count) :
    pathCall c (f+7) j count v p =
    (match c.steps[j.toNat]? with
    | Option.none => some (false,p)
    | some step =>
      match «kid_index$fuel» (m := Option) (f+3) p v step with
      | Option.none => Option.none
      | some idx =>
        if (kid p v idx).kind = 5 then some (false,p)
        else pathCall c f (j+1) count (kid p v idx) (pushOrdinal p idx)) := by
  simp [pathCall, «$block_call_places_19$fuel», hj, «$block_call_places_20$fuel»,
    «$block_call_places_23$fuel», «$block_call_places_22$fuel», «$block_call_places_27$fuel»,
    «$block_call_places_28$fuel», «$block_call_places_30$fuel»,pushOrdinal]
  cases hstep : c.steps[j.toNat]? <;> simp [hstep]
  rename_i step
  cases hi : «kid_index$fuel» (m := Option) (f+3) p v step <;> simp [hi]
#print axioms path_step_exact

theorem path_exit_exact (c : PlaceCall) (f : Nat) (j count : UInt64) (v : Val) (p : Prover)
    (hj : ¬ j < count) :
    pathCall c (f+1) j count v p = finishCall c f v p := by
  simp [pathCall,finishCall, «$block_call_places_19$fuel», hj]
#print axioms path_exit_exact

theorem path_small_no_accept (c : PlaceCall) (f : Nat) (j count : UInt64) (v : Val) (p after : Prover)
    (hj : j < count) (hf : f < 7) :
    pathCall c f j count v p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [pathCall, «$block_call_places_19$fuel», hj, «$block_call_places_20$fuel»,
    «$block_call_places_23$fuel», «$block_call_places_22$fuel», «$block_call_places_27$fuel»,
    «$block_call_places_28$fuel», «$block_call_places_30$fuel»]
  all_goals split <;> simp_all
  all_goals simp [Option.bind]
  all_goals split <;> simp_all
  all_goals try split <;> simp_all
#print axioms path_small_no_accept

theorem actual_path_accepts :
    ∀ fuel : Nat, ∀ c : PlaceCall, ∀ j count : UInt64, ∀ v : Val, ∀ p after : Prover,
    pathCall c fuel j count v p = some (true,after) →
      ∃ f : Nat, ∃ q : Prover, ∃ w : Val, ∃ inds : List UInt64,
        f < fuel ∧ ResolvedPath c.steps count j p v inds q w ∧
        finishCall c f w q = some (true,after) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c j count v p after ha
    by_cases hj : j < count
    · have hf : 7 ≤ fuel := by
        by_cases hn : 7 ≤ fuel
        · exact hn
        · exact False.elim (path_small_no_accept c fuel j count v p after hj (by omega) ha)
      let f := fuel-7
      have hfeq : fuel=f+7 := by omega
      rw [hfeq,path_step_exact c f j count v p hj] at ha
      cases hs : c.steps[j.toNat]? with
      | none => simp [hs] at ha
      | some step =>
        simp [hs] at ha
        cases hi : «kid_index$fuel» (m := Option) (f+3) p v step with
        | none => simp [hi] at ha
        | some idx =>
          simp [hi] at ha
          by_cases hk : (kid p v idx).kind = 5
          · simp [hk] at ha
          · simp [hk] at ha
            obtain ⟨f',q,w,inds,hf',htail,hfinish⟩ :=
              ih f (by omega) c (j+1) count (kid p v idx) (pushOrdinal p idx) after ha
            exact ⟨f',q,w,idx::inds,by omega,.more hj hs hi hk htail,hfinish⟩
    · cases fuel with
      | zero => simp [pathCall,«$block_call_places_19$fuel»] at ha
      | succ f =>
        rw [path_exit_exact c f j count v p hj] at ha
        exact ⟨f,p,v,[],by omega,.done hj,ha⟩
#print axioms actual_path_accepts

theorem call_version_exact (v w : Val) :
    update_same_version v.kind v.width v.at w.kind w.width w.at = true ↔ v=w := by
  cases v
  cases w
  simp [update_same_version]
  split <;> simp_all
  split <;> simp_all
#print axioms call_version_exact

def resolvedLoan (c : PlaceCall) : ContractLoan :=
  ⟨c.slot,c.first,c.steps.size.toUInt64,c.writes⟩

theorem finish_shared_exact (c : PlaceCall) (f : Nat) (v : Val) (p : Prover)
    (hw : c.writes = false) :
    finishCall c (f+3) v p =
    compareCall c.input f 0 c.loans.size.toUInt64 c.i c.bound (resolvedLoan c) c.loans p := by
  simp [finishCall,compareCall,resolvedLoan, «$block_call_places_21$fuel», hw,
    «$block_call_places_32$fuel»,«$block_call_places_33$fuel»]
#print axioms finish_shared_exact

theorem finish_exclusive_exact (c : PlaceCall) (f : Nat) (v : Val) (p : Prover)
    (hw : c.writes = true) :
    finishCall c (f+7) v p =
      (match c.input.old[c.arg.toNat]? with
       | Option.none => some (false,p)
       | some saved => if update_same_version saved.val.kind saved.val.width saved.val.at v.kind v.width v.at then
          compareCall c.input f 0 c.loans.size.toUInt64 c.i c.bound (resolvedLoan c) c.loans p
        else some (false,p)) := by
  simp [finishCall,compareCall,resolvedLoan, «$block_call_places_21$fuel», hw,
    «$block_call_places_31$fuel», «$block_call_places_35$fuel», «$block_call_places_34$fuel»,
    «$block_call_places_39$fuel», «$block_call_places_40$fuel», «$block_call_places_33$fuel»]
  split <;> simp_all
  split <;> simp_all
#print axioms finish_exclusive_exact

theorem finish_shared_small (c : PlaceCall) (f : Nat) (v : Val) (p after : Prover)
    (hw : c.writes=false) (hf : f<3) :
    finishCall c f v p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | f⟩⟩
  all_goals try omega
  all_goals simp [finishCall, «$block_call_places_21$fuel»,hw,«$block_call_places_32$fuel»,«$block_call_places_33$fuel»]
#print axioms finish_shared_small

theorem finish_exclusive_small (c : PlaceCall) (f : Nat) (v : Val) (p after : Prover)
    (hw : c.writes=true) (hf : f<7) :
    finishCall c f v p ≠ some (true,after) := by
  rcases f with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [finishCall, «$block_call_places_21$fuel»,hw,
    «$block_call_places_31$fuel»,«$block_call_places_35$fuel»,«$block_call_places_34$fuel»,
    «$block_call_places_39$fuel»,«$block_call_places_40$fuel»,«$block_call_places_33$fuel»]
  all_goals split <;> simp_all
  all_goals try split <;> simp_all
#print axioms finish_exclusive_small

theorem finish_accepts (c : PlaceCall) (fuel : Nat) (v : Val) (p after : Prover)
    (ha : finishCall c fuel v p = some (true,after)) :
    ∃ f : Nat, ∃ q : Prover, f < fuel ∧ q.loan_path=p.loan_path ∧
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
    obtain ⟨f',q,hf,hp,ho,hall⟩ := accepted_next_allowed c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
    refine ⟨f',q,by omega,hp,ho,?_,hall⟩
    simp [hw]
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
      obtain ⟨f',q,hf,hp,ho,hall⟩ := accepted_next_allowed c.input f c.i c.bound (resolvedLoan c) c.loans p after ha
      exact ⟨f',q,by omega,hp,ho,fun _ => ⟨saved,rfl,hv'⟩,hall⟩
#print axioms finish_accepts
theorem resolved_path_count {steps bound j p v inds q w}
    (h : ResolvedPath steps bound j p v inds q w) (hj : j ≤ bound) :
    inds.length = bound.toNat-j.toNat := by
  induction h with
  | @done j' p' v' h =>
    have he : j' = bound := UInt64.le_antisymm hj (UInt64.not_lt.mp h)
    simp [he]
  | @more j p v step idx f rest q w h hs hi hk tail ih =>
    have hn : j.toNat < bound.toNat := UInt64.lt_iff_toNat_lt.mp h
    have hnext : (j+1).toNat = j.toNat+1 := by
      have hmax := bound.toNat_lt
      simp
      omega
    have hj' : j+1 ≤ bound := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [ih hj',hnext]
    omega
#print axioms resolved_path_count
end Vesper
