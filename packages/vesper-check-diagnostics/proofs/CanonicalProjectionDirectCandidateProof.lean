import DirectComposition
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def directCandidate (ck : Ck) (start stop : UInt64) (pass : UInt8) (row : DirectRow) : Prop :=
  ∃ id : Nat,
    id < ck.exs.size ∧
    let ex := directEx ck id
    let arg := actual_arg ck ex row.2.2
    directExMatch ex start stop = true ∧
    row.2.1 = directCallIndex id.toUInt64 ∧
    row.2.2 < rootIndex ex.n ∧
    arg.expr = row.1 ∧
    directArgMatch ck ex row.2.2 start stop = true ∧
    directGuard ck ex arg noRoot pass = false ∧
    directSigBad ck ex row.2.2 pass = false

theorem direct_guard_root_present (ck : Ck) (ex : Ex) (arg : Arg) (found : UInt32) (pass : UInt8)
    (good : directGuard ck ex arg found pass = false) :
    found = noRoot ∧ fieldRootModel ck arg.expr ≠ noRoot := by
  constructor
  · by_cases h : found = noRoot
    · exact h
    · simp [directGuard,h] at good
  · intro h
    simp [directGuard,h] at good

theorem direct_candidate_chain (ck : Ck) (start stop : UInt64) (pass : UInt8) (row : DirectRow)
    (candidate : directCandidate ck start stop pass row) :
    ∃ root names, root ≠ noRoot ∧ ResolvedFieldChain ck row.1 root names ∧
      names.length < ck.exs.size := by
  obtain ⟨id,hi,hex,hcall,harg,hplace,hspan,hguard,hsig⟩ := candidate
  have h := (direct_guard_root_present ck (directEx ck id) (actual_arg ck (directEx ck id) row.2.2)
    noRoot pass hguard).2
  rw [hplace] at h
  obtain ⟨names,chain,len⟩ := root_walk_witness ck ck.exs.size row.1 h
  exact ⟨fieldRootModel ck row.1,names,h,chain,len⟩

theorem direct_arg_step_candidate (ck : Ck) (id : Nat) (ex : Ex) (i start stop : UInt64) (pass : UInt8)
    (state out : DirectRow) (validId : id < ck.exs.size) (hex : ex = directEx ck id)
    (exMatch : directExMatch ex start stop = true) (iFit : i < rootIndex ex.n)
    (before : state.1 = noRoot ∨ directCandidate ck start stop pass state)
    (accepted : directArgStep ck ex id.toUInt64 i start stop pass state = some out) :
    out.1 = noRoot ∨ directCandidate ck start stop pass out := by
  let arg := actual_arg ck ex i
  by_cases hm : directArgMatch ck ex i start stop = true
  · have result : (directGuard ck ex arg state.1 pass || directSigBad ck ex i pass) = false ∧
      (arg.expr,directCallIndex id.toUInt64,i) = out := by
      simpa [directArgStep,hm,arg] using accepted
    obtain ⟨bad,eq⟩ := result
    have good : directGuard ck ex arg state.1 pass = false ∧ directSigBad ck ex i pass = false := by
      simpa using bad
    have prior := (direct_guard_root_present ck ex arg state.1 pass good.1).1
    apply Or.inr
    rw [←eq]
    refine ⟨id,validId,?_,rfl,?_,?_,?_,?_,?_⟩
    · simpa [hex] using exMatch
    · simpa [hex] using iFit
    · simp [arg,hex]
    · simpa [hex] using hm
    · simpa [arg,hex,prior] using good.1
    · simpa [hex] using good.2
  · have hf : directArgMatch ck ex i start stop = false := by
      cases h : directArgMatch ck ex i start stop
      · rfl
      · exact False.elim (hm h)
    have eq : state = out := by simpa [directArgStep,hf] using accepted
    simpa [←eq] using before

theorem direct_args_candidate (ck : Ck) (id : Nat) (ex : Ex) (start stop : UInt64) (pass : UInt8)
    (i n : Nat) (state out : DirectRow) (validId : id < ck.exs.size)
    (hex : ex = directEx ck id) (exMatch : directExMatch ex start stop = true)
    (bounds : i+n ≤ (rootIndex ex.n).toNat)
    (before : state.1 = noRoot ∨ directCandidate ck start stop pass state)
    (accepted : directArgsFold ck ex id.toUInt64 start stop pass i n state = some out) :
    out.1 = noRoot ∨ directCandidate ck start stop pass out := by
  induction n generalizing i state with
  | zero =>
    have eq : state = out := by simpa [directArgsFold] using accepted
    simpa [←eq] using before
  | succ n ih =>
    cases h : directArgStep ck ex id.toUInt64 i.toUInt64 start stop pass state with
    | none => simp [directArgsFold,h] at accepted
    | some mid =>
      have iFit : i.toUInt64 < rootIndex ex.n := by
        rw [UInt64.lt_iff_toNat_lt]
        have hi : i < 2^64 := by have h := (rootIndex ex.n).toNat_lt; omega
        simp [Nat.mod_eq_of_lt hi]
        omega
      have sel := direct_arg_step_candidate ck id ex i.toUInt64 start stop pass state mid validId hex exMatch iFit before h
      exact ih (i+1) mid (by omega) sel (by simpa [directArgsFold,h] using accepted)

theorem direct_ex_candidate (ck : Ck) (i : Nat) (start stop : UInt64) (pass : UInt8)
    (state out : DirectRow) (validId : i < ck.exs.size)
    (before : state.1 = noRoot ∨ directCandidate ck start stop pass state)
    (accepted : directExStep ck i start stop pass state = some out) :
    out.1 = noRoot ∨ directCandidate ck start stop pass out := by
  let ex := directEx ck i
  by_cases hm : directExMatch ex start stop = true
  · have res : directArgsFold ck ex i.toUInt64 start stop pass 0 (directArity ex) state = some out := by
      simpa [directExStep,ex,hm] using accepted
    exact direct_args_candidate ck i ex start stop pass 0 (directArity ex) state out validId rfl hm
      (by simp [directArity]) before res
  · have hf : directExMatch ex start stop = false := by
      cases h : directExMatch ex start stop
      · rfl
      · exact False.elim (hm h)
    have eq : state = out := by simpa [directExStep,ex,hf] using accepted
    simpa [←eq] using before

theorem direct_calls_candidate (ck : Ck) (start stop : UInt64) (pass : UInt8)
    (i n : Nat) (state out : DirectRow) (bounds : i+n ≤ ck.exs.size)
    (before : state.1 = noRoot ∨ directCandidate ck start stop pass state)
    (accepted : directCallsFold ck start stop pass i n state = some out) :
    out.1 = noRoot ∨ directCandidate ck start stop pass out := by
  induction n generalizing i state with
  | zero =>
    have eq : state = out := by simpa [directCallsFold] using accepted
    simpa [←eq] using before
  | succ n ih =>
    cases h : directExStep ck i start stop pass state with
    | none => simp [directCallsFold,h] at accepted
    | some mid =>
      have sel := direct_ex_candidate ck i start stop pass state mid (by omega) before h
      exact ih (i+1) mid (by omega) sel (by simpa [directCallsFold,h] using accepted)

theorem direct_binding_candidate (ck : Ck) (start stop : UInt64) (pass : UInt8) (row : DirectRow)
    (selected : directBinding ck start stop pass = row) (present : row.1 ≠ noRoot) :
    directCandidate ck start stop pass row := by
  cases h : directCallsFold ck start stop pass 0 ck.exs.size noDirect with
  | none =>
    have eq : row = noDirect := by simpa [directBinding,h,eq_comm] using selected
    simp [eq,noDirect] at present
  | some out =>
    have eq : out = row := by simpa [directBinding,h] using selected
    have sel := direct_calls_candidate ck start stop pass 0 ck.exs.size noDirect out (by simp) (Or.inl rfl) h
    rw [eq] at sel
    exact sel.resolve_left present

theorem direct_actual_binding_chain (ck : Ck) (start stop : UInt64) (pass : UInt8) (fuel : Nat)
    (fit : ck.exs.size < 2^64)
    (enough : 13*ck.exs.size+4+directCallsCost ck start stop 0 ck.exs.size+2 ≤ fuel)
    (row : DirectRow)
    (accepted : «direct_argument$fuel» (m := Option) fuel ck start stop pass = some row)
    (present : row.1 ≠ noRoot) :
    directCandidate ck start stop pass row ∧
      ∃ root names, root ≠ noRoot ∧ ResolvedFieldChain ck row.1 root names ∧ names.length < ck.exs.size := by
  rw [direct_argument_replay ck start stop pass fuel fit enough] at accepted
  have candidate := direct_binding_candidate ck start stop pass row (Option.some.inj accepted) present
  exact ⟨candidate,direct_candidate_chain ck start stop pass row candidate⟩

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.direct_guard_root_present
#print axioms Vesper.CanonicalProjection.direct_candidate_chain
#print axioms Vesper.CanonicalProjection.direct_arg_step_candidate
#print axioms Vesper.CanonicalProjection.direct_args_candidate
#print axioms Vesper.CanonicalProjection.direct_ex_candidate
#print axioms Vesper.CanonicalProjection.direct_calls_candidate
#print axioms Vesper.CanonicalProjection.direct_binding_candidate
#print axioms Vesper.CanonicalProjection.direct_actual_binding_chain
