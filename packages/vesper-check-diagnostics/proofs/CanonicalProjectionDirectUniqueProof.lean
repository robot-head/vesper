import DirectCandidate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def occupied (row : DirectRow) : Nat := if row.1 == noRoot then 0 else 1

def matchedArguments (ck : Ck) (ex : Ex) (start stop : UInt64) (i n : Nat) : List Nat :=
  (List.range' i n).filter (fun j => directArgMatch ck ex j.toUInt64 start stop)

def matchedExpressions (ck : Ck) (start stop : UInt64) (i n : Nat) : List (Nat × Nat) :=
  (List.range' i n).flatMap (fun j =>
    let ex := directEx ck j
    if directExMatch ex start stop then
      (matchedArguments ck ex start stop 0 (directArity ex)).map (fun k => (j,k))
    else [])

theorem root_model_no_sentinel (ck : Ck) (fit : ck.exs.size ≤ 4294967295) :
    fieldRootModel ck noRoot = noRoot := by
  have hfit : ck.exs.size < 2^64 := by omega
  have root : rootIndex noRoot = (4294967295 : UInt64) := rfl
  have hnot : ¬rootIndex noRoot < ck.exs.size.toUInt64 := by
    rw [UInt64.lt_iff_toNat_lt,root]
    simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hfit]
    omega
  have hb : rootInBounds ck noRoot = false := by simp [rootInBounds,hnot]
  unfold fieldRootModel
  cases ck.exs.size
  · rfl
  · simp [rootWalk,hb]

theorem direct_arg_step_count (ck : Ck) (ex : Ex) (id i start stop : UInt64) (pass : UInt8)
    (state out : DirectRow) (fit : ck.exs.size ≤ 4294967295)
    (accepted : directArgStep ck ex id i start stop pass state = some out) :
    occupied state + (if directArgMatch ck ex i start stop then 1 else 0) = occupied out := by
  let arg := actual_arg ck ex i
  by_cases hm : directArgMatch ck ex i start stop = true
  · have result : (directGuard ck ex arg state.1 pass || directSigBad ck ex i pass) = false ∧
      (arg.expr,directCallIndex id,i) = out := by simpa [directArgStep,hm,arg] using accepted
    obtain ⟨bad,eq⟩ := result
    have good : directGuard ck ex arg state.1 pass = false ∧ directSigBad ck ex i pass = false := by
      simpa using bad
    have prior := direct_guard_root_present ck ex arg state.1 pass good.1
    have argPresent : arg.expr ≠ noRoot := by
      intro h
      exact prior.2 (by rw [h,root_model_no_sentinel ck fit])
    rw [←eq]
    simp [occupied,prior.1,hm,argPresent]
  · have hf : directArgMatch ck ex i start stop = false := by
      cases h : directArgMatch ck ex i start stop
      · rfl
      · exact False.elim (hm h)
    have eq : state = out := by simpa [directArgStep,hf] using accepted
    simp [hf,eq]

theorem matched_arguments_succ (ck : Ck) (ex : Ex) (start stop : UInt64) (i n : Nat) :
    (matchedArguments ck ex start stop i (n+1)).length =
    (if directArgMatch ck ex i.toUInt64 start stop then 1 else 0) +
    (matchedArguments ck ex start stop (i+1) n).length := by
  unfold matchedArguments
  rw [List.range'_succ,List.filter_cons]
  cases h : directArgMatch ck ex i.toUInt64 start stop <;> simp [Nat.add_comm]

theorem direct_args_count (ck : Ck) (ex : Ex) (id start stop : UInt64) (pass : UInt8)
    (i n : Nat) (state out : DirectRow) (fit : ck.exs.size ≤ 4294967295)
    (accepted : directArgsFold ck ex id start stop pass i n state = some out) :
    occupied state + (matchedArguments ck ex start stop i n).length = occupied out := by
  induction n generalizing i state with
  | zero =>
    have eq : state = out := by simpa [directArgsFold] using accepted
    simp [eq,matchedArguments]
  | succ n ih =>
    cases h : directArgStep ck ex id i.toUInt64 start stop pass state with
    | none => simp [directArgsFold,h] at accepted
    | some mid =>
      have one := direct_arg_step_count ck ex id i.toUInt64 start stop pass state mid fit h
      have tail := ih (i+1) mid (by simpa [directArgsFold,h] using accepted)
      rw [matched_arguments_succ]
      omega

theorem direct_ex_count (ck : Ck) (i : Nat) (start stop : UInt64) (pass : UInt8)
    (state out : DirectRow) (fit : ck.exs.size ≤ 4294967295)
    (accepted : directExStep ck i start stop pass state = some out) :
    occupied state + (matchedExpressions ck start stop i 1).length = occupied out := by
  let ex := directEx ck i
  by_cases hm : directExMatch ex start stop = true
  · have res : directArgsFold ck ex i.toUInt64 start stop pass 0 (directArity ex) state = some out := by
      simpa [directExStep,ex,hm] using accepted
    have h := direct_args_count ck ex i.toUInt64 start stop pass 0 (directArity ex) state out fit res
    simpa [matchedExpressions,ex,hm,List.range'_succ] using h
  · have hf : directExMatch ex start stop = false := by
      cases h : directExMatch ex start stop
      · rfl
      · exact False.elim (hm h)
    have eq : state = out := by simpa [directExStep,ex,hf] using accepted
    simp [matchedExpressions,ex,hf,List.range'_succ,eq]

theorem matched_expressions_succ (ck : Ck) (start stop : UInt64) (i n : Nat) :
    (matchedExpressions ck start stop i (n+1)).length =
      (matchedExpressions ck start stop i 1).length +
      (matchedExpressions ck start stop (i+1) n).length := by
  unfold matchedExpressions
  simp [List.range'_succ]

theorem direct_calls_count (ck : Ck) (start stop : UInt64) (pass : UInt8)
    (i n : Nat) (state out : DirectRow) (fit : ck.exs.size ≤ 4294967295)
    (accepted : directCallsFold ck start stop pass i n state = some out) :
    occupied state + (matchedExpressions ck start stop i n).length = occupied out := by
  induction n generalizing i state with
  | zero =>
    have eq : state = out := by simpa [directCallsFold] using accepted
    simp [eq,matchedExpressions]
  | succ n ih =>
    cases h : directExStep ck i start stop pass state with
    | none => simp [directCallsFold,h] at accepted
    | some mid =>
      have one := direct_ex_count ck i start stop pass state mid fit h
      have tail := ih (i+1) mid (by simpa [directCallsFold,h] using accepted)
      rw [matched_expressions_succ]
      omega

theorem direct_binding_unique_match (ck : Ck) (start stop : UInt64) (pass : UInt8)
    (fit : ck.exs.size ≤ 4294967295) (row : DirectRow)
    (selected : directBinding ck start stop pass = row) (present : row.1 ≠ noRoot) :
    (matchedExpressions ck start stop 0 ck.exs.size).length = 1 := by
  cases h : directCallsFold ck start stop pass 0 ck.exs.size noDirect with
  | none =>
    have eq : row = noDirect := by simpa [directBinding,h,eq_comm] using selected
    simp [eq,noDirect] at present
  | some out =>
    have eq : out = row := by simpa [directBinding,h] using selected
    have count := direct_calls_count ck start stop pass 0 ck.exs.size noDirect out fit h
    have present' : row.1 ≠ (4294967295 : UInt32) := present
    simpa [occupied,noDirect,eq,present',noRoot] using count

theorem direct_actual_unique_match (ck : Ck) (start stop : UInt64) (pass : UInt8) (fuel : Nat)
    (fit : ck.exs.size ≤ 4294967295)
    (enough : 13*ck.exs.size+4+directCallsCost ck start stop 0 ck.exs.size+2 ≤ fuel)
    (row : DirectRow) (accepted : «direct_argument$fuel» (m := Option) fuel ck start stop pass = some row)
    (present : row.1 ≠ noRoot) :
    (matchedExpressions ck start stop 0 ck.exs.size).length = 1 ∧
    directCandidate ck start stop pass row ∧
    ∃ root names, root ≠ noRoot ∧ ResolvedFieldChain ck row.1 root names ∧ names.length < ck.exs.size := by
  have hfit : ck.exs.size < 2^64 := by omega
  rw [direct_argument_replay ck start stop pass fuel hfit enough] at accepted
  have selected := Option.some.inj accepted
  have candidate := direct_binding_candidate ck start stop pass row selected present
  exact ⟨direct_binding_unique_match ck start stop pass fit row selected present,
    candidate,direct_candidate_chain ck start stop pass row candidate⟩

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.root_model_no_sentinel
#print axioms Vesper.CanonicalProjection.direct_arg_step_count
#print axioms Vesper.CanonicalProjection.matched_arguments_succ
#print axioms Vesper.CanonicalProjection.direct_args_count
#print axioms Vesper.CanonicalProjection.direct_ex_count
#print axioms Vesper.CanonicalProjection.matched_expressions_succ
#print axioms Vesper.CanonicalProjection.direct_calls_count
#print axioms Vesper.CanonicalProjection.direct_binding_unique_match
#print axioms Vesper.CanonicalProjection.direct_actual_unique_match
