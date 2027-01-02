import WritebackInverseResolve
namespace Vesper
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

-- Real short-fuel prefix branches. If the actual parameter or argument
-- lookup is malformed, some prefixes return unknown, not success.
theorem writeback_small_erased {c fuel i bound fr p pm ret after out}
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (he : erased c.a pm.ty=true)
    (small : fuel<9) (run : writebackLoop c fuel i bound fr p=some (ret,after,out))
    (known : ret.kind≠5) : False := by
  rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [writebackLoop,«$block_apply_function_176$fuel»,«$block_apply_function_177$fuel»,
    «$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,«$block_apply_function_183$fuel»,
    «$block_apply_function_185$fuel»,«$block_apply_function_189$fuel»,«$block_apply_function_233$fuel»,
    «$block_apply_function_234$fuel»,hi,hm,he] at run
#print axioms writeback_small_erased

theorem writeback_small_live {c fuel i bound fr p pm ret after out}
    (hi : i<bound) (hm : c.params[i.toNat]?=some pm) (he : erased c.a pm.ty=false)
    (small : fuel<11) (run : writebackLoop c fuel i bound fr p=some (ret,after,out))
    (known : ret.kind≠5) : False := by
  rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [writebackLoop,«$block_apply_function_176$fuel»,«$block_apply_function_177$fuel»,
    «$block_apply_function_180$fuel»,«$block_apply_function_179$fuel»,«$block_apply_function_184$fuel»,
    «$block_apply_function_185$fuel»,«$block_apply_function_186$fuel»,«$block_apply_function_187$fuel»,
    «$block_apply_function_188$fuel»,«$block_apply_function_189$fuel»,«$block_apply_function_190$fuel»,
    «$block_apply_function_191$fuel»,«$block_apply_function_194$fuel»,«$block_apply_function_195$fuel»,
    «$block_apply_function_233$fuel»,«$block_apply_function_234$fuel»,hi,hm,he,Option.bind] at run
  all_goals try (split at run <;> simp_all [Option.bind])
  all_goals try (split at run <;> simp_all [Option.bind])
  all_goals try (split at run <;> simp_all [Option.bind])
  all_goals try (split at run <;> simp_all [Option.bind])
  all_goals first | exact returned_unknown_impossible run known | exact known (by rw [←run.1])
#print axioms writeback_small_live

-- The full original block176 finite successful-step inverse: every
-- known-result in-range invocation yields one actual SourceNext and
-- the exact remainder invocation, including both writable modes
-- and erased/shared/sink (readonly in this *writeback* loop) skips.
theorem writeback_known_next {c fuel i bound fr p ret after out}
    (hi : i<bound)
    (run : writebackLoop c fuel i bound fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n ev next q, SourceNext c bound fuel i fr p n ev next q ∧
      writebackLoop c n (i+1) bound next q=some (ret,after,out) := by
  cases hm : c.params[i.toNat]? with
  | none =>
    have enough:3≤fuel:=by
      by_cases en:3≤fuel
      · exact en
      · have small:fuel<3:=by omega
        rcases fuel with _ | ⟨_ | ⟨_ | n⟩⟩
        all_goals try omega
        all_goals simp [writebackLoop,«$block_apply_function_176$fuel»,«$block_apply_function_177$fuel»,«$block_apply_function_181$fuel»,hi,hm] at run
    let n:=fuel-3
    have feq:fuel=n+3:=by omega
    rw [feq,writeback_no_parameter c n i bound fr p hi hm] at run
    exact False.elim (returned_unknown_impossible run known)
  | some pm =>
    cases he : erased c.a pm.ty with
    | true =>
      have enough:9≤fuel:=by
        by_cases en:9≤fuel
        · exact en
        · exact False.elim (writeback_small_erased hi hm he (by omega) run known)
      let n:=fuel-9
      have feq:fuel=n+9:=by omega
      rw [feq,writeback_erased_skip c n i bound fr p pm hi hm he] at run
      rw [feq]
      exact ⟨n,.skipped i pm.pass true,fr,p,.ghost hi hm he,run⟩
    | false =>
      have enough:11≤fuel:=by
        by_cases en:11≤fuel
        · exact en
        · exact False.elim (writeback_small_live hi hm he (by omega) run known)
      let n:=fuel-11
      have feq:fuel=n+11:=by omega
      by_cases hmode:pm.pass=1 ∨ pm.pass=3
      · cases ha : c.passed[i.toNat]? with
        | none =>
          rw [feq,actual_missing_argument c n i bound fr p pm hi hm ha he hmode] at run
          exact False.elim (returned_unknown_impossible run known)
        | some arg =>
          rw [feq,actual_write_mode c n i bound fr p pm arg hi hm ha he hmode] at run
          obtain ⟨remaining,f,recv,nextRun⟩:=writable_resolve_publication run known hi hm ha he hmode
          have total:fuel=remaining+34:=by omega
          rw [total]
          exact ⟨remaining,f.event,f.frame,f.state,.publish f,nextRun⟩
      · have h1:pm.pass≠1:=fun h=>hmode (Or.inl h)
        have h3:pm.pass≠3:=fun h=>hmode (Or.inr h)
        rw [feq,writeback_readonly_skip c n i bound fr p pm hi hm he h1 h3] at run
        rw [feq]
        exact ⟨n,.skipped i pm.pass false,fr,p,.readonly hi hm he h1 h3,run⟩
#print axioms writeback_known_next

-- No supplied SourceTrace or PublicationFacts: induction follows the
-- actual known-result execution path and extracts every source event.
-- The terminal is a real tail block178 result, not a manufactured
-- successful return. This proves event completeness, not callback
-- semantic correctness or eventual termination of source programs.
theorem actual_known_writeback_trace :
    ∀ fuel c bound i fr p ret after out,
      writebackLoop c fuel i bound fr p=some (ret,after,out) →
      ret.kind≠5 →
      ∃ events n last finalFr finalP,
        SourceTrace c bound fuel i fr p events (.tail n last finalFr finalP) ∧
        afterWriteback c n finalFr finalP=some (ret,after,out) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro c bound i fr p ret after out run known
    by_cases hi:i<bound
    · obtain ⟨n,ev,next,q,step,remainder⟩:=writeback_known_next hi run known
      have shorter: n<fuel:=(source_next_metadata step).2.1
      obtain ⟨events,tailFuel,last,finalFr,finalP,trace,tailRun⟩:=
        ih n shorter c bound (i+1) next q ret after out remainder known
      exact ⟨ev::events,tailFuel,last,finalFr,finalP,.next step trace,tailRun⟩
    · cases fuel with
      | zero => simp [writebackLoop,«$block_apply_function_176$fuel»] at run
      | succ n =>
        rw [writeback_exit c n i bound fr p hi] at run
        exact ⟨[],n,i,fr,p,.tail hi,run⟩
#print axioms actual_known_writeback_trace

theorem actual_known_writeback_complete {fuel c bound i fr p ret after out}
    (run : writebackLoop c fuel i bound fr p=some (ret,after,out))
    (known : ret.kind≠5) (start : i≤bound) :
    ∃ events n finalFr finalP,
      SourceTrace c bound fuel i fr p events (.tail n bound finalFr finalP) ∧
      afterWriteback c n finalFr finalP=some (ret,after,out) ∧
      events.length=bound.toNat-i.toNat ∧
      finalFr=events.foldl replayEventFrame fr := by
  obtain ⟨events,n,last,finalFr,finalP,trace,tailRun⟩:=actual_known_writeback_trace fuel c bound i fr p ret after out run known
  obtain ⟨same,count⟩:=source_trace_tail_complete trace start
  subst last
  exact ⟨events,n,finalFr,finalP,trace,tailRun,count,source_trace_frame trace⟩
#print axioms actual_known_writeback_complete

end Vesper
