import Forward
namespace Vesper
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

-- Only a returned NONUNKNOWN descriptor counts as successful
-- continuation. Option.some (unknown,...) is an actual refusal.
theorem returned_unknown_impossible {ret : Val} {after : Prover} {out fr : Frame} {p : Prover}
    (run : some (unknown,p,fr)=some (ret,after,out)) (known : ret.kind≠5) : False := by
  have h:=congrArg (fun x : Val×Prover×Frame=>x.1) (Option.some.inj run)
  change unknown=ret at h
  exact known (by rw [←h]; rfl)
#print axioms returned_unknown_impossible

-- The actual holder cut consumes eleven control edges on a published
-- row. Every earlier refusal/divergence is excluded by a known return.
theorem holder_small_known_impossible {c : WritebackContext} {fuel : Nat} {i bound slot : UInt64}
    {steps : Array Step} {renewed ret : Val} {fr out : Frame} {p after : Prover}
    (small : fuel<11)
    (run : writebackHolder c fuel i bound steps slot renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) : False := by
  rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | f⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp [writebackHolder,«$block_apply_function_217$fuel»,«$block_apply_function_220$fuel»,
    «$block_apply_function_219$fuel»,«$block_apply_function_221$fuel»,«$block_apply_function_223$fuel»,
    «$block_apply_function_224$fuel»,«$block_apply_function_225$fuel»,«$block_apply_function_226$fuel»,
    «$block_apply_function_227$fuel»,«$block_apply_function_228$fuel»,«$block_apply_function_230$fuel»,
    «$block_apply_function_231$fuel»,«$block_apply_function_232$fuel»,«$block_apply_function_233$fuel»,
    «$block_apply_function_234$fuel»,writebackLoop,«$block_apply_function_176$fuel»,Option.bind] at run
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])
  all_goals (try split at run) <;> (try simp_all [Option.bind,unknown])

  all_goals first | exact returned_unknown_impossible run known | exact known (by rw [←run.1])
#print axioms holder_small_known_impossible

-- Invert the exact verified holder decision equation at sufficient
-- actual fuel. The source holder, update return, and owed bit are
-- obtained from real successful operations, then exact next frame/pool.
theorem holder_known_inverse {c : WritebackContext} {fuel : Nat} {i bound slot : UInt64}
    {steps : Array Step} {renewed ret : Val}
    {fr out : Frame} {p after : Prover}
    (mode : UInt8) (root : UInt32)
    (run : writebackHolder c fuel i bound steps slot renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n holder whole p5 owed,
      fuel=n+11 ∧ fr.locals[slot.toNat]?=some holder ∧
      «update$fuel» (m:=Option) (n+8) p holder.val steps 0 renewed=some (whole,p5) ∧
      whole.kind≠5 ∧ «post_slot$fuel» (m:=Option) (n+4) p5 slot=some owed ∧
      writebackLoop c n (i+1) bound (publishedFrame fr slot holder whole) (dirtyAfter p5 owed)=some (ret,after,out) := by
  have enough:11≤fuel:=by
    by_cases en:11≤fuel
    · exact en
    · exact False.elim (holder_small_known_impossible (by omega) run known)
  let n:=fuel-11
  have feq:fuel=n+11:=by omega
  rw [feq,actual_holder_decision c n i bound slot mode root steps renewed fr p] at run
  cases holderRead : fr.locals[slot.toNat]? with
  | none =>
    simp only [decideHolder,holderRead,resumeDecision,continueWrite] at run
    exact False.elim (returned_unknown_impossible run known)
  | some holder =>
    cases updateRead : «update$fuel» (m:=Option) (n+8) p holder.val steps 0 renewed with
    | none => simp [decideHolder,holderRead,updateRead,resumeDecision] at run
    | some pair =>
      obtain ⟨whole,p5⟩:=pair
      by_cases hw:whole.kind=5
      · simp only [decideHolder,holderRead,updateRead,hw,beq_self_eq_true,ite_true,resumeDecision,continueWrite] at run
        exact False.elim (returned_unknown_impossible run known)
      · cases owedRead : «post_slot$fuel» (m:=Option) (n+4) p5 slot with
        | none => simp [decideHolder,holderRead,updateRead,hw,owedRead,resumeDecision] at run
        | some owed =>
          refine ⟨n,holder,whole,p5,owed,feq,rfl,updateRead,hw,owedRead,?_⟩
          simpa [decideHolder,holderRead,updateRead,hw,owedRead,resumeDecision,continueWrite] using run
#print axioms holder_known_inverse

end Vesper
