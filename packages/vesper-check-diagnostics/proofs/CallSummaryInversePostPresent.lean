import WritebackInversePostOption
namespace Vesper
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

-- The post and callback records are abstract variables with the real
-- emitted read equations provided. In particular no local reducible
-- let aliases a large pred_of/after/assume_pred computation while the
-- kernel checks the small CFG cut. Instantiation later uses rfl on the
-- actual predicate and the actual callback result; this is not an
-- assumed successful verdict.
theorem post_small_present_none
    (c : WritebackContext) (fuel : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover)
    (post : Pred) (ok : Bool) (q : Prover)
    (postRead : pred_of c.a (after c.a pm.ty)=post)
    (present : post.state=1)
    (guard : assume_pred c.a p fr.reach post renewed c.old=(ok,q))
    (small : fuel<6) :
    writebackPost c fuel i bound slot pm steps renewed fr p=Option.none := by
  by_cases enough:3≤fuel
  · let n:=fuel-3
    have feq:fuel=n+3:=by omega
    have nsmall:n<3:=by omega
    rw [feq]
    change «$block_apply_function_202$fuel» (m:=Option) (n+3) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p=Option.none
    rw [writeback_good_post_dispatch c n i bound slot pm steps renewed fr p post postRead present]
    rcases n with _ | ⟨_ | ⟨_ | n⟩⟩
    · simp only [«$block_apply_function_208$fuel»,writeback_diverge_none]
    · rw [writeback_post_guard_calls_old c 0 i bound slot steps renewed fr p q post ok guard]
      simp only [«$block_apply_function_210$fuel»,writeback_diverge_none]
    · rw [writeback_post_guard_calls_old c 1 i bound slot steps renewed fr p q post ok guard]
      cases ok <;> simp only [«$block_apply_function_210$fuel»,«$block_apply_function_211$fuel»,«$block_apply_function_212$fuel»,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,writeback_diverge_none]
    · omega
  · have small2:fuel<3:=by omega
    rcases fuel with _ | ⟨_ | ⟨_ | n⟩⟩
    all_goals try omega
    all_goals simp only [writebackPost,«$block_apply_function_202$fuel»,«$block_apply_function_205$fuel»,
      postRead,beq_iff_eq,present,show (1:UInt64)≠2 by decide,ite_false,writeback_diverge_none]
    all_goals try rfl
#print axioms post_small_present_none

end Vesper
