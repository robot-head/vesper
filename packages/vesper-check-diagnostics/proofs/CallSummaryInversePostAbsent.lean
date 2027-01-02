import WritebackInversePostOption
namespace Vesper
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

theorem post_small_absent_none
    (c : WritebackContext) (fuel : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover)
    (post : Pred) (postRead : pred_of c.a (after c.a pm.ty)=post)
    (absent : post.state≠1) (notMalformed : post.state≠2)
    (small : fuel<6) :
    writebackPost c fuel i bound slot pm steps renewed fr p=Option.none := by
  rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩⟩⟩
  all_goals try omega
  all_goals simp only [writebackPost,«$block_apply_function_202$fuel»,«$block_apply_function_205$fuel»,«$block_apply_function_206$fuel»,
    «$block_apply_function_209$fuel»,«$block_apply_function_210$fuel»,«$block_apply_function_212$fuel»,
    postRead,beq_iff_eq,absent,notMalformed,ite_false,Bool.false_eq_true,writeback_diverge_none]
  all_goals try rfl
#print axioms post_small_absent_none

end Vesper
