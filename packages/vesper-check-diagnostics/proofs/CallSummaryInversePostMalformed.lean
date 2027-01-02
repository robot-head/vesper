import WritebackInversePostOption
namespace Vesper
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

theorem post_small_malformed_result
    (c : WritebackContext) (fuel : Nat) (i bound slot : UInt64)
    (pm : ParamNode) (steps : Array Step) (renewed : Val) (fr : Frame) (p : Prover)
    (post : Pred) (postRead : pred_of c.a (after c.a pm.ty)=post)
    (malformed : post.state=2) :
    writebackPost c fuel i bound slot pm steps renewed fr p=
      (if 2≤fuel then some (unknown,p,fr) else Option.none) := by
  rcases fuel with _ | ⟨_ | n⟩
  · simp only [writebackPost,«$block_apply_function_202$fuel»,writeback_diverge_none]
    rfl
  · simp only [writebackPost,«$block_apply_function_202$fuel»,«$block_apply_function_204$fuel»,
      postRead,malformed,beq_self_eq_true,ite_true,writeback_diverge_none]
    rfl
  · have fuelEq:n+1+1=n+2:=by omega
    rw [fuelEq,if_pos (by omega)]
    exact writeback_bad_post_refuses c n i bound slot pm steps renewed fr p post postRead malformed
#print axioms post_small_malformed_result

end Vesper
