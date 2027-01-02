import AssumePredCommon
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
 theorem fit_scalar_identity (n : Nat) (p : Prover) (v : Val) (s : Shape) (h : v.kind ≠ 3) :
   «fit$fuel» (m:=Option) (n+3) p v s = some (v,p) := by
   simp only [«fit$fuel»,«$block_fit_0$fuel»,«$block_fit_1$fuel»,h,bne_iff_ne,pure]
   simp [h]
 theorem settle_scalar_identity (n : Nat) (p : Prover) (v model : Val)
   (hv : v.kind ≠ 3) (hm : model.kind ≠ 7) (hk : v.kind = model.kind) (hw : v.width = model.width) :
   «settle_like$fuel» (m:=Option) (n+10) p v model = some (v,p) := by
   have hm3 : model.kind ≠ 3 := by simpa [hk] using hv
   simp only [«settle_like$fuel»,«$block_settle_like_0$fuel»,«$block_settle_like_1$fuel»,«$block_settle_like_5$fuel»,«$block_settle_like_6$fuel»,«$block_settle_like_8$fuel»,«$block_settle_like_9$fuel»,hm,hv,hm3,bne_iff_ne,beq_iff_eq,Bool.false_eq_true,fit_scalar_identity,Bind.bind,Option.bind,«same_shape»,«$block_same_shape_0»,«$block_same_shape_1»,«$block_same_shape_3»,«shape_of»,«$block_shape_of_0»,«shape»,«$block_shape_0»,Id.run,pure,hk,hw,«$block_settle_like_11$fuel»]
   simp [hm,hv,hm3,hk,hw,fit_scalar_identity]
 theorem settled_scalar_same_term (n fuel : Nat) (p : Prover) (v model : Val)
   (hv : v.kind ≠ 3) (hm : model.kind ≠ 7) (hk : v.kind = model.kind) (hw : v.width = model.width) :
   (do let (out,q) ← «settle_like$fuel» (m:=Option) (n+10) p v model
       «term_of$fuel» (m:=Option) fuel q out) = «term_of$fuel» (m:=Option) fuel p v := by
   rw [settle_scalar_identity n p v model hv hm hk hw]
   rfl
end Vesper
#print axioms Vesper.fit_scalar_identity
#print axioms Vesper.settle_scalar_identity
#print axioms Vesper.settled_scalar_same_term
