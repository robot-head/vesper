import EqCommonEncodeFull
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Original normal-emitted scalar binary prefix. Ordinary Eq skips
-- wrapping-product bookkeeping and reaches actual block26 unchanged.
theorem actual_eq_binary_prefix {ctx : Context} {a b : Term}
    (n : Nat) (kindSame : a.kind=b.kind)
    (widthSame : a.bits.size.toUInt64=b.bits.size.toUInt64)
    (widthNZ : a.bits.size.toUInt64≠0) (notBool : a.kind≠0) :
    «binary$fuel» (m:=Option) (n+17) ctx Op.TermEq a b=
      «$block_binary_26$fuel» (m:=Option) n (a.kind==2) a b ctx Op.TermEq := by
  have bnz : b.bits.size.toUInt64≠0:=by rwa [←widthSame]
  have bnb : b.kind≠0:=by rwa [←kindSame]
  simp only [bnz,bnb,show (Op.TermEq==Op.TermMul)=false by decide,show (Op.TermEq==Op.TermWrapMul)=false by decide,
    «binary$fuel»,«$block_binary_0$fuel»,kindSame,bne_iff_ne,ne_self_iff_false,ite_false,
    «$block_binary_2$fuel»,widthSame,«$block_binary_3$fuel»,Bool.false_eq_true,
    «$block_binary_5$fuel»,widthNZ,«$block_binary_6$fuel»,«$block_binary_8$fuel»,
    «$block_binary_9$fuel»,beq_iff_eq,notBool,«$block_binary_12$fuel»,«$block_binary_13$fuel»,
    «$block_binary_16$fuel»,«$block_binary_17$fuel»,«$block_binary_19$fuel»,
    «$block_binary_20$fuel»,«$block_binary_22$fuel»,«$block_binary_23$fuel»,«$block_binary_25$fuel»]
  try rfl
#print axioms actual_eq_binary_prefix

end Vesper.EqActual
