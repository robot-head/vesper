import Mutation21
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem changed_21 : («observe_apply$fuel» (m := Option) replayFuel #[10,21,31,1,1,3,100,0,10,21,32,3,3,2,101,0] 0).isSome=true := by decide +kernel
#print axioms changed_21
theorem different_21 : «observe_apply$fuel» (m := Option) replayFuel #[10,21,31,1,1,3,100,0,10,21,32,3,3,2,101,0] 0 ≠ some #[5,0,0,20,0,0,0,4,0,0,0,1,2,10,7,2,4,20,7,2,10,0,0,0,12,1,8,3,31,1,8,4,32,1,8,5,31,1,8,6,32,7,2,0,21,7,2,2,22,1,8,13,31,1,8,14,32,1,8,15,31,1,8,16,32,7,2,6,21,7,2,8,22,1,1,8,90,90] := by decide +kernel
#print axioms different_21
end Vesper
