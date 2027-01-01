import Mutation18
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem mutation_18_changed : «observe_apply$fuel» (m := Option) replayFuel #[10,21,31,3,3,2,100,0] 2 ≠ some #[4,0,0,20,0,1,1,1,999,2,10,7,2,14,20,7,2,10,0,1,100,5,0,0,2,2,3,16,1,8,3,31,1,8,4,32,1,8,5,31,1,8,6,32,7,2,0,21,7,2,2,22,1,8,13,31,1,8,14,32,1,8,15,31,1,8,16,32,7,2,6,21,7,2,8,22,1,8,100,31,1,8,4,32,7,2,12,21,7,2,2,22,1,1,8,90,90] := by decide +kernel
#print axioms mutation_18_changed
theorem mutation_18_returned : («observe_apply$fuel» (m := Option) replayFuel #[10,21,31,3,3,2,100,0] 2).isSome=true := by decide +kernel
#print axioms mutation_18_returned
end Vesper
