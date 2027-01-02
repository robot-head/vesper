import Mutation4
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem mutated_returns : («observe_exchange$fuel» (m := Option) 4000 #[21,31] #[21,32] #[22,31] 0).isSome = true := by decide +kernel
#print axioms mutated_returns
theorem mutated_differs : «observe_exchange$fuel» (m := Option) 4000 #[21,31] #[21,32] #[22,31] 0 ≠ some #[7,2,4,7,2,4,7,2,4,3,8,3,3,8,4,7,2,8,7,2,12,7,2,12,3,8,3,3,8,4,3,8,5,3,8,4,3,8,3,3,8,5,1,19,0,4,0,0,0,1,14,3,8,3,31,3,8,4,32,3,8,5,31,3,8,6,32,7,2,0,21,7,2,2,22,3,8,4,31,3,8,4,32,7,2,6,21,7,2,2,22,3,8,4,31,3,8,3,32,7,2,10,21,7,2,2,22,1,3,8,90,90] := by decide +kernel
#print axioms mutated_differs
end Vesper
