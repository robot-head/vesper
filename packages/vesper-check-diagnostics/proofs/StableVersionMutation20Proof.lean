import Mutation20
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem mutated_returns : («observe$fuel» (m := Option) 4000 #[21,31] #[21,32] true 1).isSome = true := by decide +kernel
#print axioms mutated_returns
theorem mutated_differs : «observe$fuel» (m := Option) 4000 #[21,31] #[21,32] true 1 ≠ some #[7,2,2,3,8,3,7,2,2,7,2,2,3,8,3,3,8,3,1,4,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,1,3,8,90,90,1,19,0,4,0,0,0,1,1,10,7,2,2] := by decide +kernel
#print axioms mutated_differs
end Vesper
