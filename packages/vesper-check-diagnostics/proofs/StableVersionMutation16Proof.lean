import Mutation16
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem mutated_returns : («observe_core$fuel» (m := Option) 4000 #[21,31] #[21,31] 10).isSome = true := by decide +kernel
#print axioms mutated_returns
theorem mutated_differs : «observe_core$fuel» (m := Option) 4000 #[21,31] #[21,31] 10 ≠ some #[7,2,2,3,8,3,7,2,6,7,2,6,3,9,3,3,8,3,0,8,3,8,3,31,3,8,4,32,7,2,0,21,3,8,5,22,3,9,3,31,3,8,4,32,7,2,4,21,3,8,5,22,1,3,8,90,90] := by decide +kernel
#print axioms mutated_differs
end Vesper
