import Mutation10
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem mutated_returns : («observe_many$fuel» (m := Option) 4000 #[10,2,21,31,10,2,21,31,10,2,21,32,10,2,21,31] #[false,false,true,true] 0 #[] 20).isSome = true := by decide +kernel
#print axioms mutated_returns
theorem mutated_differs : «observe_many$fuel» (m := Option) 4000 #[10,2,21,31,10,2,21,31,10,2,21,32,10,2,21,31] #[false,false,true,true] 0 #[] 20 ≠ some #[0,16,0,8,0,0,0,0,0,1,0,0,4,3,8,3,3,8,3,3,8,3,3,8,3,3,8,4,3,8,4,3,8,3,3,8,3,3,10,7,2,4,20,7,2,6,30,7,2,8,10,3,8,3,31,3,8,4,32,3,8,5,31,3,8,6,32,7,2,0,21,7,2,2,22,3,8,11,21,3,8,12,22,3,8,13,4294967295,3,8,14,4294967295,1,3,8,90,90] := by decide +kernel
#print axioms mutated_differs
end Vesper
