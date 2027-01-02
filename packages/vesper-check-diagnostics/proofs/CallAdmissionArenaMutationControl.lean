import Full
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem arena_mutation_changed : «observe_many$fuel» (m := Option) replayFuel #[10,2,21,31,10,2,21,32,10,2,22,31,10,2,22,32] #[true,true,true,true] 0 #[] 20 ≠ some #[1,14,0,8,0,0,0,1,1,0,1,1,4,3,8,3,3,8,3,3,8,4,3,8,4,3,8,5,3,8,5,3,8,6,3,8,6,3,10,7,2,4,20,7,2,6,30,7,2,8,10,3,8,3,31,3,8,4,32,3,8,5,31,3,8,6,32,7,2,0,21,7,2,2,22,3,8,11,21,3,8,12,22,3,8,13,4294967295,3,8,14,4294967295,1,3,8,90,90] := by decide +kernel
#print axioms arena_mutation_changed
theorem arena_mutation_still_accepts : («observe_many$fuel» (m := Option) replayFuel #[10,2,21,31,10,2,21,32,10,2,22,31,10,2,22,32] #[true,true,true,true] 0 #[] 20).map (fun rows => rows[0]?) = some (some 1) := by decide +kernel
#print axioms arena_mutation_still_accepts
end Vesper
