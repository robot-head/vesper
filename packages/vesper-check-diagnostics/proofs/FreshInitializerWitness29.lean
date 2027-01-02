import KernelMut29
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem mutation_changes_29 : «observe_entry$fuel» (m := Option) replayFuel #[4,0,10,5,1,20,6,2,30] 4096 0 false true false ≠ some #[1,2,58,58,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,8,1,8,0,1,16,8,1,8,24,1,16,32,7,2,2,0,1,48,0,1,49,2,8,50,8,101,102,101,102,201,202,4294967295,4294967295,1,0,1,90,1,90,3,10,7,2,0,20,7,2,4,30,7,2,6,3,10,7,2,0,20,7,2,4,30,7,2,6,3,0,0] := by decide +kernel
#print axioms mutation_changes_29
theorem mutation_returns_29 : («observe_entry$fuel» (m := Option) replayFuel #[4,0,10,5,1,20,6,2,30] 4096 0 false true false).isSome = true := by decide +kernel
#print axioms mutation_returns_29
end Vesper
