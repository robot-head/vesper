import KernelMut35
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem mutation_changes_35 : «observe_entry$fuel» (m := Option) replayFuel #[26,1,10,0,0,20] 4096 0 true true false ≠ some #[1,1,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,0,0,1,0,1,90,1,90,2,10,1,8,0,20,1,8,8,2,10,1,8,0,20,1,8,8,3,1,10,0,1,25,4,10,1,8,0,20,1,8,8,10,1,8,0,20,1,8,8] := by decide +kernel
#print axioms mutation_changes_35
theorem mutation_returns_35 : («observe_entry$fuel» (m := Option) replayFuel #[26,1,10,0,0,20] 4096 0 true true false).isSome = true := by decide +kernel
#print axioms mutation_returns_35
end Vesper
