import KernelMut6
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem mutation_changes_6 : «observe_fresh$fuel» (m := Option) replayFuel 4 0 4096 0 true false ≠ some #[7,2,0,24,24,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,2,1,8,0,1,16,8,2,101,102,1,0,1,90,1,90] := by decide +kernel
#print axioms mutation_changes_6
theorem mutation_returns_6 : («observe_fresh$fuel» (m := Option) replayFuel 4 0 4096 0 true false).isSome = true := by decide +kernel
#print axioms mutation_returns_6
end Vesper
