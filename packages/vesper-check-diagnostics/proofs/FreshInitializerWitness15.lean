import KernelMut15
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def replayFuel : Nat := 4000
theorem mutation_changes_15 : «observe_fresh$fuel» (m := Option) replayFuel 0 0 4096 0 true false ≠ some #[1,8,0,8,8,2,4,6,8,10,12,14,16,0,0,1,0,1,90,1,90] := by decide +kernel
#print axioms mutation_changes_15
theorem mutation_returns_15 : («observe_fresh$fuel» (m := Option) replayFuel 0 0 4096 0 true false).isSome = true := by decide +kernel
#print axioms mutation_returns_15
end Vesper
