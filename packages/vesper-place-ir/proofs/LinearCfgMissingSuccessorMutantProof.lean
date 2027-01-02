import MutantExtract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.LinearCfg

def replayFuel : Nat := 1800
theorem changed_91 : «observe$fuel» (m := Option) replayFuel #[2,2,1,2,0,0,1,0,0,0,1,0,0,2,1,1,0,1,0,1,4,0,777] = some #[5,0,0,1,2,5,0,0] := by decide +kernel
theorem rejected_91 : «observe$fuel» (m := Option) replayFuel #[2,2,1,2,0,0,1,0,0,0,1,0,0,2,1,1,0,1,0,1,4,0,777] ≠ some #[0,0,0,1,2,0,0,0] := by rw [changed_91]; decide +kernel
#print axioms changed_91
#print axioms rejected_91
theorem changed_92 : «observe$fuel» (m := Option) replayFuel #[129,2,1,2,0,0,2,0,0,0,1,0,0,2,1,1,0,1,0,128,4,0,555,444] = some #[5,0,0,3,0,0,1,5,0,0] := by decide +kernel
theorem rejected_92 : «observe$fuel» (m := Option) replayFuel #[129,2,1,2,0,0,2,0,0,0,1,0,0,2,1,1,0,1,0,128,4,0,555,444] ≠ some #[0,0,0,3,0,0,1,0,0,0] := by rw [changed_92]; decide +kernel
#print axioms changed_92
#print axioms rejected_92
end Vesper.LinearCfg
