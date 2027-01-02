import Mutant9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
theorem changed_9 : Vesper.«observe$fuel» (m := Option) 2400 15 = some #[1,0,1,3,1,1,100,1,2,101,102,0,2,101,103,0,2,0,0,0,1,1,0,0,3,1,1,0] := by decide +kernel
theorem rejects_original_9 : Vesper.«observe$fuel» (m := Option) 2400 15 ≠ some #[1,0,1,3,1,1,100,1,2,101,102,0,2,101,103,0,2,0,0,18446744073709551615,0] := by
  rw [changed_9]
  decide +kernel
#print axioms changed_9
#print axioms rejects_original_9
end Vesper.CanonicalProjection

