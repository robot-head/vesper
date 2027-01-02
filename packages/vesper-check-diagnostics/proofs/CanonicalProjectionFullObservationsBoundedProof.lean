import FullAdmission
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
theorem full_sound_case_7 : «full_admission_observe$fuel» (m := Option) 256 7 = some (true, 0, 0, 1, 0) := by decide
end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.full_sound_case_7
