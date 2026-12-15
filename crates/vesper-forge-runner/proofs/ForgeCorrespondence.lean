import ForgeExtracted
import AnvilIntegrationSafety

namespace Vesper.ForgeCorrespondence
open AnvilIntegrationSafety

-- The same ABI function is invoked for transport and execution limits.
-- This checks the extracted decision on all bits of every input word.
theorem emitted_limits (fuel memory instances clock : Bool)
    (a ac b bc c cc d dc e ec f fc g gc : UInt64) :
    request_limits fuel memory instances clock a ac b bc c cc d dc e ec f fc g gc = 0 ↔
      resourceLimits [fuel, memory, instances, clock]
        [(a.toNat, ac.toNat), (b.toNat, bc.toNat), (c.toNat, cc.toNat),
         (d.toNat, dc.toNat), (e.toNat, ec.toNat), (f.toNat, fc.toNat),
         (g.toNat, gc.toNat)] = true := by
  simp [request_limits, Id.run, pure, resourceLimits, UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals simp_all <;> omega

end Vesper.ForgeCorrespondence
