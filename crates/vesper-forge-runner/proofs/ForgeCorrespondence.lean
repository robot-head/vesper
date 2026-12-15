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

-- Aggregate accounting over mathematical naturals. A rejected request
-- cannot become admissible by overflowing the machine-word total.
theorem emitted_growth (aggregate current desired cap next : UInt64) :
    policy_growth aggregate current desired cap = (true, next) ↔
      current.toNat ≤ aggregate.toNat ∧ current.toNat ≤ desired.toNat ∧
      next.toNat = aggregate.toNat - current.toNat + desired.toNat ∧
      next.toNat ≤ cap.toNat := by
  simp [policy_growth, Id.run, pure, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, «$block_policy_growth_1»,
    «$block_policy_growth_5», «$block_policy_growth_9»]
  split
  · simp; omega
  split
  · simp; omega
  have h : current ≤ aggregate := UInt64.le_iff_toNat_le.mpr (by omega)
  have bound := UInt64.toNat_lt next
  have initial := UInt64.toNat_lt aggregate
  have request := UInt64.toNat_lt desired
  simp only [UInt64.toNat_sub_of_le _ _ h]
  by_cases fits : aggregate.toNat - current.toNat + desired.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt fits, ite_eq_right (by omega)]
    simp only [Prod.mk.injEq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_add,
      UInt64.toNat_sub_of_le _ _ h, Nat.mod_eq_of_lt fits]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fits), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega)]
    simp
    omega

end Vesper.ForgeCorrespondence
