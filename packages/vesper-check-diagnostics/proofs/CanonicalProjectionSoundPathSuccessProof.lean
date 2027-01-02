import ReadPath
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

theorem admission_path_loop_success (p : Projections) (d : ProjPath)
    (i bound : UInt64) (arr out : Array UInt32) (f : Nat)
    (h : «$block_declared_path_1$fuel» (m := Option) f i bound d arr p = some out) :
    out = appendSymbols p d i.toNat (bound.toNat-i.toNat) arr := by
  induction f using Nat.strongRecOn generalizing i arr out with
  | ind f ih =>
    cases f with
    | zero => simp [«$block_declared_path_1$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_declared_path_1$fuel»] at h
      by_cases lt : i < bound
      · simp only [lt,decide_true,ite_true] at h
        cases f with
        | zero => simp [«$block_declared_path_2$fuel»,VesperDiverge.diverge] at h
        | succ f =>
          rw [«$block_declared_path_2$fuel»] at h
          cases f with
          | zero => simp [«$block_declared_path_4$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [«$block_declared_path_4$fuel»] at h
            change «$block_declared_path_1$fuel» (m := Option) f (i+1) bound d
              (arr.push (u32_at p.syms (d.at+i))) p = some out at h
            have lt' := UInt64.lt_iff_toNat_lt.mp lt
            have step : (i+1).toNat = i.toNat+1 := by
              simp [UInt64.toNat_add, Nat.mod_eq_of_lt (show i.toNat+1 < 2^64 by
                have := bound.toNat_lt; omega)]
            have cnt : bound.toNat-i.toNat = (bound.toNat-(i+1).toNat)+1 := by omega
            have r := ih f (by omega) (i+1) (arr.push (u32_at p.syms (d.at+i))) out h
            rw [cnt,appendSymbols,← step]
            simpa using r
      · simp only [lt,decide_false] at h
        have cnt : bound.toNat-i.toNat = 0 := by
          have hn : ¬ i.toNat < bound.toNat := fun t => lt (UInt64.lt_iff_toNat_lt.mpr t)
          omega
        cases f <;> simp [«$block_declared_path_3$fuel»,VesperDiverge.diverge] at h
        simpa [cnt,appendSymbols] using h.symm

theorem admission_path_success (p : Projections) (pi k : UInt64) (out : Array UInt32) (f : Nat)
    (h : «declared_path$fuel» (m := Option) f p pi k = some out) :
    out = appendSymbols p (path_at p pi k) 0 (path_at p pi k).len.toNat #[] := by
  cases f with
  | zero => simp [«declared_path$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«declared_path$fuel»,«$block_declared_path_0$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«declared_path$fuel»,«$block_declared_path_0$fuel»] at h
      change «$block_declared_path_1$fuel» (m := Option) f 0 (path_at p pi k).len
        (path_at p pi k) #[] p = some out at h
      simpa using admission_path_loop_success p (path_at p pi k) 0 (path_at p pi k).len #[] out f h
end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.admission_path_loop_success
#print axioms Vesper.CanonicalProjection.admission_path_success
