import OuterScan
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def projectedAtModel (p : Projections) (start stop : UInt64) (i : Nat) : Nat → UInt64
  | 0 => absent
  | n+1 => match p.params[i]? with
    | some row => if row.start == start && row.end == stop then i.toUInt64 else projectedAtModel p start stop (i+1) n
    | Option.none => projectedAtModel p start stop (i+1) n

theorem projected_at_scan (p : Projections) (start stop : UInt64)
    (i n extra : Nat) (fit : i+n < 2^64) (bound : i+n ≤ p.params.size) :
    «$block_projected_at_1$fuel» (m := Option) (extra+9*n+2)
      i.toUInt64 (i+n).toUInt64 stop p start =
      some (projectedAtModel p start stop i n) := by
  induction n generalizing i with
  | zero => simp [projectedAtModel,absent,«$block_projected_at_1$fuel»,«$block_projected_at_3$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    have hb : i+1+n ≤ p.params.size := by omega
    have fEq : extra+9*(n+1)+2 = (extra+9*n+2)+9 := by omega
    rw [fEq,«$block_projected_at_1$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projected_at_2$fuel»]
    dsimp only
    have iNat : i.toUInt64.toNat = i := by simp [Nat.mod_eq_of_lt hi]
    rw [iNat]
    have hrow : i < p.params.size := by omega
    simp only [Array.getElem?_eq_getElem hrow]
    rw [«$block_projected_at_5$fuel»]
    by_cases h : p.params[i].start = start
    · simp only [h,beq_self_eq_true,ite_true]
      rw [«$block_projected_at_7$fuel»]
      by_cases he : p.params[i].end = stop
      · simp only [he,beq_self_eq_true]
        rw [«$block_projected_at_9$fuel»,«$block_projected_at_10$fuel»]
        simp [projectedAtModel,Array.getElem?_eq_getElem hrow,h,he]
      · simp only [show (p.params[i].end == stop) = false from beq_eq_false_iff_ne.mpr he]
        rw [«$block_projected_at_9$fuel»,«$block_projected_at_11$fuel»,«$block_projected_at_12$fuel»,«$block_projected_at_4$fuel»,«$block_projected_at_14$fuel»]
        change «$block_projected_at_1$fuel» (m := Option) (extra+9*n+2)
          (i.toUInt64+1) (i+(n+1)).toUInt64 stop p start = _
        rw [step,next,ih (i+1) hf hb]
        simp [projectedAtModel,Array.getElem?_eq_getElem hrow,h,he]
    · simp only [show (p.params[i].start == start) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
      rw [«$block_projected_at_8$fuel»,«$block_projected_at_9$fuel»,«$block_projected_at_11$fuel»,«$block_projected_at_12$fuel»,«$block_projected_at_4$fuel»,«$block_projected_at_14$fuel»]
      change «$block_projected_at_1$fuel» (m := Option) (extra+9*n+2)
        (i.toUInt64+1) (i+(n+1)).toUInt64 stop p start = _
      rw [step,next,ih (i+1) hf hb]
      simp [projectedAtModel,Array.getElem?_eq_getElem hrow,h]

theorem projected_at_replay (p : Projections) (start stop : UInt64) (fuel : Nat)
    (fit : p.params.size < 2^64) (enough : 9*p.params.size+4 ≤ fuel) :
    «projected_at$fuel» (m := Option) fuel p start stop =
      some (projectedAtModel p start stop 0 p.params.size) := by
  have eq : fuel = ((fuel-(9*p.params.size+4))+9*p.params.size+2)+2 := by omega
  rw [eq,«projected_at$fuel»,«$block_projected_at_0$fuel»]
  simpa using projected_at_scan p start stop 0 p.params.size
    (fuel-(9*p.params.size+4)) (by simpa using fit) (by simp)

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.projected_at_scan
#print axioms Vesper.CanonicalProjection.projected_at_replay
