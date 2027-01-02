import ModeFold
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def multipleModel (ck : Ck) (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => decide ((«Ck::param» ck i.toUInt64).projections > 1) || multipleModel ck (i+1) n

theorem multiple_scan (ck : Ck) (i n extra : Nat) (fit : i+n < 2^64) :
    «$block_multiple_projections_1$fuel» (m := Option) (extra+5*n+2)
      i.toUInt64 (i+n).toUInt64 ck =
    some (multipleModel ck i n) := by
  induction n generalizing i with
  | zero => simp [multipleModel,«$block_multiple_projections_1$fuel»,«$block_multiple_projections_3$fuel»]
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
    have fe : extra+5*(n+1)+2 = (extra+5*n+2)+5 := by omega
    rw [fe,«$block_multiple_projections_1$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_multiple_projections_2$fuel»]
    by_cases h : («Ck::param» ck i.toUInt64).projections > 1
    · simp only [h,decide_true,ite_true]
      rw [«$block_multiple_projections_4$fuel»]
      simp [multipleModel,h]
    · simp only [h,decide_false,Bool.false_eq_true,ite_false]
      rw [«$block_multiple_projections_5$fuel»,«$block_multiple_projections_6$fuel»,«$block_multiple_projections_8$fuel»]
      change «$block_multiple_projections_1$fuel» (m := Option) (extra+5*n+2)
        (i.toUInt64+1) (i+(n+1)).toUInt64 ck = _
      rw [step,next,ih (i+1) hf]
      simp [multipleModel,h]

theorem multiple_replay (ck : Ck) (fuel : Nat)
    (fit : ck.params.size < 2^64) (enough : 5*ck.params.size+4 ≤ fuel) :
    «multiple_projections$fuel» (m := Option) fuel ck = some (multipleModel ck 0 ck.params.size) := by
  have fe : fuel = ((fuel-(5*ck.params.size+4))+5*ck.params.size+2)+2 := by omega
  rw [fe,«multiple_projections$fuel»,«$block_multiple_projections_0$fuel»]
  simpa using multiple_scan ck 0 ck.params.size (fuel-(5*ck.params.size+4)) (by simpa using fit)

def emptyModes : ReadModes := ⟨#[],#[]⟩

theorem read_modes_no_lowering (ck : Ck) (a : Ast) (l : L) (fuel : Nat)
    (skipped : l.skipped ≠ 0) :
    «read_modes$fuel» (m := Option) (fuel+3) ck a l = some (Option.none,ck) := by
  rw [«read_modes$fuel»,«$block_read_modes_0$fuel»]
  simp only [bne_iff_ne.mpr skipped,ite_true]
  rw [«$block_read_modes_1$fuel»]
  rfl

theorem read_modes_no_multiple (ck : Ck) (a : Ast) (l : L) (extra : Nat)
    (skipped : l.skipped = 0) (fit : ck.params.size < 2^64)
    (single : multipleModel ck 0 ck.params.size = false) :
    «read_modes$fuel» (m := Option) ((extra+5*ck.params.size+4)+4) ck a l =
      some (some emptyModes,ck) := by
  rw [«read_modes$fuel»,«$block_read_modes_0$fuel»]
  simp only [skipped,bne_self_eq_false]
  rw [«$block_read_modes_2$fuel»,«$block_read_modes_3$fuel»]
  have h := multiple_replay ck (extra+5*ck.params.size+4) fit (by omega)
  simp only [h,single]
  change «$block_read_modes_5$fuel» (m := Option) (extra+5*ck.params.size+4) emptyModes ck = _
  have fe : extra+5*ck.params.size+4 = (extra+5*ck.params.size+3)+1 := by omega
  rw [fe,«$block_read_modes_5$fuel»]
  rfl

theorem read_modes_complete (ck ck' : Ck) (a : Ast) (l : L)
    (proj : Projections) (extra : Nat)
    (skipped : l.skipped = 0) (paramFit : ck.params.size < 2^64)
    (multiple : multipleModel ck 0 ck.params.size = true)
    (multipleFuel : 5*ck.params.size+4 ≤ extra+callsCost ck' proj 0 ck'.exs.size+4)
    (produced : «projections_of$fuel» (m := Option)
      (extra+callsCost ck' proj 0 ck'.exs.size+2) ck a = some (proj,ck'))
    (exFit : ck'.exs.size < 2^64) (projFit : proj.params.size < 2^64)
    (irFit : l.program.insts.size < 2^64)
    (ready : callsReady ck' proj l extra 0 ck'.exs.size emptyModes) :
    «read_modes$fuel» (m := Option) (extra+callsCost ck' proj 0 ck'.exs.size+8) ck a l =
    some ((if proj.valid then callsFold ck' proj l 0 ck'.exs.size emptyModes else Option.none),ck') := by
  let fuel := extra+callsCost ck' proj 0 ck'.exs.size
  rw [«read_modes$fuel»,«$block_read_modes_0$fuel»]
  simp only [skipped,bne_self_eq_false]
  rw [«$block_read_modes_2$fuel»,«$block_read_modes_3$fuel»]
  change ((do let multi ← «multiple_projections$fuel» (m := Option) (fuel+4) ck; if !multi then «$block_read_modes_5$fuel» (m := Option) (fuel+4) emptyModes ck else «$block_read_modes_6$fuel» (m := Option) (fuel+4) emptyModes a ck l)) = _
  have h := multiple_replay ck (fuel+4) paramFit multipleFuel
  simp only [h,multiple]
  change «$block_read_modes_6$fuel» (m := Option) (fuel+4) emptyModes a ck l = _
  rw [«$block_read_modes_6$fuel»,«$block_read_modes_7$fuel»]
  have produced' : «projections_of$fuel» (m := Option) (fuel+2) ck a = some (proj,ck') := produced
  simp only [produced']
  change (if !proj.valid then _ else _) = _
  cases hv : proj.valid
  · simp only [Bool.not_false,ite_true]
    rw [«$block_read_modes_9$fuel»]
    rfl
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    rw [«$block_read_modes_10$fuel»]
    exact calls_scan_start ck' proj l extra emptyModes exFit projFit irFit ready

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.multiple_scan
#print axioms Vesper.CanonicalProjection.multiple_replay
#print axioms Vesper.CanonicalProjection.read_modes_no_lowering
#print axioms Vesper.CanonicalProjection.read_modes_no_multiple
#print axioms Vesper.CanonicalProjection.read_modes_complete
