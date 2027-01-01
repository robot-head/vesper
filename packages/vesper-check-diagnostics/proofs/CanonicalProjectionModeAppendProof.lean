import Extract
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def appendPasses (p : Projections) (parameter : UInt64) (i : Nat) :
    Nat → Array UInt8 → Array UInt8
  | 0, a => a
  | n+1, a => appendPasses p parameter (i+1) n (a.push (path_pass p parameter i.toUInt64))

theorem append_passes_loop (p : Projections) (parameter : UInt64)
    (n i fuel : Nat) (fit : i+n < 2^64)
    (oi ob ai ab id : UInt64) (modes : ReadModes) (call : Ex) (ck : Ck) (l : L) :
    «$block_read_modes_52$fuel» (m := Option) (3*n+1+fuel)
      i.toUInt64 (i+n).toUInt64 oi ob ai ab modes p id call parameter ck l =
    «$block_read_modes_54$fuel» (m := Option) fuel oi ob ai ab
      {modes with passes := appendPasses p parameter i n modes.passes} p id call ck l := by
  induction n generalizing i modes with
  | zero =>
    simp [appendPasses, «$block_read_modes_52$fuel», Nat.add_comm]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : i.toUInt64 + 1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
    have next : i + (n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    have fuelEq : 3*(n+1)+1+fuel = (3*n+1+fuel)+3 := by omega
    rw [fuelEq]
    rw [«$block_read_modes_52$fuel»]
    simp only [hlt, decide_true, ite_true]
    rw [«$block_read_modes_53$fuel», «$block_read_modes_55$fuel»]
    change «$block_read_modes_52$fuel» (m := Option) (3*n+1+fuel)
      (i.toUInt64+1) (i+(n+1)).toUInt64 oi ob ai ab
      {modes with passes := modes.passes.push (path_pass p parameter i.toUInt64)}
      p id call parameter ck l = _
    rw [step, next, ih (i+1) hf]
    rfl

theorem append_selected_modes (p : Projections) (parameter : UInt64)
    (n fuel : Nat) (fit : n < 2^64)
    (oi ob ai ab id operand : UInt64) (modes : ReadModes) (call : Ex) (ck : Ck) (l : L) :
    «$block_read_modes_50$fuel» (m := Option) (3*n+2+fuel)
      oi ob ai ab modes operand p id call parameter n.toUInt64 ck l =
    «$block_read_modes_54$fuel» (m := Option) fuel oi ob ai ab
      {reads := modes.reads.push ⟨operand,modes.passes.size.toUInt64⟩,
       passes := appendPasses p parameter 0 n modes.passes}
      p id call ck l := by
  have h : 3*n+2+fuel = (3*n+1+fuel)+1 := by omega
  rw [h, «$block_read_modes_50$fuel»]
  change «$block_read_modes_52$fuel» (m := Option) (3*n+1+fuel)
      0 n.toUInt64 oi ob ai ab
      {modes with reads := modes.reads.push ⟨operand,modes.passes.size.toUInt64⟩}
      p id call parameter ck l = _
  simpa using append_passes_loop p parameter n 0 fuel (by simpa using fit)
    oi ob ai ab id {modes with reads := modes.reads.push ⟨operand,modes.passes.size.toUInt64⟩}
    call ck l

theorem append_passes_order (p : Projections) (parameter : UInt64) (i n : Nat)
    (arr : Array UInt8) :
    (appendPasses p parameter i n arr).toList =
      arr.toList ++ (List.range' i n).map (fun k => path_pass p parameter k.toUInt64) := by
  induction n generalizing i arr with
  | zero => simp [appendPasses]
  | succ n ih =>
    rw [appendPasses, ih]
    simp [List.range'_succ, List.append_assoc]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.append_passes_loop
#print axioms Vesper.CanonicalProjection.append_selected_modes
#print axioms Vesper.CanonicalProjection.append_passes_order

