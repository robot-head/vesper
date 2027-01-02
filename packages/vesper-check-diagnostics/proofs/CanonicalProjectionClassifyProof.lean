import SelectedMode
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def classifyModes (p : Projections) (par : UInt64) (i : Nat) :
    Nat → Bool → Bool → Option (Bool × Bool)
  | 0,s,e => some (s,e)
  | n+1,s,e =>
    let mode := path_pass p par i.toUInt64
    if mode == 0 then classifyModes p par (i+1) n true e
    else if mode == 1 then classifyModes p par (i+1) n s true
    else Option.none

def classifyCost (p : Projections) (par : UInt64) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let mode := path_pass p par i.toUInt64
    if mode == 0 then classifyCost p par (i+1) n + 5
    else if mode == 1 then classifyCost p par (i+1) n + 7
    else 4

theorem classify_modes_scan (p : Projections) (par : UInt64) (i n tail : Nat)
    (fit : i+n < 2^64) (oi ob ai ab id arg count : UInt64)
    (modes : ReadModes) (call : Ex) (ck : Ck) (l : L) (s e : Bool) :
    «$block_read_modes_27$fuel» (m := Option) (tail+classifyCost p par i n)
      i.toUInt64 (i+n).toUInt64 oi ob ai ab e modes p id call arg par count s ck l =
    match classifyModes p par i n s e with
    | .none => some (Option.none,ck)
    | some (shared,exclusive) => «$block_read_modes_29$fuel» (m := Option) tail oi ob ai ab
        exclusive modes p id call arg par count shared ck l := by
  induction n generalizing i s e with
  | zero => simp [classifyModes,classifyCost,«$block_read_modes_27$fuel»]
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
    by_cases h0 : path_pass p par i.toUInt64 = 0
    · simp only [classifyCost,classifyModes,h0,beq_self_eq_true,ite_true]
      have fe : tail+(classifyCost p par (i+1) n+5) = tail+classifyCost p par (i+1) n+5 := by omega
      rw [fe,«$block_read_modes_27$fuel»]
      simp only [hlt,decide_true,ite_true]
      rw [«$block_read_modes_28$fuel»]
      simp only [h0,beq_self_eq_true,ite_true]
      rw [«$block_read_modes_30$fuel»,«$block_read_modes_32$fuel»,«$block_read_modes_37$fuel»]
      change «$block_read_modes_27$fuel» (m := Option) (tail+classifyCost p par (i+1) n)
        (i.toUInt64+1) (i+(n+1)).toUInt64 oi ob ai ab e modes p id call arg par count true ck l = _
      rw [step,next,ih (i+1) hf true e]
    · have h0b : (path_pass p par i.toUInt64 == 0) = false := beq_eq_false_iff_ne.mpr h0
      by_cases h1 : path_pass p par i.toUInt64 = 1
      · simp only [classifyCost,classifyModes,h1,show ((1 : UInt8) == 0) = false from rfl,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false]
        have fe : tail+(classifyCost p par (i+1) n+7) = tail+classifyCost p par (i+1) n+7 := by omega
        rw [fe,«$block_read_modes_27$fuel»]
        simp only [hlt,decide_true,ite_true]
        rw [«$block_read_modes_28$fuel»]
        simp only [h0b,Bool.false_eq_true,ite_false]
        rw [«$block_read_modes_31$fuel»]
        simp only [h1,beq_self_eq_true,ite_true]
        rw [«$block_read_modes_33$fuel»,«$block_read_modes_35$fuel»,«$block_read_modes_32$fuel»,«$block_read_modes_37$fuel»]
        change «$block_read_modes_27$fuel» (m := Option) (tail+classifyCost p par (i+1) n)
          (i.toUInt64+1) (i+(n+1)).toUInt64 oi ob ai ab true modes p id call arg par count s ck l = _
        rw [step,next,ih (i+1) hf s true]
      · have h1b : (path_pass p par i.toUInt64 == 1) = false := beq_eq_false_iff_ne.mpr h1
        simp only [classifyCost,classifyModes,h0b,h1b,Bool.false_eq_true,ite_false]
        rw [«$block_read_modes_27$fuel»]
        simp only [hlt,decide_true,ite_true]
        rw [«$block_read_modes_28$fuel»]
        simp only [h0b,Bool.false_eq_true,ite_false]
        rw [«$block_read_modes_31$fuel»]
        simp only [h1b,Bool.false_eq_true,ite_false]
        rw [«$block_read_modes_34$fuel»]
        rfl

theorem classify_mixed_continuation (p : Projections) (par : UInt64)
    (oi ob ai ab id arg count : UInt64) (modes : ReadModes) (call : Ex) (ck : Ck) (l : L)
    (tail : Nat) (s e : Bool) :
    «$block_read_modes_29$fuel» (m := Option) (tail+4) oi ob ai ab e modes p id call arg par count s ck l =
      if s && e then
        «$block_read_modes_43$fuel» (m := Option) tail oi ob ai ab modes p id call arg par count ck l
      else «$block_read_modes_56$fuel» (m := Option) tail oi ob ai ab modes p id call ck l := by
  cases s <;> cases e <;>
    simp [«$block_read_modes_29$fuel»,«$block_read_modes_38$fuel»,«$block_read_modes_39$fuel»,
      «$block_read_modes_40$fuel»,«$block_read_modes_41$fuel»,«$block_read_modes_42$fuel»]

theorem classify_modes_start (p : Projections) (par : UInt64)
    (oi ob ai ab id arg : UInt64) (modes : ReadModes) (call : Ex) (ck : Ck) (l : L)
    (tail : Nat) :
    «$block_read_modes_25$fuel» (m := Option)
      ((tail+4)+classifyCost p par 0 (path_count p par).toNat+1)
      oi ob ai ab modes p id call arg par ck l =
    match classifyModes p par 0 (path_count p par).toNat false false with
    | .none => some (Option.none,ck)
    | some (s,e) => if s && e then
        «$block_read_modes_43$fuel» (m := Option) tail oi ob ai ab modes p id call arg par (path_count p par) ck l
      else «$block_read_modes_56$fuel» (m := Option) tail oi ob ai ab modes p id call ck l := by
  rw [«$block_read_modes_25$fuel»]
  have conv : (path_count p par).toNat.toUInt64 = path_count p par := by
    apply UInt64.toNat_inj.mp; simp
  have scan := classify_modes_scan p par 0 (path_count p par).toNat (tail+4)
      (by simpa using (path_count p par).toNat_lt) oi ob ai ab id arg (path_count p par) modes call ck l false false
  simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at scan
  rw [scan]
  cases h : classifyModes p par 0 (path_count p par).toNat false false with
  | none => rfl
  | some pair =>
    rcases pair with ⟨s,e⟩
    exact classify_mixed_continuation p par oi ob ai ab id arg (path_count p par) modes call ck l tail s e

theorem argument_projection_continuation (p : Projections)
    (oi ob ai ab id : UInt64) (modes : ReadModes) (call : Ex) (ck : Ck) (l : L)
    (tail : Nat) (par : UInt64)
    (selected : «argument_projection$fuel» (m := Option) (tail+1) ck p (n32 id) ai = some par) :
    «$block_read_modes_21$fuel» (m := Option) (tail+2) oi ob ai ab modes p id call ck l =
      if par == absent then
        «$block_read_modes_56$fuel» (m := Option) tail oi ob ai ab modes p id call ck l
      else «$block_read_modes_25$fuel» (m := Option) tail oi ob ai ab modes p id call ai par ck l := by
  rw [«$block_read_modes_21$fuel»]
  simp only [selected]
  change (if par == (18446744073709551615 : UInt64) then _ else _) = _
  by_cases hp : par = absent
  · simp only [hp,absent,beq_self_eq_true,ite_true]
    rw [«$block_read_modes_23$fuel»]
  · simp only [show (par == (18446744073709551615 : UInt64)) = false from beq_eq_false_iff_ne.mpr hp,
      show (par == absent) = false from beq_eq_false_iff_ne.mpr hp,Bool.false_eq_true,ite_false]
    rw [«$block_read_modes_24$fuel»]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.classify_modes_scan
#print axioms Vesper.CanonicalProjection.classify_mixed_continuation
#print axioms Vesper.CanonicalProjection.classify_modes_start
#print axioms Vesper.CanonicalProjection.argument_projection_continuation
