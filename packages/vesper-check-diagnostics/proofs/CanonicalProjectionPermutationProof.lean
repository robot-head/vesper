import Extract
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def componentSame (a : Ast) (p : Projections) (d : ProjPath) (path : UInt32) (i : Nat) : Bool :=
  (name_text a (list_at a path i.toUInt64)).symbol == u32_at p.syms (d.at + i.toUInt64)

def scanCost (a : Ast) (p : Projections) (d : ProjPath) (path : UInt32) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if componentSame a p d path i then scanCost a p d path (i+1) n + 5 else 3

def scanSame (a : Ast) (p : Projections) (d : ProjPath) (path : UInt32) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => componentSame a p d path i && scanSame a p d path (i+1) n

theorem component_scan (a : Ast) (p : Projections) (d : ProjPath) (path : UInt32)
    (n i fuel : Nat) (fit : i+n < 2^64)
    (oi ob ji jb count hits pi : UInt64) (same : Bool) (arg : ArgNode) (ck : Ck) :
    «$block_argument_matches_29$fuel» (m := Option) (fuel + scanCost a p d path i n)
      i.toUInt64 (i+n).toUInt64 oi ob ji jb same count d hits path a arg ck pi p =
    «$block_argument_matches_31$fuel» (m := Option) fuel oi ob ji jb
      (same && scanSame a p d path i n) count d hits a arg ck pi p := by
  induction n generalizing i with
  | zero =>
    simp [scanCost, scanSame, «$block_argument_matches_29$fuel»]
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
    cases eq : componentSame a p d path i
    · simp only [scanCost, scanSame, eq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [«$block_argument_matches_29$fuel»]
      simp only [hlt, decide_true, ite_true]
      rw [«$block_argument_matches_30$fuel»]
      change (if (name_text a (list_at a path i.toUInt64)).symbol != u32_at p.syms (d.at+i.toUInt64) then
        «$block_argument_matches_32$fuel» (m := Option) (fuel+1) oi ob ji jb count d hits a arg ck pi p
      else «$block_argument_matches_33$fuel» (m := Option) (fuel+1) i.toUInt64 (i+(n+1)).toUInt64 oi ob ji jb same count d hits path a arg ck pi p) = _
      have ne : (name_text a (list_at a path i.toUInt64)).symbol != u32_at p.syms (d.at+i.toUInt64) := by
        simpa [componentSame] using eq
      simp only [ne, ite_true]
      rw [«$block_argument_matches_32$fuel»]
    · simp only [scanCost, scanSame, eq, Bool.true_and, ite_true]
      have fEq : fuel + (scanCost a p d path (i+1) n + 5) = fuel + scanCost a p d path (i+1) n + 5 := by omega
      rw [fEq, «$block_argument_matches_29$fuel»]
      simp only [hlt, decide_true, ite_true]
      rw [«$block_argument_matches_30$fuel»]
      change (if (name_text a (list_at a path i.toUInt64)).symbol != u32_at p.syms (d.at+i.toUInt64) then
        «$block_argument_matches_32$fuel» (m := Option) (fuel + scanCost a p d path (i+1) n + 3) oi ob ji jb count d hits a arg ck pi p
      else «$block_argument_matches_33$fuel» (m := Option) (fuel + scanCost a p d path (i+1) n + 3) i.toUInt64 (i+(n+1)).toUInt64 oi ob ji jb same count d hits path a arg ck pi p) = _
      have ne : ((name_text a (list_at a path i.toUInt64)).symbol != u32_at p.syms (d.at+i.toUInt64)) = false := by
        simpa [componentSame] using eq
      simp only [ne, Bool.false_eq_true, ite_false]
      rw [«$block_argument_matches_33$fuel», «$block_argument_matches_34$fuel», «$block_argument_matches_36$fuel»]
      change «$block_argument_matches_29$fuel» (m := Option)
        (fuel + scanCost a p d path (i+1) n)
        (i.toUInt64+1) (i+(n+1)).toUInt64 oi ob ji jb same count d hits path a arg ck pi p = _
      rw [step, next, ih (i+1) hf]


def branchMode (a : Ast) (arg : ArgNode) (j : Nat) : UInt32 :=
  list_at a arg.projections (j.toUInt64 * 2)

def branchPath (a : Ast) (arg : ArgNode) (j : Nat) : UInt32 :=
  list_at a arg.projections (j.toUInt64 * 2 + 1)

def modeSame (a : Ast) (arg : ArgNode) (d : ProjPath) (j : Nat) : Bool :=
  branchMode a arg j == UInt32.ofInt (Int.ofNat d.pass.toNat)

def lengthSame (a : Ast) (arg : ArgNode) (d : ProjPath) (j : Nat) : Bool :=
  list_len a (branchPath a arg j) == d.len

def branchMatches (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j : Nat) : Bool :=
  modeSame a arg d j && lengthSame a arg d j &&
    scanSame a p d (branchPath a arg j) 0 d.len.toNat

def branchCost (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j : Nat) : Nat :=
  if modeSame a arg d j && lengthSame a arg d j then
    scanCost a p d (branchPath a arg j) 0 d.len.toNat + 11
  else 7

def rowCost (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rowCost a p arg d (j+1) n + branchCost a p arg d j

def rowHits (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j : Nat) :
    Nat → UInt64 → UInt64
  | 0, hits => hits
  | n+1, hits =>
    rowHits a p arg d (j+1) n (if branchMatches a p arg d j then hits+1 else hits)

theorem row_scan (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath)
    (n j fuel : Nat) (fit : j+n < 2^64)
    (oi ob count hits pi : UInt64) (ck : Ck) :
    «$block_argument_matches_19$fuel» (m := Option) (fuel + rowCost a p arg d j n)
      oi ob j.toUInt64 (j+n).toUInt64 count d hits a arg ck pi p =
    «$block_argument_matches_21$fuel» (m := Option) fuel oi ob count
      (rowHits a p arg d j n hits) a arg ck pi p := by
  induction n generalizing j hits with
  | zero =>
    simp [rowCost, rowHits, «$block_argument_matches_19$fuel»]
  | succ n ih =>
    have hi : j < 2^64 := by omega
    have hs : j+1 < 2^64 := by omega
    have hlt : j.toUInt64 < (j+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : j.toUInt64 + 1 = (j+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
    have next : j+(n+1) = j+1+n := by omega
    have hf : j+1+n < 2^64 := by omega
    cases hm : modeSame a arg d j
    · simp only [rowCost, branchCost, hm, Bool.false_and, ite_false, Bool.false_eq_true, rowHits,
        branchMatches]
      have fEq : fuel+(rowCost a p arg d (j+1) n+7) = fuel+rowCost a p arg d (j+1) n+7 := by omega
      rw [fEq, «$block_argument_matches_19$fuel»]
      simp only [hlt, decide_true, ite_true]
      rw [«$block_argument_matches_20$fuel»]
      have h : (branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat)) = true := by
        simpa [modeSame] using hm
      change (if branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat) then
          «$block_argument_matches_22$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n+5)
             oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p
        else «$block_argument_matches_23$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n+5)
             oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p) = _
      simp only [h, ite_true]
      rw [«$block_argument_matches_22$fuel», «$block_argument_matches_24$fuel»,
        «$block_argument_matches_25$fuel», «$block_argument_matches_40$fuel», «$block_argument_matches_41$fuel»]
      change «$block_argument_matches_19$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n)
        oi ob (j.toUInt64+1) (j+(n+1)).toUInt64 count d hits a arg ck pi p = _
      rw [step,next,ih (j+1) hf]
    · cases hl : lengthSame a arg d j
      · simp only [rowCost, branchCost, hm, hl, Bool.true_and, Bool.false_and, ite_false, Bool.false_eq_true,
          rowHits, branchMatches]
        have fEq : fuel+(rowCost a p arg d (j+1) n+7) = fuel+rowCost a p arg d (j+1) n+7 := by omega
        rw [fEq, «$block_argument_matches_19$fuel»]
        simp only [hlt, decide_true, ite_true]
        rw [«$block_argument_matches_20$fuel»]
        have h : (branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat)) = false := by
          simpa [modeSame] using hm
        change (if branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat) then
            «$block_argument_matches_22$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n+5)
               oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p
          else «$block_argument_matches_23$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n+5)
               oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p) = _
        simp only [h, Bool.false_eq_true, ite_false]
        rw [«$block_argument_matches_23$fuel»]
        have hlen : (list_len a (branchPath a arg j) != d.len) = true := by
          simpa [lengthSame] using hl
        simp only [hlen]
        rw [«$block_argument_matches_24$fuel», «$block_argument_matches_25$fuel»,
          «$block_argument_matches_40$fuel», «$block_argument_matches_41$fuel»]
        change «$block_argument_matches_19$fuel» (m := Option) (fuel+rowCost a p arg d (j+1) n)
          oi ob (j.toUInt64+1) (j+(n+1)).toUInt64 count d hits a arg ck pi p = _
        rw [step,next,ih (j+1) hf]
      · simp only [rowCost, branchCost, hm, hl, Bool.true_and, ite_true, rowHits, branchMatches]
        let cost := scanCost a p d (branchPath a arg j) 0 d.len.toNat
        let rest := fuel+rowCost a p arg d (j+1) n
        have fEq : fuel + (rowCost a p arg d (j+1) n + (cost+11)) = (rest+5+cost)+6 := by
          dsimp [rest]; omega
        change «$block_argument_matches_19$fuel» (m := Option) (fuel+(rowCost a p arg d (j+1) n+(cost+11)))
          oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits a arg ck pi p = _
        rw [fEq, «$block_argument_matches_19$fuel»]
        simp only [hlt, decide_true, ite_true]
        rw [«$block_argument_matches_20$fuel»]
        have h : (branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat)) = false := by
          simpa [modeSame] using hm
        change (if branchMode a arg j != UInt32.ofInt (Int.ofNat d.pass.toNat) then
            «$block_argument_matches_22$fuel» (m := Option) (rest+5+cost+4)
               oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p
          else «$block_argument_matches_23$fuel» (m := Option) (rest+5+cost+4)
               oi ob j.toUInt64 (j+(n+1)).toUInt64 count d hits (branchPath a arg j) a arg ck pi p) = _
        simp only [h,Bool.false_eq_true,ite_false]
        rw [«$block_argument_matches_23$fuel»]
        have hlen : (list_len a (branchPath a arg j) != d.len) = false := by
          simpa [lengthSame] using hl
        simp only [hlen]
        rw [«$block_argument_matches_24$fuel», «$block_argument_matches_26$fuel», «$block_argument_matches_27$fuel»]
        change «$block_argument_matches_29$fuel» (m := Option) (rest+5+cost)
          0 d.len oi ob j.toUInt64 (j+(n+1)).toUInt64 true count d hits (branchPath a arg j) a arg ck pi p = _
        have hscan := component_scan a p d (branchPath a arg j) d.len.toNat 0 (rest+5)
            (by simp; exact d.len.toNat_lt) oi ob j.toUInt64 (j+(n+1)).toUInt64 count hits pi true arg ck
        have conv : d.len.toNat.toUInt64 = d.len := by
          apply UInt64.toNat_inj.mp
          simp
        have z : (0 : Nat).toUInt64 = 0 := rfl
        simp only [Nat.zero_add, conv, Bool.true_and, z] at hscan
        change «$block_argument_matches_29$fuel» (m := Option) (rest+5+cost)
          0 d.len oi ob j.toUInt64 (j+(n+1)).toUInt64 true count d hits (branchPath a arg j) a arg ck pi p = _ at hscan
        rw [hscan]
        cases hmatch : scanSame a p d (branchPath a arg j) 0 d.len.toNat
        · simp only [Bool.false_eq_true, ite_false]
          rw [«$block_argument_matches_31$fuel», «$block_argument_matches_38$fuel», «$block_argument_matches_39$fuel»,
            «$block_argument_matches_40$fuel», «$block_argument_matches_41$fuel»]
          change «$block_argument_matches_19$fuel» (m := Option) rest
            oi ob (j.toUInt64+1) (j+(n+1)).toUInt64 count d hits a arg ck pi p = _
          rw [step,next]; exact ih (j+1) hf hits
        · simp only [ite_true]
          rw [«$block_argument_matches_31$fuel», «$block_argument_matches_37$fuel», «$block_argument_matches_39$fuel»,
            «$block_argument_matches_40$fuel», «$block_argument_matches_41$fuel»]
          change «$block_argument_matches_19$fuel» (m := Option) rest
            oi ob (j.toUInt64+1) (j+(n+1)).toUInt64 count d (hits+1) a arg ck pi p = _
          rw [step,next]; exact ih (j+1) hf (hits+1)


def declaredGood (p : Projections) (pi : UInt64) (k : Nat) : Bool :=
  (path_at p pi k.toUInt64).pass == 0 || (path_at p pi k.toUInt64).pass == 1

def exactlyOne (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64) (k : Nat) : Bool :=
  rowHits a p arg (path_at p pi k.toUInt64) 0 count.toNat 0 == 1

def outerCost (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64) (k : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => if declaredGood p pi k then
      if exactlyOne a p arg pi count k then
        outerCost a p arg pi count (k+1) n + rowCost a p arg (path_at p pi k.toUInt64) 0 count.toNat + 10
      else rowCost a p arg (path_at p pi k.toUInt64) 0 count.toNat + 8
    else 5

def outerOK (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64) (k : Nat) : Nat → Bool
  | 0 => true
  | n+1 => declaredGood p pi k && exactlyOne a p arg pi count k &&
      outerOK a p arg pi count (k+1) n

theorem outer_entry_good (a : Ast) (p : Projections) (arg : ArgNode) (pi count k bound : UInt64)
    (ck : Ck) (fuel : Nat) (hlt : k < bound)
    (good : (path_at p pi k).pass = 0 ∨ (path_at p pi k).pass = 1) :
    «$block_argument_matches_9$fuel» (m := Option) (fuel+6) k bound count a arg ck pi p =
    «$block_argument_matches_19$fuel» (m := Option) fuel k bound 0 count count (path_at p pi k) 0 a arg ck pi p := by
  rw [«$block_argument_matches_9$fuel»]
  simp only [hlt, decide_true, ite_true]
  rw [«$block_argument_matches_10$fuel»]
  rcases good with h | h
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [«$block_argument_matches_13$fuel», «$block_argument_matches_14$fuel»,
      «$block_argument_matches_16$fuel», «$block_argument_matches_17$fuel»]
    rfl
  · simp only [h]
    rw [«$block_argument_matches_12$fuel»]
    simp only [h, bne_self_eq_false]
    rw [«$block_argument_matches_14$fuel», «$block_argument_matches_16$fuel», «$block_argument_matches_17$fuel»]
    rfl

theorem outer_entry_bad (a : Ast) (p : Projections) (arg : ArgNode) (pi count k bound : UInt64)
    (ck : Ck) (fuel : Nat) (hlt : k < bound)
    (h0 : (path_at p pi k).pass ≠ 0) (h1 : (path_at p pi k).pass ≠ 1) :
    «$block_argument_matches_9$fuel» (m := Option) (fuel+5) k bound count a arg ck pi p =
    some (false,ck) := by
  rw [«$block_argument_matches_9$fuel»]
  simp only [hlt, decide_true, ite_true]
  rw [«$block_argument_matches_10$fuel»]
  simp only [bne_iff_ne.mpr h0, ite_true]
  rw [«$block_argument_matches_12$fuel»]
  simp only [bne_iff_ne.mpr h1]
  rw [«$block_argument_matches_14$fuel», «$block_argument_matches_15$fuel»]
  rfl

theorem outer_scan (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64)
    (n k extra : Nat) (fit : k+n < 2^64) (ck : Ck) :
    «$block_argument_matches_9$fuel» (m := Option) (extra + outerCost a p arg pi count k n)
      k.toUInt64 (k+n).toUInt64 count a arg ck pi p =
    some (outerOK a p arg pi count k n,ck) := by
  induction n generalizing k with
  | zero =>
    simp [outerCost, outerOK, «$block_argument_matches_9$fuel», «$block_argument_matches_11$fuel»]
  | succ n ih =>
    have hi : k < 2^64 := by omega
    have hs : k+1 < 2^64 := by omega
    have hlt : k.toUInt64 < (k+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : k.toUInt64 + 1 = (k+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
    have next : k+(n+1) = k+1+n := by omega
    have hf : k+1+n < 2^64 := by omega
    cases good : declaredGood p pi k
    · simp only [outerCost, outerOK, good, Bool.false_and, Bool.false_eq_true, ite_false]
      have h0 : (path_at p pi k.toUInt64).pass ≠ 0 := by
        intro eq; simp [declaredGood,eq] at good
      have h1 : (path_at p pi k.toUInt64).pass ≠ 1 := by
        intro eq; simp [declaredGood,eq] at good
      exact outer_entry_bad a p arg pi count k.toUInt64 (k+(n+1)).toUInt64 ck extra hlt h0 h1
    · have mode : (path_at p pi k.toUInt64).pass = 0 ∨ (path_at p pi k.toUInt64).pass = 1 := by
        simpa [declaredGood, Bool.or_eq_true] using good
      let d := path_at p pi k.toUInt64
      let rc := rowCost a p arg d 0 count.toNat
      let hits := rowHits a p arg d 0 count.toNat 0
      have cc : count.toNat < 2^64 := count.toNat_lt
      have conv : count.toNat.toUInt64 = count := by
        apply UInt64.toNat_inj.mp; simp
      have z : (0 : Nat).toUInt64 = 0 := rfl
      cases one : exactlyOne a p arg pi count k
      · simp only [outerCost, outerOK, good, one, Bool.true_and, Bool.false_and, ite_true, Bool.false_eq_true, ite_false]
        have fuelEq : extra+(rc+8) = (extra+2+rc)+6 := by omega
        change «$block_argument_matches_9$fuel» (m := Option) (extra+(rc+8))
          k.toUInt64 (k+(n+1)).toUInt64 count a arg ck pi p = _
        rw [fuelEq, outer_entry_good a p arg pi count _ _ ck _ hlt mode]
        have row := row_scan a p arg d count.toNat 0 (extra+2) (by simpa using cc)
          k.toUInt64 (k+(n+1)).toUInt64 count 0 pi ck
        simp only [Nat.zero_add, conv,z] at row
        change «$block_argument_matches_19$fuel» (m := Option) (extra+2+rc)
          k.toUInt64 (k+(n+1)).toUInt64 0 count count d 0 a arg ck pi p =
          «$block_argument_matches_21$fuel» (m := Option) (extra+2)
            k.toUInt64 (k+(n+1)).toUInt64 count hits a arg ck pi p at row
        rw [row, «$block_argument_matches_21$fuel»]
        have hn : (hits != 1) = true := by simpa [exactlyOne,hits,d] using one
        simp only [hn, ite_true]
        rw [«$block_argument_matches_42$fuel»]
        rfl
      · simp only [outerCost, outerOK, good, one, Bool.true_and, ite_true]
        let rest := extra+outerCost a p arg pi count (k+1) n
        have fuelEq : extra+(outerCost a p arg pi count (k+1) n+rc+10) = (rest+4+rc)+6 := by
          dsimp [rest]; omega
        change «$block_argument_matches_9$fuel» (m := Option)
          (extra+(outerCost a p arg pi count (k+1) n+rc+10))
          k.toUInt64 (k+(n+1)).toUInt64 count a arg ck pi p = _
        rw [fuelEq, outer_entry_good a p arg pi count _ _ ck _ hlt mode]
        have row := row_scan a p arg d count.toNat 0 (rest+4) (by simpa using cc)
          k.toUInt64 (k+(n+1)).toUInt64 count 0 pi ck
        simp only [Nat.zero_add, conv,z] at row
        change «$block_argument_matches_19$fuel» (m := Option) (rest+4+rc)
          k.toUInt64 (k+(n+1)).toUInt64 0 count count d 0 a arg ck pi p =
          «$block_argument_matches_21$fuel» (m := Option) (rest+4)
            k.toUInt64 (k+(n+1)).toUInt64 count hits a arg ck pi p at row
        rw [row, «$block_argument_matches_21$fuel»]
        have hn : (hits != 1) = false := by simpa [exactlyOne,hits,d] using one
        simp only [hn, Bool.false_eq_true, ite_false]
        rw [«$block_argument_matches_43$fuel», «$block_argument_matches_44$fuel», «$block_argument_matches_46$fuel»]
        change «$block_argument_matches_9$fuel» (m := Option) rest
          (k.toUInt64+1) (k+(n+1)).toUInt64 count a arg ck pi p = _
        rw [step,next]; exact ih (k+1) hf


theorem argument_matches_replay (a : Ast) (p : Projections) (arg : ArgNode)
    (pi : UInt64) (ck : Ck) (extra : Nat)
    (hpi : pi ≠ 18446744073709551615)
    (len : list_len a arg.projections = path_count p pi * 2) :
    «argument_matches$fuel» (m := Option)
      (extra + outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat + 6)
      ck a p arg pi =
    some (outerOK a p arg pi (path_count p pi) 0 (path_count p pi).toNat, ck) := by
  rw [«argument_matches$fuel», «$block_argument_matches_0$fuel»]
  simp only [beq_iff_eq, hpi, ite_false]
  rw [«$block_argument_matches_2$fuel», «$block_argument_matches_3$fuel»]
  simp only [len, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [«$block_argument_matches_6$fuel», «$block_argument_matches_7$fuel»]
  have bound : (path_count p pi).toNat < 2^64 := (path_count p pi).toNat_lt
  have conv : (path_count p pi).toNat.toUInt64 = path_count p pi := by
    apply UInt64.toNat_inj.mp; simp
  have z : (0 : Nat).toUInt64 = 0 := rfl
  simpa only [Nat.zero_add,conv,z] using
    outer_scan a p arg pi (path_count p pi) (path_count p pi).toNat 0 extra (by simpa using bound) ck

def declSymbol (p : Projections) (d : ProjPath) (k : Nat) : UInt32 :=
  u32_at p.syms (d.at+k.toUInt64)
def writtenSymbol (a : Ast) (path : UInt32) (k : Nat) : UInt32 :=
  (name_text a (list_at a path k.toUInt64)).symbol
def symbols (f : Nat → UInt32) (i n : Nat) : List UInt32 := (List.range' i n).map f

theorem scan_same_iff (a : Ast) (p : Projections) (d : ProjPath) (path : UInt32) (i n : Nat) :
    scanSame a p d path i n = true ↔
      symbols (writtenSymbol a path) i n = symbols (declSymbol p d) i n := by
  induction n generalizing i with
  | zero => simp [scanSame, symbols]
  | succ n ih =>
    rw [scanSame, Bool.and_eq_true, ih]
    simp only [componentSame, beq_iff_eq, symbols, List.range'_succ, List.map_cons, List.cons.injEq, writtenSymbol, declSymbol]

def declaredRow (p : Projections) (d : ProjPath) : UInt32 × List UInt32 :=
  (UInt32.ofInt (Int.ofNat d.pass.toNat), symbols (declSymbol p d) 0 d.len.toNat)
def writtenRow (a : Ast) (arg : ArgNode) (j : Nat) : UInt32 × List UInt32 :=
  (branchMode a arg j, symbols (writtenSymbol a (branchPath a arg j)) 0 (list_len a (branchPath a arg j)).toNat)

theorem branch_matches_iff (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j : Nat) :
    branchMatches a p arg d j = true ↔ writtenRow a arg j = declaredRow p d := by
  simp only [branchMatches, Bool.and_eq_true, modeSame, lengthSame, beq_iff_eq, scan_same_iff,
    declaredRow, writtenRow, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨mode,length⟩,syms⟩
    exact ⟨mode, by simpa only [length] using syms⟩
  · rintro ⟨mode,syms⟩
    have hlen := congrArg List.length syms
    simp only [symbols,List.length_map,List.length_range'] at hlen
    have len : list_len a (branchPath a arg j) = d.len := UInt64.toNat_inj.mp hlen
    exact ⟨⟨mode,len⟩, by simpa only [len] using syms⟩

theorem row_hits_count (a : Ast) (p : Projections) (arg : ArgNode) (d : ProjPath) (j n : Nat) (hits : UInt64) :
    rowHits a p arg d j n hits =
      hits + (List.count (declaredRow p d) ((List.range' j n).map (writtenRow a arg))).toUInt64 := by
  induction n generalizing j hits with
  | zero => simp [rowHits]
  | succ n ih =>
    rw [rowHits, ih]
    simp only [List.range'_succ,List.map_cons,List.count_cons,beq_iff_eq]
    by_cases matched : writtenRow a arg j = declaredRow p d
    · have h := (branch_matches_iff a p arg d j).mpr matched
      simp only [h, matched, ite_true]
      rw [show (List.count (declaredRow p d) (List.map (writtenRow a arg) (List.range' (j+1) n)) + 1).toUInt64 =
        (List.count (declaredRow p d) (List.map (writtenRow a arg) (List.range' (j+1) n)) ).toUInt64 + 1 by
          exact UInt64.ofNat_add _ _]
      ac_rfl
    · have h : branchMatches a p arg d j ≠ true := fun q => matched ((branch_matches_iff a p arg d j).mp q)
      simp [h,matched]

def declRows (p : Projections) (pi count : UInt64) : List (UInt32 × List UInt32) :=
  (List.range' 0 count.toNat).map (fun k => declaredRow p (path_at p pi k.toUInt64))
def writtenRows (a : Ast) (arg : ArgNode) (count : UInt64) : List (UInt32 × List UInt32) :=
  (List.range' 0 count.toNat).map (writtenRow a arg)

theorem one_hit_iff (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64) (k : Nat) :
    exactlyOne a p arg pi count k = true ↔
      List.count (declaredRow p (path_at p pi k.toUInt64)) (writtenRows a arg count) = 1 := by
  simp only [exactlyOne, row_hits_count, beq_iff_eq, UInt64.zero_add,writtenRows]
  let hits := List.count (declaredRow p (path_at p pi k.toUInt64)) ((List.range' 0 count.toNat).map (writtenRow a arg))
  change hits.toUInt64 = 1 ↔ hits = 1
  have bound : hits < 2^64 := calc
    hits ≤ ((List.range' 0 count.toNat).map (writtenRow a arg)).length := List.count_le_length
    _ = count.toNat := by simp
    _ < 2^64 := count.toNat_lt
  constructor
  · intro h
    have z := congrArg UInt64.toNat h
    simpa [UInt64.toNat_ofNat,Nat.mod_eq_of_lt bound] using z
  · intro h; simp [h]

theorem outer_accepted_every (a : Ast) (p : Projections) (arg : ArgNode) (pi count : UInt64)
    (i n : Nat) (h : outerOK a p arg pi count i n = true) :
    ∀ k ∈ List.range' i n, declaredGood p pi k = true ∧ exactlyOne a p arg pi count k = true := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [outerOK,Bool.and_eq_true] at h
    intro k hk
    rw [List.range'_succ,List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h.1
    · exact ih (i+1) h.2 k hk

theorem perm_of_each_once {α : Type} [BEq α] [LawfulBEq α] (D W : List α)
    (nd : D.Nodup) (len : D.length = W.length)
    (hc : ∀ d ∈ D, List.count d W = 1) :
    D.Perm W := by
  induction D generalizing W with
  | nil => cases W with
    | nil => exact .nil
    | cons _ _ => simp at len
  | cons d ds ih =>
    have hm : d ∈ W := List.count_pos_iff.mp (by have eq := hc d (by simp); omega)
    have hp := List.perm_cons_erase hm
    have hd := List.nodup_cons.mp nd
    have he : ds.length = (W.erase d).length := by
      have eq := hp.length_eq
      simp only [List.length_cons] at len eq
      omega
    have hc' : ∀ x ∈ ds, List.count x (W.erase d) = 1 := by
      intro x hx
      have ne : d ≠ x := by intro h; exact hd.1 (h ▸ hx)
      have eq := (List.perm_iff_count.mp hp) x
      rw [List.count_cons] at eq
      simp only [beq_iff_eq,ne,ite_false,Nat.add_zero] at eq
      rw [←eq]; exact hc x (by simp [hx])
    exact (List.Perm.cons d (ih (W.erase d) hd.2 he hc')).trans hp.symm

-- Full source-loop result: exact computed replay fuel, valid bounded row
-- access and separate declaration distinctness (required by projections_sound).
theorem argument_matches_permutation (a : Ast) (p : Projections) (arg : ArgNode)
    (pi : UInt64) (ck : Ck) (extra : Nat)
    (hpi : pi ≠ 18446744073709551615)
    (len : list_len a arg.projections = path_count p pi * 2)
    (noWrap : (path_count p pi).toNat * 2 < 2^64)
    (nd : (declRows p pi (path_count p pi)).Nodup)
    (accepted : «argument_matches$fuel» (m := Option)
      (extra + outerCost a p arg pi (path_count p pi) 0 (path_count p pi).toNat + 6)
      ck a p arg pi = some (true,ck)) :
    (list_len a arg.projections).toNat = (path_count p pi).toNat * 2 ∧
    (declRows p pi (path_count p pi)).Perm (writtenRows a arg (path_count p pi)) := by
  constructor
  · rw [len, UInt64.toNat_mul]
    simp [Nat.mod_eq_of_lt noWrap]
  · rw [argument_matches_replay a p arg pi ck extra hpi len] at accepted
    have ok : outerOK a p arg pi (path_count p pi) 0 (path_count p pi).toNat = true :=
      congrArg Prod.fst (Option.some.inj accepted)
    apply perm_of_each_once _ _ nd
    · simp [declRows,writtenRows]
    · intro row hr
      simp only [declRows,List.mem_map] at hr
      obtain ⟨k,hk,rfl⟩ := hr
      exact (one_hit_iff a p arg pi (path_count p pi) k).mp
        (outer_accepted_every a p arg pi (path_count p pi) 0 (path_count p pi).toNat ok k hk).2

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.component_scan
#print axioms Vesper.CanonicalProjection.row_scan
#print axioms Vesper.CanonicalProjection.outer_entry_good
#print axioms Vesper.CanonicalProjection.outer_entry_bad
#print axioms Vesper.CanonicalProjection.outer_scan
#print axioms Vesper.CanonicalProjection.argument_matches_replay
#print axioms Vesper.CanonicalProjection.scan_same_iff
#print axioms Vesper.CanonicalProjection.branch_matches_iff
#print axioms Vesper.CanonicalProjection.row_hits_count
#print axioms Vesper.CanonicalProjection.one_hit_iff
#print axioms Vesper.CanonicalProjection.outer_accepted_every
#print axioms Vesper.CanonicalProjection.perm_of_each_once
#print axioms Vesper.CanonicalProjection.argument_matches_permutation

