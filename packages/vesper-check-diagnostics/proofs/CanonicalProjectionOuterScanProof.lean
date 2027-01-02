import AllBranches
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def candidate (inst : InstRow) (start stop : UInt64) : Bool :=
  inst.op == 2 && inst.s0 == start && inst.s1 == stop

def candidateShape (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow) : Bool :=
  («Program::op» p (add inst.a 2) == 1) &&
  («Program::op» p (add inst.a 3) == path_count proj parameter)

def candidateGood (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow)
    (nmap : Array UInt32) : Bool :=
  candidateShape p proj parameter inst &&
    allBranches p proj parameter inst nmap 0 (path_count proj parameter).toNat

def readScan (p : Program) (proj : Projections) (parameter : UInt64) (nmap : Array UInt32)
    (start stop : UInt64) (i : Nat) : Nat → UInt64 → UInt64
  | 0, found => found
  | n+1, found =>
    let inst := «Program::inst» p i.toUInt64
    if candidate inst start stop then
      if found == absent && candidateGood p proj parameter inst nmap then
        readScan p proj parameter nmap start stop (i+1) n inst.a
      else absent
    else readScan p proj parameter nmap start stop (i+1) n found

def readScanCost (p : Program) (proj : Projections) (parameter : UInt64) (nmap : Array UInt32)
    (start stop : UInt64) (i : Nat) : Nat → Nat
  | 0 => 2
  | n+1 =>
    let inst := «Program::inst» p i.toUInt64
    let tail := readScanCost p proj parameter nmap start stop (i+1) n
    if candidate inst start stop then
      tail + allBranchCost p proj parameter inst nmap 0 (path_count proj parameter).toNat + 17
    else tail + 9

theorem readCandidate_select (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop i bound found : UInt64) (fuel : Nat)
    (hlt : i < bound) :
    «$block_projected_read_1$fuel» (m := Option) (fuel+7) i bound found stop nmap p parameter proj start =
    if candidate («Program::inst» p i) start stop then
      «$block_projected_read_12$fuel» (m := Option) fuel i bound found («Program::inst» p i) stop nmap p parameter proj start
    else «$block_projected_read_43$fuel» (m := Option) fuel i bound found stop nmap p parameter proj start := by
  rw [«$block_projected_read_1$fuel»]
  simp only [hlt,decide_true,ite_true]
  rw [«$block_projected_read_2$fuel»]
  by_cases hop : («Program::inst» p i).op = 2
  · simp only [hop,bne_self_eq_false]
    rw [«$block_projected_read_5$fuel»]
    by_cases hstart : («Program::inst» p i).s0 = start
    · simp only [hstart,bne_self_eq_false]
      rw [«$block_projected_read_6$fuel»,«$block_projected_read_8$fuel»]
      by_cases hstop : («Program::inst» p i).s1 = stop
      · simp only [hstop,bne_self_eq_false]
        rw [«$block_projected_read_9$fuel»,«$block_projected_read_11$fuel»]
        simp [candidate,hop,hstart,hstop]
      · simp only [bne_iff_ne.mpr hstop]
        rw [«$block_projected_read_9$fuel»,«$block_projected_read_10$fuel»]
        simp [candidate,hop,hstart,hstop]
    · simp only [bne_iff_ne.mpr hstart]
      rw [«$block_projected_read_6$fuel»,«$block_projected_read_7$fuel»,«$block_projected_read_9$fuel»,«$block_projected_read_10$fuel»]
      simp [candidate,hop,hstart]
  · simp only [bne_iff_ne.mpr hop,ite_true]
    rw [«$block_projected_read_4$fuel»,«$block_projected_read_6$fuel»,«$block_projected_read_7$fuel»,«$block_projected_read_9$fuel»,«$block_projected_read_10$fuel»]
    simp [candidate,hop]

theorem read_scan_replay (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop : UInt64) (i n extra : Nat) (found : UInt64)
    (fit : i+n < 2^64)
    (enough : ∀ k ∈ List.range' 0 (path_count proj parameter).toNat,
      3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤ extra) :
    «$block_projected_read_1$fuel» (m := Option)
      (extra+readScanCost p proj parameter nmap start stop i n)
      i.toUInt64 (i+n).toUInt64 found stop nmap p parameter proj start =
    some (readScan p proj parameter nmap start stop i n found) := by
  induction n generalizing i found with
  | zero => simp [readScan,readScanCost,«$block_projected_read_1$fuel»,«$block_projected_read_3$fuel»]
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
    let inst := «Program::inst» p i.toUInt64
    let tail := extra+readScanCost p proj parameter nmap start stop (i+1) n
    let bc := allBranchCost p proj parameter inst nmap 0 (path_count proj parameter).toNat
    cases hc : candidate inst start stop
    · have fe : extra+readScanCost p proj parameter nmap start stop i (n+1) = (tail+2)+7 := by
        simp [readScanCost,inst,hc,tail]
        omega
      rw [fe,readCandidate_select p proj parameter nmap start stop _ _ found _ hlt]
      simp only [show candidate («Program::inst» p i.toUInt64) start stop = false from hc, Bool.false_eq_true,ite_false]
      rw [«$block_projected_read_43$fuel»,«$block_projected_read_44$fuel»]
      change «$block_projected_read_1$fuel» (m := Option) tail
        (i.toUInt64+1) (i+(n+1)).toUInt64 found stop nmap p parameter proj start = _
      rw [step,next,show tail = extra+readScanCost p proj parameter nmap start stop (i+1) n from rfl,ih (i+1) found hf]
      simp [readScan,inst,hc]
    · have fe : extra+readScanCost p proj parameter nmap start stop i (n+1) = ((tail+3)+bc+7)+7 := by
        simp [readScanCost,inst,hc,tail,bc]
        omega
      rw [fe,readCandidate_select p proj parameter nmap start stop _ _ found _ hlt]
      simp only [show candidate («Program::inst» p i.toUInt64) start stop = true from hc,ite_true]
      by_cases hfnd : found = absent
      · by_cases hshape : candidateShape p proj parameter inst = true
        · have hs' : «Program::op» p (add inst.a 2) = 1 ∧ «Program::op» p (add inst.a 3) = path_count proj parameter := by
            simpa [candidateShape] using hshape
          have pass := hs'.1
          have count := hs'.2
          rw [hfnd,show absent = (18446744073709551615 : UInt64) from rfl]
          rw [projected_read_guard_admits p proj parameter _ _ inst stop start nmap _ pass count]
          have conv : (path_count proj parameter).toNat.toUInt64 = path_count proj parameter := by
            apply UInt64.toNat_inj.mp; simp
          have hscan := all_branches_scan p proj parameter inst nmap 0 (path_count proj parameter).toNat (tail+3)
            (by simpa using (path_count proj parameter).toNat_lt)
            (by intro k hk; have e := enough k hk; dsimp [tail]; omega)
            i.toUInt64 (i+(n+1)).toUInt64 stop start
          simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at hscan
          rw [show bc = allBranchCost p proj parameter inst nmap 0 (path_count proj parameter).toNat from rfl,hscan]
          cases hb : allBranches p proj parameter inst nmap 0 (path_count proj parameter).toNat
          · simp [readScan,inst,hc,candidateGood,hshape,hb,absent]
          · simp only [ite_true]
            rw [«$block_projected_read_26$fuel»,«$block_projected_read_43$fuel»,«$block_projected_read_44$fuel»]
            change «$block_projected_read_1$fuel» (m := Option) tail (i.toUInt64+1)
              (i+(n+1)).toUInt64 inst.a stop nmap p parameter proj start = _
            rw [step,next,show tail = extra+readScanCost p proj parameter nmap start stop (i+1) n from rfl,ih (i+1) inst.a hf]
            simp [readScan,inst,hc,candidateGood,hshape,hb,absent]
        · have bad : «Program::op» p (add inst.a 2) ≠ 1 ∨
              «Program::op» p (add inst.a 3) ≠ path_count proj parameter := by
            by_cases hpass : «Program::op» p (add inst.a 2) = 1
            · apply Or.inr
              intro hcount
              apply hshape
              simp [candidateShape,hpass,hcount]
            · exact Or.inl hpass
          have fe' : (tail+3)+bc+7 = ((tail+3)+bc+1)+6 := by omega
          rw [fe',projected_read_guard_refuses p proj parameter _ _ found inst stop start nmap _ (Or.inr bad)]
          simp [readScan,inst,hc,hfnd,candidateGood,hshape,absent]
      · have fe' : (tail+3)+bc+7 = ((tail+3)+bc+1)+6 := by omega
        rw [fe',projected_read_guard_refuses p proj parameter _ _ found inst stop start nmap _ (Or.inl hfnd)]
        have hfnd' : found ≠ (18446744073709551615 : UInt64) := hfnd
        simp [readScan,inst,hc,hfnd',absent]

theorem projected_read_replay (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop : UInt64) (extra : Nat)
    (fit : p.insts.size < 2^64)
    (enough : ∀ k ∈ List.range' 0 (path_count proj parameter).toNat,
      3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤ extra) :
    «projected_read$fuel» (m := Option)
      ((extra+readScanCost p proj parameter nmap start stop 0 p.insts.size)+2)
      p nmap start stop proj parameter =
    some (readScan p proj parameter nmap start stop 0 p.insts.size absent) := by
  rw [«projected_read$fuel»,«$block_projected_read_0$fuel»]
  simpa [absent] using read_scan_replay p proj parameter nmap start stop 0 p.insts.size extra absent (by simpa using fit) enough

def matchingRows (p : Program) (start stop : UInt64) (i n : Nat) : List Nat :=
  (List.range' i n).filter (fun k => candidate («Program::inst» p k.toUInt64) start stop)

theorem matching_rows_succ (p : Program) (start stop : UInt64) (i n : Nat) :
    matchingRows p start stop i (n+1) =
     if candidate («Program::inst» p i.toUInt64) start stop
     then i :: matchingRows p start stop (i+1) n
     else matchingRows p start stop (i+1) n := by
  rw [matchingRows,List.range'_succ]
  simp only [List.filter_cons]
  rfl

theorem read_scan_after_found (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop : UInt64) (i n : Nat) (found : UInt64)
    (nonempty : found ≠ absent) :
    readScan p proj parameter nmap start stop i n found =
      if matchingRows p start stop i n = [] then found else absent := by
  induction n generalizing i with
  | zero => simp [readScan,matchingRows]
  | succ n ih =>
    cases hc : candidate («Program::inst» p i.toUInt64) start stop
    · simp only [readScan,matching_rows_succ,hc,Bool.false_eq_true,ite_false,ih (i+1)]
    · simp [readScan,matching_rows_succ,hc,nonempty]

theorem read_scan_unique (p : Program) (proj : Projections) (parameter : UInt64)
    (nmap : Array UInt32) (start stop : UInt64) (i n : Nat)
    (validOffset : ∀ k ∈ List.range' i n,
      («Program::inst» p k.toUInt64).a ≠ absent) :
    readScan p proj parameter nmap start stop i n absent =
      match matchingRows p start stop i n with
      | [k] => if candidateGood p proj parameter («Program::inst» p k.toUInt64) nmap
        then («Program::inst» p k.toUInt64).a else absent
      | _ => absent := by
  induction n generalizing i with
  | zero => simp [readScan,matchingRows]
  | succ n ih =>
    have ho := validOffset i (by simp [List.range'_succ])
    have ht : ∀ k ∈ List.range' (i+1) n, («Program::inst» p k.toUInt64).a ≠ absent := by
      intro k hk
      exact validOffset k (by simp [List.range'_succ,hk])
    cases hc : candidate («Program::inst» p i.toUInt64) start stop
    · simpa only [readScan,matching_rows_succ,hc,Bool.false_eq_true,ite_false] using ih (i+1) ht
    · cases hg : candidateGood p proj parameter («Program::inst» p i.toUInt64) nmap
      · cases hm : matchingRows p start stop (i+1) n <;>
          simp [readScan,matching_rows_succ,hc,hg,hm]
      · rw [readScan]
        simp only [hc,hg,beq_self_eq_true,Bool.true_and,ite_true]
        rw [read_scan_after_found p proj parameter nmap start stop (i+1) n _ ho]
        cases hm : matchingRows p start stop (i+1) n <;>
          simp [matching_rows_succ,hc,hg,hm]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.readCandidate_select
#print axioms Vesper.CanonicalProjection.read_scan_replay
#print axioms Vesper.CanonicalProjection.projected_read_replay
#print axioms Vesper.CanonicalProjection.matching_rows_succ
#print axioms Vesper.CanonicalProjection.read_scan_after_found
#print axioms Vesper.CanonicalProjection.read_scan_unique
