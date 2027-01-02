import ReadPath
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def absent : UInt64 := 18446744073709551615

def branchNames (proj : Projections) (parameter : UInt64) (j : Nat) : Array UInt32 :=
  let d := path_at proj parameter j.toUInt64
  appendSymbols proj d 0 d.len.toNat #[]

def branchPath (p : Program) (inst : InstRow) (j : Nat) : UInt64 :=
  «Program::op» p (add (add inst.a 4) j.toUInt64)

def branchShape (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow) (j : Nat) : Bool :=
  let names := branchNames proj parameter j
  (names.size.toUInt64 != 0) && ((«Program::path» p (branchPath p inst j)).n == names.size.toUInt64)

def branchGood (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow)
    (nmap : Array UInt32) (j : Nat) : Bool :=
  branchShape p proj parameter inst j &&
    mappedAll p (branchPath p inst j) (branchNames proj parameter j) nmap 0
      (branchNames proj parameter j).size

def allBranches (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow)
    (nmap : Array UInt32) (j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => branchGood p proj parameter inst nmap j &&
      allBranches p proj parameter inst nmap (j+1) n

def allBranchCost (p : Program) (proj : Projections) (parameter : UInt64) (inst : InstRow)
    (nmap : Array UInt32) (j : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (allBranchCost p proj parameter inst nmap (j+1) n +
      mappedCost p (branchPath p inst j) (branchNames proj parameter j) nmap 0
        (branchNames proj parameter j).size) + 8

theorem append_symbols_size (p : Projections) (d : ProjPath) (i n : Nat) (arr : Array UInt32) :
    (appendSymbols p d i n arr).size = arr.size + n := by
  induction n generalizing i arr with
  | zero => simp [appendSymbols]
  | succ n ih =>
    rw [appendSymbols, ih]
    simp
    omega

theorem branch_names_size (proj : Projections) (parameter : UInt64) (j : Nat) :
    (branchNames proj parameter j).size = (path_at proj parameter j.toUInt64).len.toNat := by
  simp [branchNames,append_symbols_size]

theorem declared_path_at_fuel (proj : Projections) (parameter : UInt64) (j fuel : Nat)
    (enough : 3*(path_at proj parameter j.toUInt64).len.toNat+4 ≤ fuel) :
    «declared_path$fuel» (m := Option) fuel proj parameter j.toUInt64 =
      some (branchNames proj parameter j) := by
  have eq : fuel = (fuel-(3*(path_at proj parameter j.toUInt64).len.toNat+4))+
      3*(path_at proj parameter j.toUInt64).len.toNat+4 := by omega
  rw [eq]
  exact declared_path_replay proj parameter j.toUInt64 _

theorem all_branches_scan (p : Program) (proj : Projections) (parameter : UInt64)
    (inst : InstRow) (nmap : Array UInt32) (j n extra : Nat) (fit : j+n < 2^64)
    (enough : ∀ k ∈ List.range' j n, 3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤ extra)
    (ri rb stop start : UInt64) :
    «$block_projected_read_24$fuel» (m := Option)
      (extra+allBranchCost p proj parameter inst nmap j n)
      ri j.toUInt64 (j+n).toUInt64 rb inst stop nmap p parameter proj start =
    if allBranches p proj parameter inst nmap j n then
      «$block_projected_read_26$fuel» (m := Option) extra ri rb inst stop nmap p parameter proj start
    else some absent := by
  induction n generalizing j with
  | zero => simp [allBranchCost,allBranches,«$block_projected_read_24$fuel»]
  | succ n ih =>
    have hj : j < 2^64 := by omega
    have hs : j+1 < 2^64 := by omega
    have hlt : j.toUInt64 < (j+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt fit]
    have step : j.toUInt64+1 = (j+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hs]
    have next : j+(n+1) = j+1+n := by omega
    have hf : j+1+n < 2^64 := by omega
    have ej := enough j (by simp [List.range'_succ])
    have et : ∀ k ∈ List.range' (j+1) n, 3*(path_at proj parameter k.toUInt64).len.toNat+4 ≤ extra := by
      intro k hk
      apply enough k
      simp [List.range'_succ,hk]
    let names := branchNames proj parameter j
    let path := branchPath p inst j
    let mc := mappedCost p path names nmap 0 names.size
    let tail := extra+allBranchCost p proj parameter inst nmap (j+1) n
    have ns : names.size < 2^64 := by
      dsimp [names]
      rw [branch_names_size]
      exact UInt64.toNat_lt _
    have fuelEq : extra+allBranchCost p proj parameter inst nmap j (n+1) = tail+mc+8 := by
      simp [allBranchCost,tail,mc,names,path]
      omega
    rw [fuelEq,«$block_projected_read_24$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projected_read_25$fuel»]
    have pathReplay : «declared_path$fuel» (m := Option) (tail+mc+6) proj parameter j.toUInt64 = some names :=
      declared_path_at_fuel proj parameter j _ (by dsimp [tail]; omega)
    -- Bind reduction must expose actual declared-path call before rewriting.
    simp only [pathReplay]
    change (if names.size.toUInt64 == 0 then _ else _) = _
    by_cases hn : names.size.toUInt64 = 0
    · have hbad : branchShape p proj parameter inst j = false := by simp [branchShape,names,hn]
      simp only [allBranches,branchGood,hbad,Bool.false_and,Bool.false_eq_true,ite_false]
      simp only [hn,beq_self_eq_true,ite_true]
      rw [«$block_projected_read_27$fuel»,«$block_projected_read_29$fuel»,«$block_projected_read_30$fuel»]
      rfl
    · have hn' : (names.size.toUInt64 == 0) = false := beq_eq_false_iff_ne.mpr hn
      simp only [hn',Bool.false_eq_true,ite_false]
      rw [«$block_projected_read_28$fuel»]
      change «$block_projected_read_29$fuel» (m := Option) (tail+mc+5) ri j.toUInt64 (j+(n+1)).toUInt64 rb inst path names stop nmap p parameter proj start ((«Program::path» p path).n != names.size.toUInt64) = _
      by_cases hc : («Program::path» p path).n = names.size.toUInt64
      · have hg : branchShape p proj parameter inst j = true := by
          simp [branchShape,names,path,hn,hc]
        simp only [hc,bne_self_eq_false]
        rw [«$block_projected_read_29$fuel»,«$block_projected_read_31$fuel»,«$block_projected_read_32$fuel»]
        have fe : tail+mc+2 = (tail+2)+mc := by omega
        change «$block_projected_read_34$fuel» (m := Option) (tail+mc+2) 0 names.size.toUInt64
          ri j.toUInt64 (j+(n+1)).toUInt64 rb inst path names stop nmap p parameter proj start = _
        rw [fe]
        have scan := mapped_component_scan p path names nmap names.size 0 (tail+2) (by simpa using ns)
          ri j.toUInt64 (j+(n+1)).toUInt64 rb inst stop parameter start proj
        simp only [Nat.zero_add,show (0 : Nat).toUInt64 = 0 from rfl] at scan
        rw [show mc = mappedCost p path names nmap 0 names.size from rfl,scan]
        cases hm : mappedAll p path names nmap 0 names.size
        · simp [allBranches,branchGood,hg,hm,names,path,absent]
        · simp only [ite_true]
          rw [«$block_projected_read_36$fuel»,«$block_projected_read_42$fuel»]
          change «$block_projected_read_24$fuel» (m := Option) tail
            ri (j.toUInt64+1) (j+(n+1)).toUInt64 rb inst stop nmap p parameter proj start = _
          rw [step,next,show tail = extra+allBranchCost p proj parameter inst nmap (j+1) n from rfl,ih (j+1) hf et]
          simp [allBranches,branchGood,hg,hm,names,path]
      · have hbad : branchShape p proj parameter inst j = false := by
          simp [branchShape,names,path,hc]
        simp only [bne_iff_ne.mpr hc]
        rw [«$block_projected_read_29$fuel»,«$block_projected_read_30$fuel»]
        simp [allBranches,branchGood,hbad,absent]

theorem all_branches_spec (p : Program) (proj : Projections) (parameter : UInt64)
    (inst : InstRow) (nmap : Array UInt32) (j n : Nat) :
    allBranches p proj parameter inst nmap j n = true ↔
    ∀ k ∈ List.range' j n, branchShape p proj parameter inst k = true ∧
      ∀ c ∈ List.range' 0 (branchNames proj parameter k).size,
        nmap[(w (u32_at (branchNames proj parameter k) c.toUInt64)).toNat]? =
          some («Program::path_name» p (branchPath p inst k) c.toUInt64) := by
  induction n generalizing j with
  | zero => simp [allBranches]
  | succ n ih =>
    rw [allBranches,Bool.and_eq_true,ih]
    simp [branchGood,Bool.and_eq_true,mapped_all_components,List.range'_succ]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.append_symbols_size
#print axioms Vesper.CanonicalProjection.branch_names_size
#print axioms Vesper.CanonicalProjection.declared_path_at_fuel
#print axioms Vesper.CanonicalProjection.all_branches_scan
#print axioms Vesper.CanonicalProjection.all_branches_spec
