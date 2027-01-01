import Extract
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def appendSymbols (p : Projections) (d : ProjPath) (i : Nat) :
    Nat → Array UInt32 → Array UInt32
  | 0,a => a
  | n+1,a => appendSymbols p d (i+1) n (a.push (u32_at p.syms (d.at+i.toUInt64)))

theorem declared_path_loop (p : Projections) (d : ProjPath) (n i extra : Nat)
    (fit : i+n < 2^64) (arr : Array UInt32) :
    «$block_declared_path_1$fuel» (m := Option) (extra+3*n+2)
      i.toUInt64 (i+n).toUInt64 d arr p =
    some (appendSymbols p d i n arr) := by
  induction n generalizing i arr with
  | zero => simp [appendSymbols, «$block_declared_path_1$fuel», «$block_declared_path_3$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : i.toUInt64 + 1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    have fEq : extra+3*(n+1)+2 = (extra+3*n+2)+3 := by omega
    rw [fEq, «$block_declared_path_1$fuel»]
    simp only [hlt, decide_true, ite_true]
    rw [«$block_declared_path_2$fuel», «$block_declared_path_4$fuel»]
    change «$block_declared_path_1$fuel» (m := Option) (extra+3*n+2)
      (i.toUInt64+1) (i+(n+1)).toUInt64 d (arr.push (u32_at p.syms (d.at+i.toUInt64))) p = _
    rw [step,next,ih (i+1) hf]
    rfl

theorem declared_path_replay (p : Projections) (i k : UInt64) (extra : Nat) :
    «declared_path$fuel» (m := Option) (extra+3*(path_at p i k).len.toNat+4) p i k =
    some (appendSymbols p (path_at p i k) 0 (path_at p i k).len.toNat #[]) := by
  have fEq : extra+3*(path_at p i k).len.toNat+4 = (extra+3*(path_at p i k).len.toNat+2)+2 := by omega
  rw [fEq, «declared_path$fuel», «$block_declared_path_0$fuel»]
  have b : (path_at p i k).len.toNat < 2^64 := (path_at p i k).len.toNat_lt
  have conv : (path_at p i k).len.toNat.toUInt64 = (path_at p i k).len := by
    apply UInt64.toNat_inj.mp; simp
  have z : (0 : Nat).toUInt64 = 0 := rfl
  have empty : (Array.emptyWithCapacity 0 : Array UInt32) = #[] := by simp
  rw [empty]
  simpa only [Nat.zero_add,conv,z] using
    declared_path_loop p (path_at p i k) (path_at p i k).len.toNat 0 extra (by simpa using b) #[]

theorem declared_symbols_order (p : Projections) (d : ProjPath) (i n : Nat) (arr : Array UInt32) :
    (appendSymbols p d i n arr).toList =
    arr.toList ++ (List.range' i n).map (fun k => u32_at p.syms (d.at+k.toUInt64)) := by
  induction n generalizing i arr with
  | zero => simp [appendSymbols]
  | succ n ih =>
    rw [appendSymbols, ih]
    simp [List.range'_succ,List.append_assoc]

def mappedEqual (p : Program) (path : UInt64) (names nmap : Array UInt32) (i : Nat) : Bool :=
  nmap[(w (u32_at names i.toUInt64)).toNat]? == some («Program::path_name» p path i.toUInt64)

def mappedCost (p : Program) (path : UInt64) (names nmap : Array UInt32) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if mappedEqual p path names nmap i then mappedCost p path names nmap (i+1) n + 5 else 3

def mappedAll (p : Program) (path : UInt64) (names nmap : Array UInt32) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => mappedEqual p path names nmap i && mappedAll p path names nmap (i+1) n

theorem mapped_component_scan (p : Program) (path : UInt64) (names nmap : Array UInt32)
    (n i fuel : Nat) (fit : i+n < 2^64)
    (ri ji jb rb : UInt64) (inst : InstRow) (stop parameter start : UInt64) (proj : Projections) :
    «$block_projected_read_34$fuel» (m := Option) (fuel+mappedCost p path names nmap i n)
      i.toUInt64 (i+n).toUInt64 ri ji jb rb inst path names stop nmap p parameter proj start =
    if mappedAll p path names nmap i n then
      «$block_projected_read_36$fuel» (m := Option) fuel ri ji jb rb inst stop nmap p parameter proj start
    else some (18446744073709551615 : UInt64) := by
  induction n generalizing i with
  | zero =>
    simp [mappedCost,mappedAll,«$block_projected_read_34$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    cases eq : mappedEqual p path names nmap i
    · simp only [mappedCost,mappedAll,eq,Bool.false_and,Bool.false_eq_true,ite_false]
      rw [«$block_projected_read_34$fuel»]
      simp only [hlt,decide_true,ite_true]
      rw [«$block_projected_read_35$fuel»]
      have ne : (nmap[(w (u32_at names i.toUInt64)).toNat]? != some («Program::path_name» p path i.toUInt64)) = true := by
        simpa [mappedEqual] using eq
      simp only [ne,ite_true]
      rw [«$block_projected_read_37$fuel»]
      rfl
    · simp only [mappedCost,mappedAll,eq,Bool.true_and,ite_true]
      have fEq : fuel+(mappedCost p path names nmap (i+1) n+5) = fuel+mappedCost p path names nmap (i+1) n+5 := by omega
      rw [fEq,«$block_projected_read_34$fuel»]
      simp only [hlt,decide_true,ite_true]
      rw [«$block_projected_read_35$fuel»]
      have ne : (nmap[(w (u32_at names i.toUInt64)).toNat]? != some («Program::path_name» p path i.toUInt64)) = false := by
        simpa [mappedEqual] using eq
      simp only [ne,Bool.false_eq_true,ite_false]
      rw [«$block_projected_read_38$fuel»,«$block_projected_read_39$fuel»,«$block_projected_read_41$fuel»]
      change «$block_projected_read_34$fuel» (m := Option) (fuel+mappedCost p path names nmap (i+1) n)
        (i.toUInt64+1) (i+(n+1)).toUInt64 ri ji jb rb inst path names stop nmap p parameter proj start = _
      rw [step,next,ih (i+1) hf]

theorem mapped_all_components (p : Program) (path : UInt64) (names nmap : Array UInt32) (i n : Nat) :
    mappedAll p path names nmap i n = true ↔
      ∀ k ∈ List.range' i n,
        nmap[(w (u32_at names k.toUInt64)).toNat]? = some («Program::path_name» p path k.toUInt64) := by
  induction n generalizing i with
  | zero => simp [mappedAll]
  | succ n ih =>
    rw [mappedAll,Bool.and_eq_true,ih]
    simp [mappedEqual,List.range'_succ]


theorem projected_read_guard_refuses (p : Program) (proj : Projections) (parameter : UInt64)
    (ri rb found : UInt64) (inst : InstRow) (stop start : UInt64) (nmap : Array UInt32)
    (fuel : Nat)
    (bad : found ≠ 18446744073709551615 ∨
      «Program::op» p (add inst.a 2) ≠ 1 ∨
      «Program::op» p (add inst.a 3) ≠ path_count proj parameter) :
    «$block_projected_read_12$fuel» (m := Option) (fuel+6)
      ri rb found inst stop nmap p parameter proj start =
    some (18446744073709551615 : UInt64) := by
  rw [«$block_projected_read_12$fuel»]
  by_cases duplicate : found = 18446744073709551615
  · simp only [duplicate,bne_self_eq_false,Bool.false_eq_true,ite_false]
    rw [«$block_projected_read_15$fuel»]
    by_cases pass : «Program::op» p (add inst.a 2) = 1
    · have wrongCount : «Program::op» p (add inst.a 3) ≠ path_count proj parameter := by
        rcases bad with h | h | h
        · contradiction
        · contradiction
        · exact h
      change «$block_projected_read_16$fuel» (m := Option) (fuel+4) ri rb inst (path_count proj parameter)
        stop nmap p parameter proj start («Program::op» p (add inst.a 2) != 1) = _
      simp only [pass,bne_self_eq_false]
      rw [«$block_projected_read_16$fuel»,«$block_projected_read_18$fuel»]
      simp only [bne_iff_ne.mpr wrongCount]
      rw [«$block_projected_read_19$fuel»,«$block_projected_read_20$fuel»]
      rfl
    · change «$block_projected_read_16$fuel» (m := Option) (fuel+4) ri rb inst (path_count proj parameter)
        stop nmap p parameter proj start («Program::op» p (add inst.a 2) != 1) = _
      simp only [bne_iff_ne.mpr pass]
      rw [«$block_projected_read_16$fuel»,«$block_projected_read_17$fuel»,
        «$block_projected_read_19$fuel»,«$block_projected_read_20$fuel»]
      rfl
  · simp only [bne_iff_ne.mpr duplicate,ite_true]
    rw [«$block_projected_read_14$fuel»,«$block_projected_read_16$fuel»,«$block_projected_read_17$fuel»,
      «$block_projected_read_19$fuel»,«$block_projected_read_20$fuel»]
    rfl

theorem projected_read_guard_admits (p : Program) (proj : Projections) (parameter : UInt64)
    (ri rb : UInt64) (inst : InstRow) (stop start : UInt64) (nmap : Array UInt32)
    (fuel : Nat)
    (pass : «Program::op» p (add inst.a 2) = 1)
    (count : «Program::op» p (add inst.a 3) = path_count proj parameter) :
    «$block_projected_read_12$fuel» (m := Option) (fuel+7)
      ri rb (18446744073709551615 : UInt64) inst stop nmap p parameter proj start =
    «$block_projected_read_24$fuel» (m := Option) fuel ri 0 (path_count proj parameter) rb inst stop nmap p parameter proj start := by
  rw [«$block_projected_read_12$fuel»]
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [«$block_projected_read_15$fuel»]
  change «$block_projected_read_16$fuel» (m := Option) (fuel+5) ri rb inst (path_count proj parameter)
    stop nmap p parameter proj start («Program::op» p (add inst.a 2) != 1) = _
  simp only [pass,bne_self_eq_false]
  rw [«$block_projected_read_16$fuel»,«$block_projected_read_18$fuel»]
  simp only [count,bne_self_eq_false]
  rw [«$block_projected_read_19$fuel»,«$block_projected_read_21$fuel»,«$block_projected_read_22$fuel»]
  rfl

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.declared_path_loop
#print axioms Vesper.CanonicalProjection.declared_path_replay
#print axioms Vesper.CanonicalProjection.declared_symbols_order
#print axioms Vesper.CanonicalProjection.mapped_component_scan
#print axioms Vesper.CanonicalProjection.mapped_all_components
#print axioms Vesper.CanonicalProjection.projected_read_guard_refuses
#print axioms Vesper.CanonicalProjection.projected_read_guard_admits

