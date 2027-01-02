import EqXor
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def diffLoop (g : Builder) (a b : Array UInt64) (i prior : UInt64) (fuel : Nat) :=
  «$block_different_wire_5$fuel» (m:=Option) fuel i a.size.toUInt64 prior a b g.inputs g.left g.right

structure DiffStep (g : Builder) (valuation : UInt64→Bool) (a b : Array UInt64)
    (i prior next : UInt64) (fuel : Nat) : Type where
  bit : UInt64
  xRun : «xor_gate$fuel» (m:=Option) (fuel+5) g.inputs g.left g.right («at» a i) («at» b i)=some bit
  xMeaning : valuation bit=(valuation («at» a i) != valuation («at» b i))
  bitNonzero : bit≠0
  orRun : «or_gate$fuel» (m:=Option) (fuel+3) g.inputs g.left g.right prior bit=some next
  orMeaning : valuation next=(valuation prior || valuation bit)
  nextNonzero : next≠0

-- The step is exactly the original source loop body, including both
-- missing-gate early guards. Result and wire meaning come from the
-- actual checked gate computations, not an assumed equality result.
theorem actual_diff_step {g valuation a b i prior next n}
    (inside : i<a.size.toUInt64) (step : DiffStep g valuation a b i prior next n) :
    diffLoop g a b i prior (n+7)=diffLoop g a b (i+1) next n := by
  unfold diffLoop
  simp only [«$block_different_wire_5$fuel»,inside,decide_true,ite_true,
    «$block_different_wire_6$fuel»,step.xRun,Bind.bind,Option.bind,beq_iff_eq,
    step.bitNonzero,ite_false,«$block_different_wire_9$fuel»,«$block_different_wire_10$fuel»,
    step.orRun,step.nextNonzero,«$block_different_wire_13$fuel»,
    «$block_different_wire_14$fuel»,«$block_different_wire_16$fuel»]
#print axioms actual_diff_step

theorem actual_diff_exit {g : Builder} {a b : Array UInt64} {i prior : UInt64} (n : Nat)
    (outside : ¬i<a.size.toUInt64) :
    diffLoop g a b i prior (n+2)=some prior := by
  simp [diffLoop,«$block_different_wire_5$fuel»,outside]
#print axioms actual_diff_exit

inductive DiffSuffix (g : Builder) (valuation : UInt64→Bool) (a b : Array UInt64) :
    UInt64→UInt64→UInt64→Nat→List (UInt64×UInt64)→Prop
| done {i prior : UInt64} (outside : ¬i<a.size.toUInt64) (n : Nat) :
    DiffSuffix g valuation a b i prior prior (n+2) []
| next {i prior next out : UInt64} {n : Nat} {rows : List (UInt64×UInt64)}
    (inside : i<a.size.toUInt64) (step : DiffStep g valuation a b i prior next n)
    (rest : DiffSuffix g valuation a b (i+1) next out n rows) :
    DiffSuffix g valuation a b i prior out (n+7) ((«at» a i,«at» b i)::rows)

theorem actual_diff_suffix {g valuation a b i prior out fuel rows}
    (trace : DiffSuffix g valuation a b i prior out fuel rows)
    {priorRows : List (UInt64×UInt64)} (meaning : DiffRead g valuation priorRows prior) :
    diffLoop g a b i prior fuel=some out ∧ DiffRead g valuation (priorRows++rows) out := by
  induction trace generalizing priorRows with
  | done outside n =>
    exact ⟨actual_diff_exit n outside,by simpa using meaning⟩
  | next inside step rest ih =>
    rw [actual_diff_step inside step]
    have stepMeaning:=DiffRead.next meaning step.xMeaning step.orMeaning
    have result:=ih stepMeaning
    exact ⟨result.1,by simpa [List.append_assoc] using result.2⟩
#print axioms actual_diff_suffix

theorem actual_diff_first {g : Builder} {a b : Array UInt64} {first out : UInt64} {n : Nat}
    (firstRun : «xor_gate$fuel» (m:=Option) (n+2) g.inputs g.left g.right («at» a 0) («at» b 0)=some first)
    (nonzero : first≠0) (rest : diffLoop g a b 1 first n=some out) :
    «different_wire$fuel» (m:=Option) (n+4) g.inputs g.left g.right a b=some out := by
  simp [«different_wire$fuel»,firstRun,nonzero]
  exact rest
#print axioms actual_diff_first

theorem actual_different_wire {g valuation a b first out n rows}
    (firstRun : «xor_gate$fuel» (m:=Option) (n+2) g.inputs g.left g.right («at» a 0) («at» b 0)=some first)
    (firstMeaning : valuation first=(valuation («at» a 0) != valuation («at» b 0)))
    (nonzero : first≠0)
    (trace : DiffSuffix g valuation a b 1 first out n rows) :
    «different_wire$fuel» (m:=Option) (n+4) g.inputs g.left g.right a b=some out ∧
    DiffRead g valuation ((«at» a 0,«at» b 0)::rows) out := by
  have h:=actual_diff_suffix trace (DiffRead.first _ _ _ firstMeaning)
  exact ⟨actual_diff_first firstRun nonzero h.1,by simpa using h.2⟩
#print axioms actual_different_wire

-- Actual check_equal source guards include nonempty equal widths at
-- most64, and valid_words on the real output-inserted word. The final
-- computation compares the nonzero difference complement.
theorem actual_check_equal_tail {g : Builder} {a b : Array UInt64} {different output : UInt64}
    (n : Nat) (read : «different_wire$fuel» (m:=Option) (n+2) g.inputs g.left g.right a b=some different)
    (known : different≠0) :
    «$block_check_equal_16$fuel» (m:=Option) (n+3) a b g.inputs g.left output g.right=
      some (c_negate different==output) := by
  simp [read,known]
#print axioms actual_check_equal_tail

theorem actual_check_equal_prefix {g : Builder} {a b : Array UInt64} {output : UInt64} (n : Nat)
    (nonempty : a.size.toUInt64≠0) (width : ¬(64:UInt64)<a.size.toUInt64)
    (equalWidth : a.size=b.size) (inBounds : 0<a.size)
    (valid : «valid_words$fuel» (m:=Option) (n+2) g.inputs g.left g.right a b
      (a.setIfInBounds 0 output)=some true) :
    «check_equal$fuel» (m:=Option) (n+11) g.inputs g.left g.right a b output=
      «$block_check_equal_16$fuel» (m:=Option) n a b g.inputs g.left output g.right := by
  have nonemptyB : b.size.toUInt64≠0:=by simpa [←equalWidth] using nonempty
  have widthB : ¬(64:UInt64)<b.size.toUInt64:=by simpa [←equalWidth] using width
  have notEmptyB : b≠#[]:=by
    intro eq
    have zero : b.size=0:=by rw [eq]; rfl
    omega
  simp [«check_equal$fuel»,nonempty,width,equalWidth,inBounds,valid,nonemptyB,widthB,notEmptyB]
#print axioms actual_check_equal_prefix


theorem diff_suffix_covers {g valuation a b i prior out fuel rows}
    (trace : DiffSuffix g valuation a b i prior out fuel rows)
    (bounded : a.size<2^64) :
    ∀ k : UInt64, i≤k → k.toNat<a.size → («at» a k,«at» b k)∈rows := by
  have boundNat : a.size.toUInt64.toNat=a.size:=by
    change a.size%2^64=a.size
    exact Nat.mod_eq_of_lt bounded
  induction trace with
  | @done i prior outside n =>
    intro k greater within
    have ik:=UInt64.le_iff_toNat_le.mp greater
    have h:=UInt64.lt_iff_toNat_lt.mpr (show i.toNat<a.size.toUInt64.toNat by omega)
    exact False.elim (outside h)
  | @next i prior next out n rows inside step rest ih =>
    intro k greater within
    by_cases same:k=i
    · subst k
      simp
    · have lower:i.toNat<k.toNat:=by
        have h:=UInt64.le_iff_toNat_le.mp greater
        have ne:i.toNat≠k.toNat:=fun eq=>same (UInt64.toNat_inj.mp eq.symm)
        omega
      have nextNat:(i+1).toNat=i.toNat+1:=by
        rw [UInt64.toNat_add]
        have h:=k.toNat_lt
        change (i.toNat+1)%2^64=i.toNat+1
        exact Nat.mod_eq_of_lt (by omega)
      have key : i+1≤k:=UInt64.le_iff_toNat_le.mpr (by omega)
      exact List.mem_cons_of_mem _ (ih k key within)
#print axioms diff_suffix_covers

theorem actual_checked_equal_meaning {g : Builder} {valuation : UInt64→Bool}
    {a b : Array UInt64} {first different output : UInt64} {n : Nat} {rows : List (UInt64×UInt64)}
    (meaning : GateValuation g valuation)
    (nonempty : a.size.toUInt64≠0) (width : ¬(64:UInt64)<a.size.toUInt64)
    (equalWidth : a.size=b.size) (inBounds : 0<a.size) (bounded : a.size<2^64)
    (valid : «valid_words$fuel» (m:=Option) (n+7) g.inputs g.left g.right a b
      (a.setIfInBounds 0 output)=some true)
    (firstRun : «xor_gate$fuel» (m:=Option) (n+2) g.inputs g.left g.right («at» a 0) («at» b 0)=some first)
    (firstMeaning : valuation first=(valuation («at» a 0) != valuation («at» b 0)))
    (firstNonzero : first≠0) (diffValid : different≥2)
    (trace : DiffSuffix g valuation a b 1 first different n rows)
    (accepted : «check_equal$fuel» (m:=Option) (n+16) g.inputs g.left g.right a b output=some true)
    (goal : valuation output=true) :
    ∀ k : UInt64, k.toNat<a.size → valuation («at» a k)=valuation («at» b k) := by
  have diff:=actual_different_wire firstRun firstMeaning firstNonzero trace
  have nz:different≠0:=by intro eq; subst different; exact (by decide : ¬(0:UInt64)≥2) diffValid
  rw [actual_check_equal_prefix (n+5) nonempty width equalWidth inBounds valid,
      actual_check_equal_tail (n+2) diff.1 nz] at accepted
  have outputEq : output=different ^^^ 1:=by
    have h:=beq_iff_eq.mp (Option.some.inj accepted)
    rw [c_negate_xor] at h
    exact h.symm
  have checked:=checked_eq_meaning meaning diff.2 diffValid outputEq
  have all:=checked.mp goal
  intro k within
  by_cases zero:k=0
  · subst k
    exact all («at» a 0,«at» b 0) List.mem_cons_self
  · have gt : (1:UInt64)≤k:=by
      apply UInt64.le_iff_toNat_le.mpr
      have nz:k.toNat≠0:=fun eq=>zero (UInt64.toNat_inj.mp eq)
      change 1≤k.toNat
      omega
    exact all _ (List.mem_cons_of_mem _ (diff_suffix_covers trace bounded k gt within))
#print axioms actual_checked_equal_meaning

end Vesper.EqActual
