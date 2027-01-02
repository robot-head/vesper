import EqDiff
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Actual source reflexive check on the equality arm, not a guessed
-- shortcut result. The loop bounds are finite UInt64 source bounds.
def reflexiveLoop (g : Builder) (a : Array UInt64) (i bound : UInt64) (fuel : Nat) :=
  «$block_reflexive_predicate_19$fuel» (m:=Option) fuel i bound a a g.inputs g.left false g.right

theorem actual_reflexive_step {g : Builder} {a : Array UInt64} {i bound : UInt64}
    (n : Nat) (inside : i<bound) :
    reflexiveLoop g a i bound (n+5)=reflexiveLoop g a (i+1) bound n := by
  simp only [reflexiveLoop,«$block_reflexive_predicate_19$fuel»,inside,decide_true,ite_true,
    «$block_reflexive_predicate_20$fuel»,bne_iff_ne,ne_self_iff_false,ite_false,
    «$block_reflexive_predicate_23$fuel»,«$block_reflexive_predicate_24$fuel»,
    «$block_reflexive_predicate_26$fuel»]
#print axioms actual_reflexive_step

theorem actual_reflexive_end {g : Builder} {a : Array UInt64} {i bound z : UInt64}
    (n : Nat) (outside : ¬i<bound)
    (zeroRead : false_wire g.inputs g.left g.right=some z) :
    reflexiveLoop g a i bound (n+6)=some (some (c_negate z)) := by
  simp [reflexiveLoop,«$block_reflexive_predicate_19$fuel»,outside,zeroRead]
#print axioms actual_reflexive_end

theorem actual_reflexive_loop {g : Builder} {a : Array UInt64} {i bound z : UInt64}
    {count : Nat} (n : Nat) (interval : i.toNat+count=bound.toNat)
    (zeroRead : false_wire g.inputs g.left g.right=some z) :
    reflexiveLoop g a i bound (n+5*count+6)=some (some (c_negate z)) := by
  induction count generalizing i with
  | zero =>
    have eq:i=bound:=UInt64.toNat_inj.mp (by simpa using interval)
    subst i
    simpa using actual_reflexive_end (g:=g) (a:=a) n
      (show ¬bound<bound from fun h=>Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h)) zeroRead
  | succ k ih =>
    have inside:i<bound:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:(i+1).toNat+k=bound.toNat:=by
      rw [UInt64.toNat_add]
      have h:=bound.toNat_lt
      change (i.toNat+1)%2^64+k=bound.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have fuelEq:n+5*(k+1)+6=(n+5*k+6)+5:=by omega
    rw [fuelEq,actual_reflexive_step _ inside]
    exact ih next
#print axioms actual_reflexive_loop

theorem actual_reflexive_equal {g : Builder} {a : Array UInt64} {z : UInt64}
    (n : Nat) (sizeBound : a.size<2^64)
    (valid : «valid_words$fuel» (m:=Option) (n+5*a.size+10) g.inputs g.left g.right a a a=some true)
    (zeroRead : false_wire g.inputs g.left g.right=some z) :
    «reflexive_predicate$fuel» (m:=Option) (n+5*a.size+12) g.inputs g.left g.right a a false=
      some (some (c_negate z)) := by
  simp only [«reflexive_predicate$fuel»,«$block_reflexive_predicate_0$fuel»,valid,
    Bind.bind,Option.bind,Bool.not_true,Bool.false_eq_true,ite_false,
    «$block_reflexive_predicate_2$fuel»,«$block_reflexive_predicate_3$fuel»,
    «$block_reflexive_predicate_6$fuel»,«$block_reflexive_predicate_7$fuel»]
  exact actual_reflexive_loop (g:=g) (a:=a) (i:=0) (bound:=a.size.toUInt64) (count:=a.size) n
    (by change 0+a.size=a.size%2^64; rw [Nat.mod_eq_of_lt sizeBound]; omega) zeroRead
#print axioms actual_reflexive_equal

-- Actual raw predicate returns the result of its reflexive certificate
-- without adding a graph gate. Literal and reduced wrappers distinct.
theorem actual_raw_reflexive {g : Builder} {a : Array UInt64} {wire : UInt64} (n : Nat)
    (read : «reflexive_predicate$fuel» (m:=Option) (n+1) g.inputs g.left g.right a a false=
      some (some wire)) :
    «raw_predicate$fuel» (m:=Option) (n+3) g a a false=some (some wire,g) := by
  simp [«raw_predicate$fuel»,read]
#print axioms actual_raw_reflexive

theorem actual_reduced_raw_eq {g q : Builder} {a b : Array UInt64} {wire : UInt64} (n : Nat)
    (literalMiss : «literal_predicate$fuel» (m:=Option) (n+4) g.inputs g.left g.right a b false=
      some Option.none)
    (rawRead : «raw_predicate$fuel» (m:=Option) n g a b false=some (some wire,q)) :
    «reduced_predicate$fuel» (m:=Option) (n+6) g a b false=some (some wire,q) := by
  simp [«reduced_predicate$fuel»,literalMiss,rawRead]
#print axioms actual_reduced_raw_eq

-- Actual caller/callee source literals are not inferred from a
-- descriptor ID. A false gate and polarity make this exact returned
-- reflexive wire true in the actual graph interpretation.
theorem actual_reflexive_wire_true {g : Builder} {valuation : UInt64→Bool} {z wire : UInt64}
    (valid : GateValuation g valuation) (zValid : z≥2)
    (zFalse : valuation z=false) (wireRead : wire=c_negate z) : valuation wire=true := by
  rw [wireRead,c_negate_xor,valid.polarity z zValid,zFalse]
  rfl
#print axioms actual_reflexive_wire_true

end Vesper.EqActual
