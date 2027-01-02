import EqCommonReflexive
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- The actual literal shortcut declines a fresh nonconstant first bit.
-- For width >64 it declines before reading any bit. No arbitrary
-- solver interpretation is needed for this branch fact.
theorem actual_nonliteral_loop_miss {a : Array UInt64} {z w : UInt64}
    (n : Nat) (nonempty : (0:UInt64)<a.size.toUInt64)
    (first : a[0]?=some w) (notZero : w≠z) (notOne : w≠c_negate z) :
    «$block_word_from_literals_8$fuel» (m:=Option) (n+7) 0 a.size.toUInt64 0 a z =
      some Option.none := by
  simp [«$block_word_from_literals_8$fuel»,nonempty,«$block_word_from_literals_9$fuel»,
    first,«$block_word_from_literals_12$fuel»,«$block_word_from_literals_11$fuel»,
    notOne,«$block_word_from_literals_16$fuel»,notZero,«$block_word_from_literals_18$fuel»]
#print axioms actual_nonliteral_loop_miss

theorem actual_nonliteral_word_miss {a : Array UInt64} {z w : UInt64}
    (n : Nat) (nonempty : (0:UInt64)<a.size.toUInt64)
    (first : a[0]?=some w) (notZero : w≠z) (notOne : w≠c_negate z) :
    «word_from_literals$fuel» (m:=Option) (n+13) a z=some Option.none := by
  have nz:a.size.toUInt64≠0:=by intro h; rw [h] at nonempty; exact (by decide : ¬(0:UInt64)<0) nonempty
  by_cases wide : a.size.toUInt64>64
  · simp [«word_from_literals$fuel»,nz,wide]
  · simp only [«word_from_literals$fuel»,«$block_word_from_literals_0$fuel»,nz,
      beq_iff_eq,ite_false,«$block_word_from_literals_2$fuel»,wide,decide_false,
      «$block_word_from_literals_3$fuel»,Bool.false_eq_true,«$block_word_from_literals_5$fuel»,
      «$block_word_from_literals_6$fuel»]
    exact actual_nonliteral_loop_miss n nonempty first notZero notOne
#print axioms actual_nonliteral_word_miss

theorem actual_literal_first_miss {g : Builder} {a b : Array UInt64} {z : UInt64}
    (n : Nat) (zeroRead : false_wire g.inputs g.left g.right=some z)
    (miss : «word_from_literals$fuel» (m:=Option) (n+1) a z=some Option.none) :
    «literal_predicate$fuel» (m:=Option) (n+5) g.inputs g.left g.right a b false=
      some Option.none := by
  simp [«literal_predicate$fuel»,zeroRead,miss]
#print axioms actual_literal_first_miss

-- The normally emitted wrapper records the actual equality certificate.
-- A reflexive raw proof has no additional gate but may append a record.
theorem actual_predicate_eq_record {g q : Builder} {a b : Array UInt64} {w : UInt64}
    (n : Nat)
    (read : «reduced_predicate$fuel» (m:=Option) (n+4) g a b false=
      some (some w,q)) :
    «predicate$fuel» (m:=Option) (n+6) g a b false=
      some (some w,(record q RangeOp.WordEquality a b (unit_clause w)).2) := by
  simp [«predicate$fuel»,read]
#print axioms actual_predicate_eq_record

end Vesper.EqActual
