import EqActualCheckedLow
import EqCommonIndexedSwapGoals
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Real checked low Eq producer. Its source check reads the exact
-- same actual arrays and output as the certificate trace; the
-- literal and reflexive shortcuts were genuinely declined.
structure CheckedLowProducer (g : Builder) (valuation : WireTruth)
    (left right : Array UInt64) (wire : UInt64) where
  n : Nat
  checkedGraph : Builder
  literalMiss : «literal_predicate$fuel» (m:=Option) (n+24) g.inputs g.left g.right left right false=some Option.none
  reflexiveMiss : «reflexive_predicate$fuel» (m:=Option) (n+18) g.inputs g.left g.right left right false=some Option.none
  built : «equal$fuel» (m:=Option) (n+7) g left right=some (some wire,checkedGraph)
  checkRead : «check_equal$fuel» (m:=Option) (n+3) checkedGraph.inputs checkedGraph.left checkedGraph.right left right wire=some true
  certificate : CheckedLowEq checkedGraph valuation left right wire

theorem actual_checked_low_producer_run {g valuation left right wire}
    (trace : CheckedLowProducer g valuation left right wire) :
    «words_equal$fuel» (m:=Option) (trace.n+31) g left right=
      some (some wire,(record trace.checkedGraph RangeOp.WordEquality left right (unit_clause wire)).2) := by
  have bound: left.size.toUInt64≤64:=by
    exact UInt64.le_iff_toNat_le.mpr (by
      have h:=trace.certificate.width
      exact Nat.le_of_not_gt (fun bad=>h (UInt64.lt_iff_toNat_lt.mpr bad)))
  exact actual_words_equal_low (trace.n+28) bound
    (actual_predicate_checked_eq trace.n trace.literalMiss trace.reflexiveMiss trace.built trace.checkRead)
#print axioms actual_checked_low_producer_run

-- Actual selected source terms plus actual checked producer followed
-- by held conjunction (including its real rewrite branch). The
-- final graph and arena are shared, with explicit prefix witnesses.
structure FinalLowEqGoal (p : Prover) (valuation : WireTruth)
    (lhs rhs : Val) where
  left : Term
  right : Term
  checkedWire : UInt64
  defined : UInt64
  held : UInt64
  leftRead : FinalTermRead p lhs left
  rightRead : FinalTermRead p rhs right
  checkedStart : Builder
  producer : CheckedLowProducer checkedStart valuation left.bits right.bits checkedWire
  holdStart : Builder
  holdEnd : Builder
  holdFuel : Nat
  hold : ActualConjunction holdStart defined checkedWire held holdEnd holdFuel
  checkedPrefix : GatePrefix producer.checkedGraph p.ctx.g
  holdStartPrefix : GatePrefix holdStart p.ctx.g
  holdEndPrefix : GatePrefix holdEnd p.ctx.g
  checkedWireLegal : checkedWire≥2
  falseRows : ∀ z, false_wire holdStart.inputs holdStart.left holdStart.right=some z→ActualFalseRow holdStart z

theorem actual_low_goal_source_values {p valuation lhs rhs}
    (trace : FinalLowEqGoal p valuation lhs rhs)
    (valid : GateValuation p.ctx.g valuation)
    (sat : valuation trace.held=true) :
    sourceWord valuation p lhs=sourceWord valuation p rhs := by
  have held:=actual_conjunction_final_meaning trace.hold trace.holdStartPrefix trace.holdEndPrefix
    valid trace.checkedWireLegal trace.falseRows
  rw [sat] at held
  have components : valuation trace.defined=true ∧ valuation trace.checkedWire=true:=by simpa using held.symm
  have same:=actual_checked_low_word_meaning trace.producer.certificate trace.checkedPrefix valid components.2
  rw [final_term_value trace.leftRead,final_term_value trace.rightRead]
  change some (wordValue valuation trace.left.bits)=some (wordValue valuation trace.right.bits)
  exact congrArg some same
#print axioms actual_low_goal_source_values

end Vesper.EqActual
