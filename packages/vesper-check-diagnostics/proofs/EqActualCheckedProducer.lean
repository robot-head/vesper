import EqCommonLiteralRecord
import EqWords
import EqEventReached
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- The actual original Eq raw fallback first declines the reflexive
-- shortcut, then calls actual equal builder and actual check_equal.
-- A successful actual check, not the untrusted builder, is the
-- source boundary for the checked bit semantics.
theorem actual_raw_checked_eq {g q : Builder} {a b : Array UInt64} {wire : UInt64}
    (n : Nat)
    (miss : «reflexive_predicate$fuel» (m:=Option) (n+18) g.inputs g.left g.right a b false=some Option.none)
    (built : «equal$fuel» (m:=Option) (n+7) g a b=some (some wire,q))
    (checked : «check_equal$fuel» (m:=Option) (n+3) q.inputs q.left q.right a b wire=some true) :
    «raw_predicate$fuel» (m:=Option) (n+20) g a b false=some (some wire,q) := by
  simp [«raw_predicate$fuel»,miss,built,checked]
#print axioms actual_raw_checked_eq

theorem actual_predicate_checked_eq {g q : Builder} {a b : Array UInt64} {wire : UInt64}
    (n : Nat)
    (literalMiss : «literal_predicate$fuel» (m:=Option) (n+24) g.inputs g.left g.right a b false=some Option.none)
    (reflexiveMiss : «reflexive_predicate$fuel» (m:=Option) (n+18) g.inputs g.left g.right a b false=some Option.none)
    (built : «equal$fuel» (m:=Option) (n+7) g a b=some (some wire,q))
    (checked : «check_equal$fuel» (m:=Option) (n+3) q.inputs q.left q.right a b wire=some true) :
    «predicate$fuel» (m:=Option) (n+28) g a b false=
      some (some wire,(record q RangeOp.WordEquality a b (unit_clause wire)).2) := by
  have raw:=actual_raw_checked_eq n reflexiveMiss built checked
  have reduced:=actual_reduced_raw_eq (n+20) literalMiss raw
  exact actual_predicate_eq_record (n+22) reduced
#print axioms actual_predicate_checked_eq

end Vesper.EqActual
