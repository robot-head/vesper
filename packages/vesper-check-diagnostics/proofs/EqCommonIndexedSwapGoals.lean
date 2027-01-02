import EqCommonArenaWord
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

-- Both recorded goals must refer to actual terms read from the one
-- final caller arena. An earlier term read may be transported only
-- using an independently verified actual write-prefix witness.
structure FinalTermRead (p : Prover) (v : Val) (t : Term) : Prop where
  kind : v.kind=1
  run : ∃ n : Nat, «term_of$fuel» (m:=Option) (n+5*v.width.toNat+10) p v=some (some t)

theorem final_term_value {p : Prover} {v : Val} {t : Term}
    (read : FinalTermRead p v t) (valuation : WireTruth) :
    sourceWord valuation p v=some (termWord valuation t) := by
  obtain ⟨n,run⟩:=read.run
  exact actual_term_word read.kind run valuation
#print axioms final_term_value

-- This is a theorem interface for a real source Eq trace. Its
-- proof fields are not presumed numeric swap or a solver theorem:
-- low/high equality proof traces must be supplied by the actual
-- emitted certificate checker, and satisfaction by one sound
-- reached valuation of the final graph.
structure FinalEqTrace (p : Prover) (valuation : WireTruth)
    (lhs rhs : Val) (goal held defined : UInt64) where
  lt : Term
  rt : Term
  lhsRead : FinalTermRead p lhs lt
  rhsRead : FinalTermRead p rhs rt
  width : lt.bits.size=rt.bits.size
  checkedBits : valuation goal=true→
    ∀ i<lt.bits.size,valuation (lt.bits[i]?.getD 0)=valuation (rt.bits[i]?.getD 0)
  heldRead : AndRead p.ctx.g defined goal held

theorem final_eq_source_values {p : Prover} {valuation : WireTruth}
    {lhs rhs : Val} {goal held defined : UInt64}
    (trace : FinalEqTrace p valuation lhs rhs goal held defined)
    (valid : GateValuation p.ctx.g valuation) (satisfied : valuation held=true) :
    sourceWord valuation p lhs=sourceWord valuation p rhs := by
  have holds:=held_goal_components valid trace.heldRead satisfied
  have same:=same_bits_same_word trace.width (trace.checkedBits holds.2)
  rw [final_term_value trace.lhsRead,final_term_value trace.rhsRead]
  change some (wordValue valuation trace.lt.bits)=some (wordValue valuation trace.rt.bits)
  exact congrArg some same
#print axioms final_eq_source_values

-- The source rows are the formal old argument records and the two
-- actual renewed publication descriptors. The old index order is
-- explicit at this boundary, not guessed from lexical names/offsets.
-- In a later source inversion these records are derived from actual
-- prepare/publish blocks, not from an assumed desired result.
structure IndexedSwapGoals (p : Prover) (valuation : WireTruth)
    (old : Array Local) (renewed0 renewed1 : Val) where
  old0 : Local
  old1 : Local
  oldRead0 : old[0]?=some old0
  oldRead1 : old[1]?=some old1
  goal0 : UInt64
  goal1 : UInt64
  held0 : UInt64
  held1 : UInt64
  def0 : UInt64
  def1 : UInt64
  first : FinalEqTrace p valuation renewed0 old1.val goal0 held0 def0
  second : FinalEqTrace p valuation renewed1 old0.val goal1 held1 def1

theorem indexed_swap_source_values {p : Prover} {valuation : WireTruth} {old : Array Local}
    {renewed0 renewed1 : Val} (trace : IndexedSwapGoals p valuation old renewed0 renewed1)
    (valid : GateValuation p.ctx.g valuation)
    (reached0 : valuation trace.held0=true) (reached1 : valuation trace.held1=true) :
    sourceWord valuation p renewed0=sourceWord valuation p trace.old1.val ∧
    sourceWord valuation p renewed1=sourceWord valuation p trace.old0.val :=
  ⟨final_eq_source_values trace.first valid reached0,
   final_eq_source_values trace.second valid reached1⟩
#print axioms indexed_swap_source_values

end Vesper.EqActual
