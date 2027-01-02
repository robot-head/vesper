import CalleeTermValuation
namespace Vesper.CalleeActual
open Vesper

-- Semantic interface only. The original production exit_check reads
-- current fr.locals[post.slot] and passes the ORIGINAL entry array to
-- check. The caller summary passes its actual OLD argument array to
-- assume_pred. The finite CalleeFull source projection does not
-- include the production SMT solver. In this interface, each operand
-- must be the actual term of the resolved binder or old argument,
-- and every interpretation fact below is explicitly supplied.
-- A word is read by real wire IDs, never by descriptor IDs.
def MeaningBits (valuation : WireTruth) (t : Term) : List Bool :=
  (List.range t.bits.size).map (fun i=>valuation (t.bits[i]?.getD 0))

def wordFromBits (bits : List Bool) : Nat :=
  (bits.zipIdx).foldl (fun acc item=>acc+if item.1 then 2^item.2 else 0) 0

-- Equality of equal-width actual wire bits implies equality of
-- unsigned words, independently of how the SAT encoding was built.
theorem actual_word_fold_congr (xs : List Nat) (a b : Nat→Bool)
    (same : ∀ i ∈ xs, a i=b i) (init : Nat) :
    xs.foldl (fun acc i=>acc+if a i then 2^i else 0) init=
      xs.foldl (fun acc i=>acc+if b i then 2^i else 0) init := by
  induction xs generalizing init with
  | nil=>rfl
  | cons i xs ih =>
    simp only [List.foldl_cons]
    rw [same i (by simp)]
    exact ih (fun k hk=>same k (by simp [hk])) _
#print axioms actual_word_fold_congr

theorem equal_actual_term_bits_words {valuation : WireTruth} {left right : Term}
    (width : left.bits.size=right.bits.size)
    (same : ∀ i<left.bits.size,
      valuation (left.bits[i]?.getD 0)=valuation (right.bits[i]?.getD 0)) :
    termWord valuation left=termWord valuation right := by
  unfold termWord
  rw [←width]
  exact actual_word_fold_congr _ _ _ (fun i hi=>same i (List.mem_range.mp hi)) _
#print axioms equal_actual_term_bits_words

-- The Eq goal must be the real encoded goal for the actual two
-- operands. Its bitwise interpretation in a real reachable solver
-- context is a SEPARATE semantic premise, not an extractor theorem.
structure EqMeaning (valuation : WireTruth) (left right : Term) where
  goal : UInt64
  width : left.bits.size=right.bits.size
  reachedTruth : valuation goal=true →
    ∀ i<left.bits.size, valuation (left.bits[i]?.getD 0)=valuation (right.bits[i]?.getD 0)

theorem true_actual_eq_words {valuation : WireTruth} {left right : Term}
    (meaning : EqMeaning valuation left right) (holds : valuation meaning.goal=true) :
    termWord valuation left=termWord valuation right :=
  equal_actual_term_bits_words meaning.width (meaning.reachedTruth holds)
#print axioms true_actual_eq_words

-- The postcondition transport is limited to an actual accepted Eq
-- in one reached context. 'proved' is the actual solver response
-- predicate (not fabricated evidence); soundResponse is an explicit
-- premise that must be established by the actual solver relation.
theorem accepted_actual_eq_words {valuation : WireTruth} {left right : Term}
    (meaning : EqMeaning valuation left right) (proved : Prop)
    (response : proved) (soundResponse : proved→valuation meaning.goal=true) :
    termWord valuation left=termWord valuation right :=
  true_actual_eq_words meaning (soundResponse response)
#print axioms accepted_actual_eq_words

-- The modular caller assumes an Eq goal constraining FRESH summary
-- wires. The old argument term must come from the actual source old
-- snapshot, not the already rewritten caller frame. The equality is
-- conditional on interpretation of the real reachable assumptions.
theorem actual_eq_post_transport {callee caller : WireTruth}
    {calleeNew calleeOld callerFresh callerOld : Term}
    (calleeMeaning : EqMeaning callee calleeNew calleeOld)
    (callerMeaning : EqMeaning caller callerFresh callerOld)
    (proved : Prop) (response : proved)
    (soundResponse : proved→callee calleeMeaning.goal=true)
    (reachedAssumption : caller callerMeaning.goal=true)
    (sameEntry : termWord callee calleeOld=termWord caller callerOld) :
    termWord callee calleeNew=termWord caller callerFresh := by
  rw [accepted_actual_eq_words calleeMeaning proved response soundResponse,
    true_actual_eq_words callerMeaning reachedAssumption]
  exact sameEntry
#print axioms actual_eq_post_transport

-- Two actual source contract Eq goals (a's post binder against old b,
-- b's post binder against old a). The source selector and term_of
-- witnesses must match these operands; no assertion equating symbolic
-- descriptor indices or cross-frame wires is used.
theorem actual_two_eq_post_swap {valuation : WireTruth}
    {freshA freshB oldA oldB : Term}
    (aMeaning : EqMeaning valuation freshA oldB)
    (bMeaning : EqMeaning valuation freshB oldA)
    (aReached : valuation aMeaning.goal=true)
    (bReached : valuation bMeaning.goal=true) :
    termWord valuation freshA=termWord valuation oldB ∧
      termWord valuation freshB=termWord valuation oldA :=
  ⟨true_actual_eq_words aMeaning aReached,true_actual_eq_words bMeaning bReached⟩
#print axioms actual_two_eq_post_swap

end Vesper.CalleeActual
