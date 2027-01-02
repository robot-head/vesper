import EqGateMeaning
namespace Vesper.EqActual
open Vesper

-- The actual initial contradiction gate is constructed from one
-- input and its opposite. This gives falsity under a legal graph
-- valuation, without an externally supplied numeric false wire.
theorem contradiction_gate_false {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {input out : UInt64}
    (inputValid : input≥2)
    (left : g.left[0]?=some input)
    (right : g.right[0]?=some (input ^^^ 1))
    (outWire : out=(g.inputs+1)*2) :
    valuation out=false := by
  rw [outWire]
  have h:=valid.gate 0 input (input ^^^ 1) left right
  change valuation ((g.inputs+0+1)*2)=(valuation input && valuation (input ^^^ 1)) at h
  rw [valid.polarity input inputValid] at h
  cases q:valuation input
  · simpa [q] using h
  · simpa [q] using h
#print axioms contradiction_gate_false

-- Source words are valuations of the actual ordered wire array, not
-- values of symbolic descriptor offsets. This fold is also the
-- semantic connection to scalar source arithmetic under the real
-- unsigned type width premises.
def wordValue (valuation : UInt64→Bool) (bits : Array UInt64) : Nat :=
  (List.range bits.size).foldl
    (fun acc i=>acc+if valuation (bits[i]?.getD 0) then 2^i else 0) 0

theorem fold_bits_congr (xs : List Nat) (a b : Nat→Bool)
    (same : ∀ i ∈ xs, a i=b i) (init : Nat) :
    xs.foldl (fun acc i=>acc+if a i then 2^i else 0) init=
      xs.foldl (fun acc i=>acc+if b i then 2^i else 0) init := by
  induction xs generalizing init with
  | nil=>rfl
  | cons i xs ih =>
    simp only [List.foldl_cons]
    rw [same i (by simp)]
    exact ih (fun k hk=>same k (by simp [hk])) _
#print axioms fold_bits_congr

theorem same_bits_same_word {valuation : UInt64→Bool} {left right : Array UInt64}
    (width : left.size=right.size)
    (same : ∀ i<left.size,valuation (left[i]?.getD 0)=valuation (right[i]?.getD 0)) :
    wordValue valuation left=wordValue valuation right := by
  unfold wordValue
  rw [←width]
  exact fold_bits_congr _ _ _ (fun i hi=>same i (List.mem_range.mp hi)) _
#print axioms same_bits_same_word

-- Actual source words_equal handles 1..64 directly and 65..128
-- through two limbs with a final AND. This semantic theorem is
-- independent of the finite emitter fuel: actual limb bounds and
-- low/high reads must be established from the original functions.
theorem wide_bits_same_word {valuation : UInt64→Bool} {left right : Array UInt64}
    (width : left.size=right.size)
    (lo : ∀ i<64, i<left.size → valuation (left[i]?.getD 0)=valuation (right[i]?.getD 0))
    (hi : ∀ i, 64≤i → i<left.size → valuation (left[i]?.getD 0)=valuation (right[i]?.getD 0)) :
    wordValue valuation left=wordValue valuation right :=
  same_bits_same_word width (fun i bound=>if h:i<64 then lo i h bound else hi i (by omega) bound)
#print axioms wide_bits_same_word

-- The real source holds calls conjunction on defined and value.
-- The actual accepted source branch supplies the AndRead evidence
-- for that returned wire; satisfaction implies both operands hold.
theorem held_goal_components {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {defined goal held : UInt64}
    (conjunctionRead : AndRead g defined goal held)
    (holds : valuation held=true) :
    valuation defined=true ∧ valuation goal=true := by
  rw [and_read_meaning valid conjunctionRead] at holds
  simpa using holds
#print axioms held_goal_components

-- This does not assume that a solver returned true in a valid
-- model. For a real accepted nonquiet proof and actual reached
-- model, a separate soundResponse hypothesis is necessary.
theorem reached_proved_eq_words {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {left right : Array UInt64}
    {defined goal held : UInt64} (width : left.size=right.size)
    (eqBits : valuation goal=true →
      ∀ i<left.size, valuation (left[i]?.getD 0)=valuation (right[i]?.getD 0))
    (conjunctionRead : AndRead g defined goal held)
    (proved : Prop) (response : proved)
    (soundResponse : proved→valuation held=true) :
    valuation defined=true ∧ wordValue valuation left=wordValue valuation right := by
  have h:=held_goal_components valid conjunctionRead (soundResponse response)
  exact ⟨h.1,same_bits_same_word width (eqBits h.2)⟩
#print axioms reached_proved_eq_words

end Vesper.EqActual
