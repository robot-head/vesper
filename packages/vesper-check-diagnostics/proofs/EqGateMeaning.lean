import EqFull
namespace Vesper.EqActual
open Vesper

-- A valuation of the actual AIG wire IDs. It respects the graph's
-- real indexed AND-gate constraints and literal polarity. This is a
-- semantic premise about a valid interpretation of the graph, not
-- a claim that a SAT response is correct or that arbitrary values of
-- descriptor indices describe numeric input.
structure GateValuation (g : Builder) (value : UInt64→Bool) : Prop where
  polarity : ∀ wire, wire≥2 → value (wire ^^^ 1)= !value wire
  gate : ∀ i : UInt64, ∀ a b : UInt64,
    g.left[i.toNat]?=some a → g.right[i.toNat]?=some b →
    value ((g.inputs+i+1)*2)=(value a && value b)

-- The inverse of the actual emitted and_gate search will establish
-- this evidence, not postulate the semantic result. The record
-- contains real matched array indices, exact returned wire and the
-- idempotent special case.
inductive AndRead (g : Builder) (a b out : UInt64) : Prop
| same (same : a=b) (result : out=a) : AndRead g a b out
| row (i : UInt64) (ordered : (g.left[i.toNat]?=some a ∧ g.right[i.toNat]?=some b) ∨
    (g.left[i.toNat]?=some b ∧ g.right[i.toNat]?=some a))
    (result : out=(g.inputs+i+1)*2) : AndRead g a b out

theorem and_read_meaning {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {a b out}
    (evidence : AndRead g a b out) :
    valuation out = (valuation a && valuation b) := by
  cases evidence with
  | same same result => subst b; subst out; cases valuation a <;> rfl
  | row i ordered result =>
    subst out
    rcases ordered with h|h
    · exact valid.gate i a b h.1 h.2
    · rw [valid.gate i b a h.1 h.2,Bool.and_comm]
#print axioms and_read_meaning

-- The real cert xor_gate consists of two exclusive ANDs then an AND
-- of their complements and an output complement. The inverse
-- source proof must provide each actual AndRead and non-sentinel
-- polarity operand; this algebra does not assume Eq output.
theorem xor_gate_meaning {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {a b x y z out : UInt64}
    (aValid : a≥2) (bValid : b≥2) (xValid : x≥2)
    (yValid : y≥2) (zValid : z≥2)
    (xRead : AndRead g a (b ^^^ 1) x)
    (yRead : AndRead g (a ^^^ 1) b y)
    (zRead : AndRead g (x ^^^ 1) (y ^^^ 1) z)
    (outRead : out=z ^^^ 1) :
    valuation out=(valuation a != valuation b) := by
  rw [outRead,valid.polarity z zValid,and_read_meaning valid zRead,
    valid.polarity x xValid,valid.polarity y yValid,
    and_read_meaning valid xRead,and_read_meaning valid yRead,
    valid.polarity a aValid,valid.polarity b bValid]
  cases valuation a <;> cases valuation b <;> rfl
#print axioms xor_gate_meaning

theorem or_gate_meaning {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {a b z out : UInt64}
    (aValid : a≥2) (bValid : b≥2) (zValid : z≥2)
    (zRead : AndRead g (a ^^^ 1) (b ^^^ 1) z)
    (outRead : out=z ^^^ 1) :
    valuation out=(valuation a || valuation b) := by
  rw [outRead,valid.polarity z zValid,and_read_meaning valid zRead,
    valid.polarity a aValid,valid.polarity b bValid]
  cases valuation a <;> cases valuation b <;> rfl
#print axioms or_gate_meaning

-- Relate the finite recurrence consumed by the real different_wire
-- scan to equality of actual operand bits. Each admitted step uses
-- the actual checked xor and accumulated OR evidence; the output bit
-- is the complement of the resulting actual difference wire.
inductive DiffRead (g : Builder) (valuation : UInt64→Bool) :
    List (UInt64×UInt64) → UInt64 → Prop
| first (a b wire : UInt64)
    (actual : valuation wire=(valuation a != valuation b)) :
    DiffRead g valuation [(a,b)] wire
| next {rows : List (UInt64×UInt64)} {prior a b d out : UInt64}
    (before : DiffRead g valuation rows prior)
    (bit : valuation d=(valuation a != valuation b))
    (merge : valuation out=(valuation prior || valuation d)) :
    DiffRead g valuation (rows++[(a,b)]) out

theorem different_wire_true_iff {g : Builder} {valuation : UInt64→Bool}
    {rows : List (UInt64×UInt64)} {wire : UInt64}
    (trace : DiffRead g valuation rows wire) :
    valuation wire=false ↔ ∀ row ∈ rows, valuation row.1=valuation row.2 := by
  induction trace with
  | first a b wire actual =>
    rw [actual]
    simp
  | next before bit merge ih =>
    rw [merge,bit]
    simp [ih]
    constructor
    · intro h x y hrow
      rcases hrow with hrow|⟨rfl,rfl⟩
      · exact h.1 x y hrow
      · exact h.2
    · intro h
      exact ⟨fun x y hrow=>h x y (Or.inl hrow),h _ _ (Or.inr ⟨rfl,rfl⟩)⟩
#print axioms different_wire_true_iff

theorem checked_eq_meaning {g : Builder} {valuation : UInt64→Bool}
    (valid : GateValuation g valuation) {rows : List (UInt64×UInt64)} {different output : UInt64}
    (trace : DiffRead g valuation rows different)
    (wireValid : different≥2) (outRead : output=different ^^^ 1) :
    valuation output=true ↔ ∀ row ∈ rows, valuation row.1=valuation row.2 := by
  rw [outRead,valid.polarity different wireValid]
  simpa using different_wire_true_iff trace
#print axioms checked_eq_meaning

end Vesper.EqActual
