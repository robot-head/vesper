import EqActualCheckedProducer
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem gate_valuation_prefix {g q : Builder} {valuation : WireTruth}
    (prefixRead : GatePrefix g q) (valid : GateValuation q valuation) :
    GateValuation g valuation := by
  constructor
  · exact valid.polarity
  · intro i a b l r
    rw [prefixRead.inputs]
    exact valid.gate i a b (prefixRead.left _ _ l) (prefixRead.right _ _ r)
#print axioms gate_valuation_prefix

-- The exact actual certificate inputs and real finite gate scan for
-- one low scalar word. The final graph retains these rows, so the
-- same final valuation interprets its original equality wire.
structure CheckedLowEq (g : Builder) (valuation : WireTruth) (a b : Array UInt64) (wire : UInt64) where
  first : UInt64
  different : UInt64
  n : Nat
  rows : List (UInt64×UInt64)
  nonempty : a.size.toUInt64≠0
  width : ¬(64:UInt64)<a.size.toUInt64
  equalWidth : a.size=b.size
  inBounds : 0<a.size
  bounded : a.size<2^64
  validWords : «valid_words$fuel» (m:=Option) (n+7) g.inputs g.left g.right a b
    (a.setIfInBounds 0 wire)=some true
  firstRun : «xor_gate$fuel» (m:=Option) (n+2) g.inputs g.left g.right («at» a 0) («at» b 0)=some first
  firstMeaning : valuation first=(valuation («at» a 0) != valuation («at» b 0))
  firstNonzero : first≠0
  diffValid : different≥2
  trace : DiffSuffix g valuation a b 1 first different n rows
  accepted : «check_equal$fuel» (m:=Option) (n+16) g.inputs g.left g.right a b wire=some true

theorem actual_checked_low_word_meaning {g final : Builder} {valuation : WireTruth}
    {a b : Array UInt64} {wire : UInt64}
    (proof : CheckedLowEq g valuation a b wire)
    (kept : GatePrefix g final) (valid : GateValuation final valuation)
    (goal : valuation wire=true) : wordValue valuation a=wordValue valuation b := by
  have all:=actual_checked_equal_meaning (gate_valuation_prefix kept valid) proof.nonempty proof.width
    proof.equalWidth proof.inBounds proof.bounded proof.validWords proof.firstRun
    proof.firstMeaning proof.firstNonzero proof.diffValid proof.trace proof.accepted goal
  apply same_bits_same_word proof.equalWidth
  intro i inside
  have bound:=proof.bounded
  have fit : i<2^64:=by omega
  have k : i.toUInt64.toNat=i:=by change i%2^64=i; exact Nat.mod_eq_of_lt fit
  have h:=all i.toUInt64 (by simpa [k] using inside)
  simp only [«at»,«$block_at_0»,k] at h
  cases ha:a[i]? <;> cases hb:b[i]? <;> simpa [ha,hb,«Option::unwrap_or»] using h
#print axioms actual_checked_low_word_meaning

end Vesper.EqActual
