# Normalize a source-linked arithmetic proof

Use these patterns when the actual emitted Lean definition has word arithmetic, Boolean short-circuit blocks, or an effectful checked operation. Start with `vesper emit <source.ves> --emit lean` and inspect the definitions of the function, its named predicates, and the generated `f$contract` and `f$admissible`. A source `u64::MAX` or a typed maximum literal can be emitted as `UInt64.ofInt 18446744073709551615`; a source `&&` can become nested `Id.run` blocks, not a Lean propositional conjunction. Use the actual emitted definitions rather than guessing a tactic or adding axioms.

The following are function and proof fragments for a source file with its own runtime entry point and tests. Both predicate shapes deliberately specify checked addition's full representable domain. Keep the checked operation and typed failure; neither named predicate is automatic runtime preflight.

## Normalize the domain before the contract

In a source file with the following checked operation and precondition:

```vesper
fn checked_sum(a: u64, b: u64) -> u64 eff [Fail[ArithOverflow]] {
    a + b
}

fn requires_checked_sum(a: u64, b: u64) -> bool {
    a <= u64::MAX -% b
}
```

The subtraction is total and cannot wrap because every unsigned input is at most MAX. For this emitted shape, normalize the exact `ofInt` constant, explicitly type the bound from `UInt64.toNat_lt`, keep the bound outside broad simplification, and establish the finite-word modulus identity before asking `omega` for linear arithmetic.

```lean
theorem sum_domain (a b : UInt64) :
    requires_checked_sum a b = true ↔
      a.toNat + b.toNat ≤ 18446744073709551615 := by
  have max_nat : (UInt64.ofInt 18446744073709551615).toNat = 18446744073709551615 := by decide
  have hb : b.toNat < 18446744073709551616 := UInt64.toNat_lt b
  simp [requires_checked_sum, «$arith_simps», max_nat]
  have hmod : (18446744073709551616 - b.toNat + 18446744073709551615) % 18446744073709551616 = 18446744073709551615 - b.toNat := by omega
  rw [hmod]
  omega
```

This proves both directions of the full-domain condition, not merely that a narrower precondition is sufficient. Avoid an overflowing runtime predicate such as checked `a + b <= MAX`.

## Postcondition shape A: equality to the modular word sum

```vesper
fn ensures_checked_sum(a: u64, b: u64, r: u64) -> bool {
    r == a +% b && r >= a && r >= b
}
```

Under the proved domain, the modular representation is the exact mathematical sum. Do not assume `simp` converts every nested Boolean block into an arithmetic fact. Split on the word equality; on the equal branch substitute the word and prove the modulus vanishes using the actual bound. On the unequal branch the first Boolean operand is false.

In a proof script with `namespace VesperProofs.AuthoringSum`, `open Vesper`, and the preceding `sum_domain` theorem:

```lean
theorem sum_post_exact (a b r : UInt64)
    (pre : requires_checked_sum a b = true)
    (post : ensures_checked_sum a b r = true) :
    r.toNat = a.toNat + b.toNat ∧ a.toNat ≤ r.toNat ∧ b.toNat ≤ r.toNat := by
  have fits := (sum_domain a b).mp pre
  by_cases heq : r = a + b
  · subst r
    have hm : (a.toNat + b.toNat) % 18446744073709551616 = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
    simp [hm] <;> omega
  · simp [ensures_checked_sum, heq] at post

theorem sum_contract : «checked_sum$contract» := by
  intro a b pre r run
  have fits := (sum_domain a b).mp pre
  simp [checked_sum, fits] at run
  cases run
  simp [ensures_checked_sum]
  simp [«$arith_simps»]
  have hm : (a.toNat + b.toNat) % 18446744073709551616 = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
  have h1 : a.toNat ≤ a.toNat + b.toNat := by omega
  have h2 : b.toNat ≤ a.toNat + b.toNat := by omega
  simp [hm, h1, h2]

theorem sum_input : «checked_sum$admissible» := by
  refine ⟨0, 0, ?_⟩
  decide
```

Notice the checked operation emits an `Except` result. After simplifying the arithmetic guard with `fits`, `cases run` eliminates the equality after reducing the success constructor. A direct `subst r` can fail while the hypothesis still reads `pure (a + b) = Except.ok r`. The remaining Boolean condition needs explicit arithmetic facts, not a claim that `omega` understands arbitrary nested monadic terms.

## Postcondition shape B: monotonicity and nonwrapping subtraction

For the equivalent alternate source syntax (same checked operation and precondition, even when MAX is written as `18446744073709551615u64`):

```vesper
fn ensures_checked_sum(a: u64, b: u64, r: u64) -> bool {
    r >= a && r >= b && r -% a == b
}
```

The two lower bounds precede the modular subtraction. Split on them to expose the executed Boolean branch; only under `a ≤ r` use `UInt64.toNat_sub_of_le`. Lift Nat equality back to the word with `UInt64.ofNat_toNat`, whose word argument is implicit in the pinned Lean toolchain. Do not deduce ordinary subtraction semantics from an unconstrained modular subtraction.

Use the same domain theorem renamed `domain` in a namespace `CheckedSumProof`, with `open Vesper`:

```lean
theorem post_exact (a b r : UInt64) :
    ensures_checked_sum a b r = true ↔
      r.toNat = a.toNat + b.toNat ∧
      a.toNat ≤ r.toNat ∧ b.toNat ≤ r.toNat := by
  by_cases ha : a ≤ r
  · by_cases hb : b ≤ r
    · have han : a.toNat ≤ r.toNat := UInt64.le_iff_toNat_le.mp ha
      have hbn : b.toNat ≤ r.toNat := UInt64.le_iff_toNat_le.mp hb
      have hsub : (r - a).toNat = r.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ ha
      simp [ensures_checked_sum, ha, hb]
      constructor
      · intro he
        have hn := congrArg UInt64.toNat he
        rw [hsub] at hn
        omega
      · intro h
        have hn : (r - a).toNat = b.toNat := by rw [hsub]; omega
        calc
          r - a = UInt64.ofNat (r - a).toNat := UInt64.ofNat_toNat.symm
          _ = UInt64.ofNat b.toNat := congrArg UInt64.ofNat hn
          _ = b := UInt64.ofNat_toNat
    · have hbn : ¬ b.toNat ≤ r.toNat := fun h => hb (UInt64.le_iff_toNat_le.mpr h)
      simp [ensures_checked_sum, ha, hb, hbn]
  · have han : ¬ a.toNat ≤ r.toNat := fun h => ha (UInt64.le_iff_toNat_le.mpr h)
    simp [ensures_checked_sum, ha, han]

theorem correct : «checked_sum$contract» := by
  unfold «checked_sum$contract»
  intro a b h r hr
  have bound := (domain a b).mp h
  simp [checked_sum, bound] at hr
  cases hr
  apply (post_exact a b (a + b)).mpr
  simp [UInt64.toNat_add]
  omega

theorem inhabited : «checked_sum$admissible» := by
  unfold «checked_sum$admissible»
  exact ⟨0, 0, by decide +kernel⟩
```

The postcondition equivalence for this shape does not need an input precondition: the two output lower bounds rule out wrapping. The extracted checked-function contract still has its separate exact input-domain hypothesis.

## Verify the actual bindings and negative controls

For shape A, the binding command for a complete source and proof script containing all the named theorems is:

```text
vesper verify source.ves --extract --proofs source.proofs.lean --theorem VesperProofs.AuthoringSum.sum_domain --theorem VesperProofs.AuthoringSum.sum_post_exact --contract-proof checked_sum=VesperProofs.AuthoringSum.sum_contract --contract-witness checked_sum=VesperProofs.AuthoringSum.sum_input --allow-axiom propext --allow-axiom Classical.choice --allow-axiom Quot.sound --lean /path/to/lean --json
```

For shape B, substitute `CheckedSumProof.domain`, `CheckedSumProof.post_exact`, `CheckedSumProof.correct`, and `CheckedSumProof.inhabited`. Require actual kernel replay, checked contract and witness bindings, audited domain/post theorems, and no forbidden axioms. If the complete script fails, an isolated proof of the submitted inhabited-input theorem can diagnose the witness separately, but it is not a successful complete contract binding.

Test runtime boundaries independently (including valid zero, MAX+0, 0+MAX, MAX-1+1, and overflow MAX+1, 1+MAX, MAX+MAX). A wrapping `a +% b` mutant satisfies both successful-result contracts under the nonoverflow domain but violates typed failure at MAX+1. An identity mutant `a +% 0` violates the actual contract at the admitted input (0,1). For this concrete mutant, a source-linked negation is:

```lean
namespace VesperProofs.NormalizationNegative
open Vesper
theorem identity_counterexample : ¬ «checked_sum$contract» := by
  intro h
  have hbad := h 0 1 (by decide) 0 (by rfl)
  revert hbad
  decide
end VesperProofs.NormalizationNegative
```

Audit that negation against the actual mutant source with its theorem name rather than merely treating a failed proof tactic as a counterexample. Keep semantic mutants isolated from the real source. These proofs concern the emitted model and its admitted domain; they are not evidence of automatic runtime preflight, termination, success on every admitted input, native-code correspondence, or general correctness of an arbitrary rewrite.
