import EscrowExtracted

/-!
Compiler-extracted ticket guard in escrow.ves. This proves the local decision
on its six supplied inputs, not the validity of the enclosing pool or driver.
-/

namespace Vesper.EscrowCompletion

theorem accepts_iff (current issued index count : UInt64) (occupied : Bool)
    (remaining next : UInt64) :
    Vesper.remaining_after current issued index count occupied remaining = some next ↔
      current = issued ∧ index < count ∧ occupied = false ∧
        remaining ≠ 0 ∧ remaining - 1 = next := by
  by_cases generation : current = issued <;>
    by_cases ticket : index < count <;>
    by_cases empty : remaining = 0 <;>
    cases occupied <;>
    simp [Vesper.remaining_after, Id.run, pure, generation, ticket, empty]

theorem rejects_iff (current issued index count : UInt64) (occupied : Bool)
    (remaining : UInt64) :
    Vesper.remaining_after current issued index count occupied remaining = none ↔
      current ≠ issued ∨ count ≤ index ∨ occupied = true ∨ remaining = 0 := by
  by_cases generation : current = issued <;>
    by_cases ticket : index < count <;>
    by_cases empty : remaining = 0 <;>
    cases occupied <;>
    simp_all [Vesper.remaining_after, Id.run, pure, UInt64.not_lt]

theorem accepted_decreases_exactly (current issued index count : UInt64) (occupied : Bool)
    (remaining next : UInt64)
    (h : Vesper.remaining_after current issued index count occupied remaining = some next) :
    next.toNat + 1 = remaining.toNat := by
  obtain ⟨_, _, _, hnz, hnext⟩ := (accepts_iff current issued index count occupied remaining next).mp h
  rw [← hnext, UInt64.toNat_sub]
  have hpos : remaining.toNat ≠ 0 := by
    intro hz
    apply hnz
    exact UInt64.toNat_inj.mp hz
  have hbound := UInt64.toNat_lt remaining
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one]
  omega

end Vesper.EscrowCompletion

#print axioms Vesper.EscrowCompletion.accepts_iff
#print axioms Vesper.EscrowCompletion.rejects_iff
#print axioms Vesper.EscrowCompletion.accepted_decreases_exactly
