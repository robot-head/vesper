import RuntimeDecisionsExtracted

/-!
The numeric tags here are the runtime.ves declarations emitted by the
compiler (which inlines the constants). These are local dispatch decisions on
the supplied created flag, event tag, pending operation tag, cancellation
flags and exit status. They do not establish task identity, scope provenance,
driver response identity, owning leases, frame contents, or native code.

The scheduler's three admitted event tags are start=0, yield=1, I/O=2.
The implementation's remaining event tags intentionally fall through the
I/O arm, so interpreting that arm as I/O requires the event-tag premise.
-/

namespace Vesper.RuntimeDecisions

/-- The exact seven dispatch outcomes, including the catch-all I/O arm. -/
theorem resume_cases (created : Bool) (kind op : UInt64) :
    let out := Vesper.resume_point created kind op
    (out = (0, 1) ↔ created = true ∧ kind = 0) ∧
    (out = (0, 2) ↔ created = false ∧ kind = 1 ∧ op = 2) ∧
    (out = (0, 3) ↔ created = false ∧ kind ≠ 0 ∧ kind ≠ 1 ∧ op = 3) ∧
    (out = (1, 0) ↔ created = true ∧ kind ≠ 0) ∧
    (out = (2, 0) ↔ created = false ∧ kind = 0) ∧
    (out = (3, 0) ↔ created = false ∧ kind = 1 ∧ op ≠ 2) ∧
    (out = (4, 0) ↔ created = false ∧ kind ≠ 0 ∧ kind ≠ 1 ∧ op ≠ 3) := by
  cases created <;>
    by_cases hs : kind = 0 <;>
    by_cases hy : kind = 1 <;>
    by_cases oy : op = 2 <;>
    by_cases oi : op = 3 <;>
    simp_all [Vesper.resume_point, Id.run, pure]

/-- Under the three-tag event premise, the I/O cancellation point denotes an
I/O event for a task parked on read, not a return or yield. -/
theorem known_io_point (created : Bool) (kind op : UInt64)
    (known : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    Vesper.resume_point created kind op = (0, 3) ↔
      created = false ∧ kind = 2 ∧ op = 3 := by
  have h := (resume_cases created kind op).2.2.1
  rw [h]
  rcases known with h | h | h <;> subst kind <;> simp

/-- A rejected resumption supplies no cancellation point. -/
theorem fault_has_no_point (created : Bool) (kind op : UInt64) :
    (Vesper.resume_point created kind op).1 ≠ 0 →
    (Vesper.resume_point created kind op).2 = 0 := by
  cases created <;>
    by_cases hs : kind = 0 <;>
    by_cases hy : kind = 1 <;>
    by_cases oy : op = 2 <;>
    by_cases oi : op = 3 <;>
    simp_all [Vesper.resume_point, Id.run, pure]

/-- Cancellation is admitted exactly when requested or scoped and not taken. -/
theorem cancel_exact (requested scope taken : Bool) :
    Vesper.takes_cancel requested scope taken = true ↔
      (requested = true ∨ scope = true) ∧ taken = false := by
  cases requested <;> cases scope <;> cases taken <;>
    simp [Vesper.takes_cancel, Id.run, pure]

/-- Given the already-taken flag, neither event nor scope repeats delivery. -/
theorem cancel_never_retaken (requested scope : Bool) :
    Vesper.takes_cancel requested scope true = false := by
  cases requested <;> cases scope <;> simp [Vesper.takes_cancel, Id.run, pure]

/-- Normal exit (0), cancellation (2), or declared failure (1) is a
completion under the supplied typed-failures flag. Other statuses are not. -/
theorem completion_exact (status : UInt64) (typed : Bool) :
    Vesper.exit_completes status typed = true ↔
      status = 0 ∨ status = 2 ∨ (status = 1 ∧ typed = true) := by
  by_cases h0 : status = 0 <;>
    by_cases h1 : status = 1 <;>
    by_cases h2 : status = 2 <;>
    cases typed <;>
    simp_all [Vesper.exit_completes, Id.run, pure]

end Vesper.RuntimeDecisions

#print axioms Vesper.RuntimeDecisions.resume_cases
#print axioms Vesper.RuntimeDecisions.known_io_point
#print axioms Vesper.RuntimeDecisions.fault_has_no_point
#print axioms Vesper.RuntimeDecisions.cancel_exact
#print axioms Vesper.RuntimeDecisions.cancel_never_retaken
#print axioms Vesper.RuntimeDecisions.completion_exact
