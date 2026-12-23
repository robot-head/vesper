import ExtractorSoundness

/-! Input binding for checked extraction. The quoted integer JSON tree is
    the artifact boundary. Its decoding is checked by kernel reduction.
    An invalid tree produces a decoding error distinct from the absence of
    an execution result. Parsing the original JSON text remains external. -/
namespace Vesper.ExtractorSoundness
open Vesper.Generator Vesper.Generator.OwnedIR

def invokeInput (tree : Intake.J) (names : List String) (fuel : Nat)
    (name : String) (args : List Value) (watch : String → String → Bool := fun _ _ => false) :
    Except String (Option Result) :=
  (decodeProgram ticketPatternDepth names tree).map fun program => invoke program fuel name args watch

theorem invocation_checked {tree : Intake.J} {names : List String} {program : Program}
    (decoded : decodeProgram ticketPatternDepth names tree = .ok program)
    (fuel : Nat) (name : String) (args : List Value) (watch : String → String → Bool) :
    invokeInput tree names fuel name args watch =
      .ok (invokeEmitted program fuel name args watch) := by
  rw [invokeInput, decoded, invocation_correspondence]
  rfl

theorem invocation_checked_iff {tree : Intake.J} {names : List String} {program : Program}
    (decoded : decodeProgram ticketPatternDepth names tree = .ok program)
    (fuel : Nat) (name : String) (args : List Value) (watch : String → String → Bool)
    (outcome : Option Result) :
    invokeInput tree names fuel name args watch = .ok outcome ↔
      invokeEmitted program fuel name args watch = outcome := by
  rw [invocation_checked decoded, Except.ok.injEq]

theorem wrong_program_rejected {tree : Intake.J} {names : List String} {program : Program}
    (decoded : decodeProgram ticketPatternDepth names tree = .ok program)
    {proposed : Program} (wrong : proposed ≠ program) :
    decodeProgram ticketPatternDepth names tree ≠ .ok proposed := by
  rw [decoded]
  exact fun h => wrong (Except.ok.inj h.symm)

theorem missing_functions_rejected (name : String) (fuel : Nat) (args : List Value) :
    invokeInput (.object []) [name] fuel name args = .error "missing field functions" := rfl

#print axioms invocation_checked_iff
#print axioms wrong_program_rejected
#print axioms missing_functions_rejected

theorem invocation_checked_pair {tree₁ tree₂ : Intake.J} {names₁ names₂ : List String}
    {prog₁ prog₂ : Program}
    (d₁ : decodeProgram ticketPatternDepth names₁ tree₁ = .ok prog₁)
    (d₂ : decodeProgram ticketPatternDepth names₂ tree₂ = .ok prog₂)
    (f₁ f₂ : Nat) (n₁ n₂ : String) (a₁ a₂ : List Value)
    (w₁ w₂ : String → String → Bool) :
    invokeInput tree₁ names₁ f₁ n₁ a₁ w₁ = .ok (invokeEmitted prog₁ f₁ n₁ a₁ w₁) ∧
    invokeInput tree₂ names₂ f₂ n₂ a₂ w₂ = .ok (invokeEmitted prog₂ f₂ n₂ a₂ w₂) :=
  ⟨invocation_checked d₁ f₁ n₁ a₁ w₁, invocation_checked d₂ f₂ n₂ a₂ w₂⟩

/-- Connects any JSON-decoded accepted program simultaneously to block-level
monadic `foldlM` execution and emitted whole-program invocation correspondence. -/
theorem accepted_program_monadic_correspondence
    {tree : Intake.J} {names : List String} {program : Program}
    (decoded : decodeProgram ticketPatternDepth names tree = .ok program)
    (fuel : Nat) (name : String) (args : List Value) (watch : String → String → Bool)
    (inv : Invoke) (rows : List Instruction) (state : State) :
    invokeInput tree names fuel name args watch = .ok (invokeEmitted program fuel name args watch) ∧
    complete (block fuel inv rows state) = rows.foldlM (blockStep fuel inv) state :=
  ⟨invocation_checked decoded fuel name args watch, block_correspondence fuel inv rows state⟩

end Vesper.ExtractorSoundness
