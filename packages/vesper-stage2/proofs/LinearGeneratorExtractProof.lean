import ResumptionGeneratorExtract

/-!
Kernel-checked poll-trace and terminal-result proofs on the freshly emitted
Lean definitions (`vesper emit --emit lean`) of
`tests/vesper/for_sequences/linear_generator_transfers_linear_items_across_resumption.ves`.
-/

namespace Vesper.LinearGeneratorExtractProof

/-- First ticket amount consumed before borrowed `break`. -/
def firstTicketAmount : UInt64 := 10

/-- Second ticket amount consumed after owned resumption. -/
def secondTicketAmount : UInt64 := 11

/-- Captured `last` ticket amount transferred into `tickets`. -/
def capturedTicketAmount : UInt64 := 21

/-- Expected return total of `main`. -/
def expectedResumptionTotal : UInt64 := 42

/-- Fuel bound for the emitted Lean generator state-machine checks. -/
def leanExtractFuel : Nat := 120

/-- True when the outer delegated generator continuation holds an active inner frame (`Step_2`). -/
def isDelegatedActive :
    Vesper.«_generator_continuation__generator_frame_delegated» → Bool
  | .«_generator_continuation__generator_frame_delegated_Step_2» _ => true
  | _ => false

/-- True when the outer delegated generator continuation is exhausted (`Done`). -/
def isDelegatedDone :
    Vesper.«_generator_continuation__generator_frame_delegated» → Bool
  | .«_generator_continuation__generator_frame_delegated_Done» => true
  | _ => false

/-- Poll the emitted delegated linear generator across all three yielded tickets
    and its terminal `none` transition, verifying `$generator_exhaust` accepts
    the completed frame. -/
def checkEmittedLeanPolls : Bool :=
  let f0 := Vesper.«delegated» (Vesper.«Ticket».mk capturedTicketAmount)
  match Vesper.«_generator_frame_delegated::next$fuel» (m := Option) leanExtractFuel f0 with
  | some (some t1, f1) =>
    match Vesper.«_generator_frame_delegated::next$fuel» (m := Option) leanExtractFuel f1 with
    | some (some t2, f2) =>
      match Vesper.«_generator_frame_delegated::next$fuel» (m := Option) leanExtractFuel f2 with
      | some (some t3, f3) =>
        match Vesper.«_generator_frame_delegated::next$fuel» (m := Option) leanExtractFuel f3 with
        | some (none, f4) =>
          t1.amount == firstTicketAmount &&
          isDelegatedActive f1.«$generator_state» &&
          t2.amount == secondTicketAmount &&
          isDelegatedActive f2.«$generator_state» &&
          t3.amount == capturedTicketAmount &&
          isDelegatedActive f3.«$generator_state» &&
          isDelegatedDone f4.«$generator_state» &&
          Vesper.«_generator_frame_delegated::$generator_exhaust» f4 == ()
        | _ => false
      | _ => false
    | _ => false
  | _ => false

theorem emitted_lean_polls_ok : checkEmittedLeanPolls = true := by
  decide +kernel

theorem emitted_lean_main_ok :
    Vesper.«main$fuel» (m := Option) leanExtractFuel = some expectedResumptionTotal := by
  decide +kernel

end Vesper.LinearGeneratorExtractProof

#print axioms Vesper.LinearGeneratorExtractProof.emitted_lean_polls_ok
#print axioms Vesper.LinearGeneratorExtractProof.emitted_lean_main_ok
