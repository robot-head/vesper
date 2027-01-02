import StreamWitnessExtract
import LinearExhaustionBridge

/-!
Source-extracted exhaustion-witness, ownership-transfer, and loop-exit fault
proofs against `packages/vesper-stage2/src/linear_transfer.ves`,
`packages/vesper-stage2/src/linear.ves`, `packages/vesper-place-ir-lower/src/ops.ves`,
and `packages/vesper-check-data/src/{names,types,world,util}.ves`, connected to
`Vesper.LinearExhaustionBridge.liveDebt`.
-/

namespace Vesper.LinearGeneratorWitnessProof

open Vesper
open Vesper.LinearExhaustionBridge

/-- Fuel bound for total `$fuel` evaluations of extracted witness predicates. -/
def witnessFuel : Nat := 120

/-- Ownership state code for a live linear binding (`Own::Live`). -/
def ownLiveWord : UInt64 := 0

/-- Ownership state code for a consumed linear binding (`Own::Moved`). -/
def ownMovedWord : UInt64 := 1

/-- Ownership state code outside the tracked fragment (`Own::Unknown`). -/
def ownUnknownWord : UInt64 := 2

/-- Mode code for copy types (`TyMode::Copy`). -/
def tyModeCopyByte : UInt8 := 0

/-- Mode code for affine types (`TyMode::Affine`). -/
def tyModeAffineByte : UInt8 := 1

/-- Mode code for linear types (`TyMode::Linear`). -/
def tyModeLinearByte : UInt8 := 2

/-- Type node kind for literals (`TyKind::Lit`). -/
def tyKindLitByte : UInt8 := 0

/-- Type node kind for named types (`TyKind::Named`). -/
def tyKindNamedByte : UInt8 := 1

/-- Fault code when no linear error has been recorded (`LinearCode::None`). -/
def codeNoneByte : UInt8 := 0

/-- Fault code for an unverified implicit stream unwind (`LinearCode::StreamAbort`). -/
def codeStreamAbortByte : UInt8 := 9

/-- Fault code for leaving an owned linear generator loop early (`LinearCode::StreamExit`). -/
def codeStreamExitByte : UInt8 := 10

/-- Sentinel value denoting an absent `u32` table entry (`NONE32`). -/
def none32Word : UInt32 := 4294967295

/-- Initial power-of-two slot count for constructing `Names` tables. -/
def initialNameSlots : UInt64 := 16

/-- Type index of `Ticket` in the witness test table. -/
def ticketTyIdx : UInt32 := 0

/-- Type index of `Option[Ticket]` in the witness test table. -/
def optionTicketTyIdx : UInt32 := 1

/-- Type index of a non-`Option` single-argument type in the witness test table. -/
def boxTicketTyIdx : UInt32 := 2

/-- Type index of an arity-2 `Option` type in the witness test table. -/
def optionPairTyIdx : UInt32 := 3

/-- Encode an ASCII string literal as a byte array that reduces in the Lean kernel. -/
def asciiBytes (s : String) : Array UInt8 :=
  (s.toList.map fun c => UInt8.ofNat c.toNat).toArray

/-- `pure_row` holds iff the looked-up effect row has zero entries and zero tail. -/
theorem pure_row_iff (types : Types) (rowId : UInt32) :
    pure_row types rowId = true ↔
      («Types::row» types rowId).n = 0 ∧ («Types::row» types rowId).tail = 0 := by
  by_cases h : («Types::row» types rowId).n = 0 <;> simp [pure_row, h]

/-- Borrowed (`inout` / `in`) access leaves a live binding live with debt retained. -/
theorem borrowed_use_preserves_live :
    use_whole ownLiveWord false = (ownLiveWord, false) ∧
    state_debt (use_whole ownLiveWord false).1 false = true := by
  decide +kernel

/-- Owned (`sink`) consumption moves a live binding out of debt and rejects any
    subsequent owned or borrowed reuse. -/
theorem owned_use_consumes_and_rejects_reuse :
    use_whole ownLiveWord true = (ownMovedWord, false) ∧
    state_debt (use_whole ownLiveWord true).1 false = false ∧
    (use_whole ownMovedWord true).2 = true ∧
    (use_whole ownMovedWord false).2 = true := by
  decide +kernel

/-- Breaking out of a borrowed (`must_exhaust = false`) loop preserves `codeNoneByte`. -/
theorem borrowed_loop_break_preserves_no_fault (site : Ex) (fnId : UInt32) :
    let lc : Lc := { dead := false, loops := #[⟨false⟩], fault := no_fault, func := fnId }
    (leave_loop lc true site).2.fault.code = codeNoneByte := by
  simp [leave_loop, no_fault, codeNoneByte]

/-- Breaking out of an owned linear generator (`must_exhaust = true`) loop reports
    `codeStreamExitByte`, whereas continuing (`to_exit = false`) leaves no fault;
    an earlier recorded fault is never overwritten. -/
theorem owned_loop_break_reports_stream_exit (site : Ex) (fnId : UInt32)
    (priorCode : UInt8) (hprior : priorCode ≠ 0) :
    let clean : Lc := { dead := false, loops := #[⟨true⟩], fault := no_fault, func := fnId }
    let dirty : Lc := {
      dead := false,
      loops := #[⟨true⟩],
      fault := { code := priorCode, name := 0, owner_type := 0, s0 := 0, s1 := 0, func := fnId },
      func := fnId
    }
    (leave_loop clean true site).2.fault.code = codeStreamExitByte ∧
    (leave_loop clean false site).2.fault.code = codeNoneByte ∧
    (leave_loop dirty true site).2.fault.code = priorCode := by
  have hne : (priorCode == (0 : UInt8)) = false := beq_eq_false_iff_ne.mpr hprior
  refine ⟨?_, ?_, ?_⟩
  · simp [leave_loop, report_stream_control, no_fault, codeStreamExitByte]
  · simp [leave_loop, no_fault, codeNoneByte]
  · simp [leave_loop, report_stream_control, hne]

/-- Construct a `Names`, `World`, and `Types` fixture distinguishing a witness-less
    user linear stream (`Src`, `#6637`), a generated linear generator frame
    (`_generator_frame_tickets`), an affine generator frame, a linear enum carrying
    `$generator_state`, and a linear carrier type (`vn = 0`). -/
def checkWitnessCatalog : Bool :=
  match «names_sized$fuel» (m := Option) witnessFuel initialNameSlots with
  | none => false
  | some n0 =>
    match «Names::intern$fuel» (m := Option) witnessFuel n0 (asciiBytes "$generator_state") with
    | none => false
    | some (symState, n1) =>
      match «Names::intern$fuel» (m := Option) witnessFuel n1 (asciiBytes "n") with
      | none => false
      | some (symN, n2) =>
        match «Names::intern$fuel» (m := Option) witnessFuel n2 (asciiBytes "Src") with
        | none => false
        | some (symSrc, n3) =>
          match «Names::intern$fuel» (m := Option) witnessFuel n3 (asciiBytes "_generator_frame_tickets") with
          | none => false
          | some (symLinFrame, n4) =>
            match «Names::intern$fuel» (m := Option) witnessFuel n4 (asciiBytes "_generator_frame_affine") with
            | none => false
            | some (symAffFrame, n5) =>
              match «Names::intern$fuel» (m := Option) witnessFuel n5 (asciiBytes "FakeEnum") with
              | none => false
              | some (symEnum, n6) =>
                match «Names::intern$fuel» (m := Option) witnessFuel n6 (asciiBytes "Carrier") with
                | none => false
                | some (symCarrier, n7) =>
                  match «Names::intern$fuel» (m := Option) witnessFuel n7 (asciiBytes "Option") with
                  | none => false
                  | some (symOption, n8) =>
                    match «Names::intern$fuel» (m := Option) witnessFuel n8 (asciiBytes "Box") with
                    | none => false
                    | some (symBox, n9) =>
                      let tableSize := n9.hashes.size + 1
                      let byName0 := Array.replicate tableSize (0 : UInt32)
                      let byName1 := byName0.setIfInBounds symSrc.toNat 1
                      let byName2 := byName1.setIfInBounds symLinFrame.toNat 2
                      let byName3 := byName2.setIfInBounds symAffFrame.toNat 3
                      let byName4 := byName3.setIfInBounds symEnum.toNat 4
                      let byName5 := byName4.setIfInBounds symCarrier.toNat 5
                      let world : World := {
                        adts := #[
                          { name := symSrc, mode := tyModeLinearByte, ga := 0, gn := 0, va := 0, vn := 1, is_enum := false, tile := 0, span_zero := false },
                          { name := symLinFrame, mode := tyModeLinearByte, ga := 0, gn := 0, va := 1, vn := 1, is_enum := false, tile := 0, span_zero := false },
                          { name := symAffFrame, mode := tyModeAffineByte, ga := 0, gn := 0, va := 2, vn := 1, is_enum := false, tile := 0, span_zero := false },
                          { name := symEnum, mode := tyModeLinearByte, ga := 0, gn := 0, va := 3, vn := 1, is_enum := true, tile := 0, span_zero := false },
                          { name := symCarrier, mode := tyModeLinearByte, ga := 0, gn := 0, va := 4, vn := 0, is_enum := false, tile := 0, span_zero := false }
                        ],
                        variants := #[
                          { name := symSrc, fa := 0, fc := 1, named := true },
                          { name := symLinFrame, fa := 1, fc := 1, named := true },
                          { name := symAffFrame, fa := 2, fc := 1, named := true },
                          { name := symEnum, fa := 3, fc := 1, named := true }
                        ],
                        fields := #[
                          { name := symN, ty := ticketTyIdx, modality := 0, temperature := 0 },
                          { name := symState, ty := ticketTyIdx, modality := 0, temperature := 0 },
                          { name := symState, ty := ticketTyIdx, modality := 0, temperature := 0 },
                          { name := symState, ty := ticketTyIdx, modality := 0, temperature := 0 }
                        ],
                        by_name := byName5
                      }
                      let types : Types := {
                        nodes := #[
                          { kind := tyKindLitByte, mode := tyModeLinearByte, name := 0, a := 0, n := 0, r := 0, r2 := 0, lit := 0 },
                          { kind := tyKindNamedByte, mode := tyModeLinearByte, name := symOption, a := 0, n := 1, r := 0, r2 := 0, lit := 0 },
                          { kind := tyKindNamedByte, mode := tyModeLinearByte, name := symBox, a := 0, n := 1, r := 0, r2 := 0, lit := 0 },
                          { kind := tyKindNamedByte, mode := tyModeLinearByte, name := symOption, a := 0, n := 2, r := 0, r2 := 0, lit := 0 }
                        ],
                        items := #[ticketTyIdx, ticketTyIdx],
                        rows := #[]
                      }
                      («generator_cursor$fuel» (m := Option) witnessFuel n9 world symSrc == some false) &&
                      («linear_generator_cursor$fuel» (m := Option) witnessFuel n9 world symSrc == some false) &&
                      («generator_cursor$fuel» (m := Option) witnessFuel n9 world symLinFrame == some true) &&
                      («linear_generator_cursor$fuel» (m := Option) witnessFuel n9 world symLinFrame == some true) &&
                      («generator_cursor$fuel» (m := Option) witnessFuel n9 world symAffFrame == some true) &&
                      («linear_generator_cursor$fuel» (m := Option) witnessFuel n9 world symAffFrame == some false) &&
                      («generator_cursor$fuel» (m := Option) witnessFuel n9 world symEnum == some false) &&
                      («linear_generator_cursor$fuel» (m := Option) witnessFuel n9 world symEnum == some false) &&
                      («generator_cursor$fuel» (m := Option) witnessFuel n9 world symCarrier == some false) &&
                      («linear_generator_cursor$fuel» (m := Option) witnessFuel n9 world symCarrier == some false) &&
                      («stream_item$fuel» (m := Option) witnessFuel n9 types optionTicketTyIdx == some (some ticketTyIdx)) &&
                      («stream_item$fuel» (m := Option) witnessFuel n9 types boxTicketTyIdx == some none) &&
                      («stream_item$fuel» (m := Option) witnessFuel n9 types optionPairTyIdx == some none)

/-- Kernel-checked witness gate separating user-written linear streams (`#6637`),
    affine frames, enums, and carriers from compiler-generated linear frames. -/
theorem witnessless_vs_generated_linear_cursor_ok : checkWitnessCatalog = true := by
  decide +kernel

/-- Connect borrowed `inout` poll + explicit unpack (`#6637`) versus an unconsumed
    cursor to `Vesper.LinearExhaustionBridge.liveDebt`. -/
theorem witness_borrowed_vs_owned_debt_ok :
    liveDebt [] [.mint 1, .borrow 1, .consume 1] = some [] ∧
    liveDebt [] [.mint 1, .borrow 1] = some [1] := by
  decide +kernel

end Vesper.LinearGeneratorWitnessProof

#print axioms Vesper.LinearGeneratorWitnessProof.pure_row_iff
#print axioms Vesper.LinearGeneratorWitnessProof.borrowed_use_preserves_live
#print axioms Vesper.LinearGeneratorWitnessProof.owned_use_consumes_and_rejects_reuse
#print axioms Vesper.LinearGeneratorWitnessProof.borrowed_loop_break_preserves_no_fault
#print axioms Vesper.LinearGeneratorWitnessProof.owned_loop_break_reports_stream_exit
#print axioms Vesper.LinearGeneratorWitnessProof.witnessless_vs_generated_linear_cursor_ok
#print axioms Vesper.LinearGeneratorWitnessProof.witness_borrowed_vs_owned_debt_ok
