import LinearGeneratorCustody
import CompiledResumptionIR
import LinearCorrespondence

/-!
Compiled-PlaceIR and emitted-Lean exhaustion proofs for
`tests/vesper/for_sequences/linear_generator_transfers_linear_items_across_resumption.ves`
and the equal-valued tickets control (`Ticket { amount: 14 }` × 3 = 42).

Every occurrence serial and custody trace is derived directly from the
unmodified HIR (`--emit hir`) and PlaceIR (`--emit ir`) artifacts via
`Vesper.LinearGeneratorCustody.evalEntry` and connected to
`Vesper.LinearExhaustionBridge.liveDebt_balance` and
`Vesper.LinearCorrespondence.elements_exhausted`.
-/

namespace Vesper.LinearGeneratorResumptionProof

open Vesper.LinearExhaustionBridge
open Vesper.LinearCorrespondence
open Vesper.LinearGeneratorCustody
open Vesper.CompiledResumptionIR

/-- Entry function name of both compiled fixtures. -/
def mainEntryName : String := "main"

/-- Basic block index of the borrowed-loop exit / owned-resumption entry in `main`. -/
def mainBorrowedExitBlock : Nat := 2

/-- Local slot holding the outer delegated generator cursor in `main`. -/
def cursorSlotName : String := "$slot3_cursor"

/-- Local slot holding the running total in `main`. -/
def totalSlotName : String := "$slot6_total"

/-- Type name of the linear ticket struct. -/
def ticketTypeName : String := "Ticket"

/-- Type name of the outer linear generator frame struct. -/
def outerFrameTypeName : String := "_generator_frame_delegated"

/-- Type name of the inner delegated linear generator frame struct. -/
def innerFrameTypeName : String := "_generator_frame_tickets"

/-- Type name of the outer linear continuation enum. -/
def outerContTypeName : String := "_generator_continuation__generator_frame_delegated"

/-- Type name of the inner linear continuation enum. -/
def innerContTypeName : String := "_generator_continuation__generator_frame_tickets"

/-- Expected return total of both the resumption and equal-valued fixtures. -/
def expectedResumptionTotal : UInt64 := 42

/-- First ticket amount consumed before borrowed `break`. -/
def firstTicketAmount : UInt64 := 10

/-- Second ticket amount consumed after owned resumption. -/
def secondTicketAmount : UInt64 := 11

/-- Captured `last` ticket amount transferred into `tickets`. -/
def capturedTicketAmount : UInt64 := 21

/-- Shared payload amount used by all three tickets in the equal-valued control. -/
def equalTicketAmount : UInt64 := 14

/-- Number of linear `Ticket` occurrences minted in each fixture. -/
def expectedTicketCount : Nat := 3

/-- Number of linear values left live immediately after borrowed `break`. -/
def expectedPausedLiveCount : Nat := 5

/-- Fuel bound for the compiled PlaceIR custody evaluations. -/
def resumptionEvalFuel : Nat := 120

/-- Fuel bound for the emitted Lean generator state-machine checks. -/
def leanExtractFuel : Nat := 120

/-- Extract only post-mint custody actions (`borrow`, `consume`) from a derived trace. -/
def postMintOf (trace : List FrameAction) : List FrameAction :=
  trace.filter fun
    | .mint _ | .containerMint _ => false
    | _ => true

/-- Derived serials of all linear values minted with a given HIR type name. -/
def mintSerialsOfType (st : CustodyState) (tyName : String) : List Nat :=
  (st.mintKinds.filter fun p => p.2 == tyName).map Prod.fst

/-- Predicate checking that a paused frame keeps the outer cursor, active inner
    delegated frame, active outer/inner continuations, and captured ticket live,
    while retiring the first yielded ticket, temporary `Seq Replace` `Done`-exhaust
    wrapper frames, and replaced continuations. -/
def checkBorrowedBreakState (expectedPrefix : UInt64) (paused : PausedFrame) : Bool :=
  let cursorSerial := (paused.locals.lookup cursorSlotName).bind CustodyValue.serial?
  let ticketSerials := mintSerialsOfType paused.state ticketTypeName
  let innerFrames := mintSerialsOfType paused.state innerFrameTypeName
  let outerConts := mintSerialsOfType paused.state outerContTypeName
  let innerConts := mintSerialsOfType paused.state innerContTypeName
  paused.fnName == mainEntryName &&
  paused.blockIdx == mainBorrowedExitBlock &&
  (match paused.locals.lookup totalSlotName with
    | some (.word w) => w == expectedPrefix
    | _ => false) &&
  paused.state.live.length == expectedPausedLiveCount &&
  (match cursorSerial with
    | some cid => paused.state.live.contains cid
    | none => false) &&
  (match ticketSerials with
    | [capturedId, firstYieldedId] =>
      paused.state.live.contains capturedId && !(paused.state.live.contains firstYieldedId)
    | _ => false) &&
  (match innerFrames with
    | activeInner :: retiredWrappers =>
      paused.state.live.contains activeInner &&
      retiredWrappers.all (fun wid => !(paused.state.live.contains wid))
    | [] => false) &&
  (match outerConts.getLast?, innerConts.getLast? with
    | some oid, some iid =>
      paused.state.live.contains oid &&
      paused.state.live.contains iid &&
      outerConts.dropLast.all (fun c => !(paused.state.live.contains c)) &&
      innerConts.dropLast.all (fun c => !(paused.state.live.contains c))
    | _, _ => false)

/-- Check that a compiled program completes borrowed `break`, resumes by value,
    returns `expectedTotal`, leaves zero live debt, agrees with the uninterrupted
    run, and passes `elementScan` on every derived occurrence serial. -/
def checkSplitAndResume (prog : CustodyProgram) (expectedTotal : UInt64)
    (breakCheck : PausedFrame → Bool) : Bool :=
  match evalEntry prog resumptionEvalFuel mainEntryName (some (mainEntryName, mainBorrowedExitBlock)),
        evalEntry prog resumptionEvalFuel mainEntryName none with
  | some (.paused pf), some (.returned (.word fullVal) _ fullSt) =>
    match resumeFrame prog resumptionEvalFuel pf with
    | some (.word resVal, _, resSt) =>
      let ids := fullSt.mintKinds.map Prod.fst
      let post := postMintOf fullSt.trace
      breakCheck pf &&
      resVal == expectedTotal &&
      fullVal == expectedTotal &&
      resSt.live.isEmpty &&
      fullSt.live.isEmpty &&
      resSt.trace == fullSt.trace &&
      resSt.mintKinds == fullSt.mintKinds &&
      (mintSerialsOfType fullSt ticketTypeName).length == expectedTicketCount &&
      decide (ids.Nodup) &&
      (ids.all fun id => elementScan id liveWord post) &&
      post.all fun a =>
        match a with
        | .borrow i | .consume i | .fieldMove _ i | .containerConsume i _ => ids.contains i
        | .latentEffect _ | .abort | .returnVal => true
        | .mint _ | .containerMint _ => false
    | _ => false
  | _, _ => false

/-- Check `resumptionProgram`: borrowed `break` preserves cursor, active inner
    frame, active continuations, and captured ticket; owned resumption returns
    `42` with zero live debt and matches uninterrupted execution. -/
theorem resumption_split_and_resume_ok :
    checkSplitAndResume resumptionProgram expectedResumptionTotal
      (checkBorrowedBreakState firstTicketAmount) = true := by
  decide +kernel

/-- Check `equalTicketsProgram`: equal-valued `Ticket { amount: 14 }` payloads
    still receive distinct derived occurrence serials, stay live across borrowed
    `break`, and retire completely on owned resumption. -/
theorem equal_tickets_split_and_resume_ok :
    checkSplitAndResume equalTicketsProgram expectedResumptionTotal
      (checkBorrowedBreakState equalTicketAmount) = true := by
  decide +kernel

/-- Any paused entry run satisfies `liveDebt [] pf.state.trace = some pf.state.live`,
    connecting the borrowed-`break` snapshot directly to `Vesper.LinearExhaustionBridge.liveDebt`. -/
theorem compiled_program_paused_live_debt (prog : CustodyProgram) (fuel : Nat)
    (entry : String) (stopAt : Option (String × Nat)) (pf : PausedFrame)
    (ran : evalEntry prog fuel entry stopAt = some (.paused pf)) :
    liveDebt [] pf.state.trace = some pf.state.live := by
  unfold evalEntry at ran
  simp only [Bind.bind, Option.bind_eq_some_iff, guard] at ran
  obtain ⟨fn, _, hrun⟩ := ran
  by_cases hemp : fn.params.isEmpty = true
  · simp only [hemp, ite_true, Pure.pure] at hrun
    obtain ⟨_, _, hrun'⟩ := hrun
    obtain ⟨_, _, delta, htr, hdebt, _, _, _⟩ :=
      evalFrom_extends prog stopAt fuel entry 0 [] [] initCustodyState initCustodyState_inv
        (.paused pf) hrun'
    change pf.state.trace = [] ++ delta at htr
    change liveDebt [] delta = some pf.state.live at hdebt
    rw [List.nil_append] at htr
    rw [htr]
    exact hdebt
  · simp only [hemp, Bool.false_eq_true, ite_false] at hrun
    obtain ⟨_, hfail, _⟩ := hrun
    cases hfail

/-- Extract `Vesper.LinearExhaustionBridge.liveDebt_balance` and
    `Vesper.LinearCorrespondence.elements_exhausted` directly from the
    compiler-derived execution of any fixture accepted by `checkSplitAndResume`. -/
theorem checkSplitAndResume_sound (prog : CustodyProgram) (expectedTotal : UInt64)
    (breakCheck : PausedFrame → Bool)
    (ok : checkSplitAndResume prog expectedTotal breakCheck = true) :
    ∃ pf fullLocals fullSt resLocals resSt,
      evalEntry prog resumptionEvalFuel mainEntryName
        (some (mainEntryName, mainBorrowedExitBlock)) = some (.paused pf) ∧
      breakCheck pf = true ∧
      liveDebt [] pf.state.trace = some pf.state.live ∧
      evalEntry prog resumptionEvalFuel mainEntryName none =
        some (.returned (.word expectedTotal) fullLocals fullSt) ∧
      resumeFrame prog resumptionEvalFuel pf =
        some (.word expectedTotal, resLocals, resSt) ∧
      resSt.trace = fullSt.trace ∧
      fullSt.live = [] ∧
      FrameChecked fullSt.trace ∧
      (fullSt.mintKinds.map Prod.fst).Nodup ∧
      (∀ r, (frameToActs fullSt.trace).count (.mint r) =
        (frameToActs fullSt.trace).count (.consume r)) ∧
      (∀ id ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs fullSt.trace).count (.mint id) = 1 ∧
        (frameToActs fullSt.trace).count (.consume id) = 1) ∧
      (∀ i ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs (postMintOf fullSt.trace)).count (.consume i) = 1) := by
  unfold checkSplitAndResume at ok
  cases hpause : evalEntry prog resumptionEvalFuel mainEntryName
      (some (mainEntryName, mainBorrowedExitBlock)) with
  | none => simp [hpause] at ok
  | some po =>
    cases po with
    | returned _ _ _ => simp [hpause] at ok
    | paused pf =>
      cases hfull : evalEntry prog resumptionEvalFuel mainEntryName none with
      | none => simp [hpause, hfull] at ok
      | some fo =>
        cases fo with
        | paused _ => simp [hpause, hfull] at ok
        | returned fv fullLocals fullSt =>
          cases fv with
          | word fullVal =>
            cases hres : resumeFrame prog resumptionEvalFuel pf with
            | none => simp [hpause, hfull, hres] at ok
            | some triple =>
              rcases triple with ⟨rv, resLocals, resSt⟩
              cases rv with
              | word resVal =>
                simp only [hpause, hfull, hres, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  List.isEmpty_iff, List.all_eq_true] at ok
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbrk, hresVal⟩, hfullVal⟩, _⟩, hfullEmpty⟩,
                  htraceEq⟩, _⟩, _⟩, hnodup⟩, hscan⟩, hreg⟩ := ok
                rw [hfullVal] at hfull
                rw [hresVal] at hres
                have hpfDebt := compiled_program_paused_live_debt prog resumptionEvalFuel
                  mainEntryName (some (mainEntryName, mainBorrowedExitBlock)) pf hpause
                obtain ⟨hchecked, hmnd, hbal, honce⟩ :=
                  compiled_program_exhausted_once prog resumptionEvalFuel mainEntryName
                    (.word expectedTotal) fullLocals fullSt hfull hfullEmpty
                have hregProp : ∀ a ∈ postMintOf fullSt.trace,
                    registered (fullSt.mintKinds.map Prod.fst) a := by
                  intro a ha
                  have hr := hreg a ha
                  cases a <;> simp [registered] at hr ⊢ <;> exact hr
                have helem := elements_exhausted hmnd (postMintOf fullSt.trace) hregProp
                  (fun i hi => hscan i hi)
                exact ⟨pf, fullLocals, fullSt, resLocals, resSt, rfl, hbrk, hpfDebt,
                  by rw [hfullVal], hres,
                  htraceEq, hfullEmpty, hchecked, hmnd, hbal, honce, helem.2.1⟩
              | flag _ | unit | pair _ _ | data _ _ _ _ => simp [hpause, hfull, hres] at ok
          | flag _ | unit | pair _ _ | data _ _ _ _ => simp [hpause, hfull] at ok

/-- End-to-end source-to-custody theorem for `linear_generator_transfers_linear_items_across_resumption.ves`:
    borrowed `break` leaves the outer cursor, active inner delegated frame, active
    continuations, and captured ticket live; owned resumption returns `42`, retires
    every derived occurrence serial once (`liveDebt_balance` + `elements_exhausted`). -/
theorem resumption_end_to_end :
    ∃ pf fullLocals fullSt resLocals resSt,
      evalEntry resumptionProgram resumptionEvalFuel mainEntryName
        (some (mainEntryName, mainBorrowedExitBlock)) = some (.paused pf) ∧
      checkBorrowedBreakState firstTicketAmount pf = true ∧
      liveDebt [] pf.state.trace = some pf.state.live ∧
      evalEntry resumptionProgram resumptionEvalFuel mainEntryName none =
        some (.returned (.word expectedResumptionTotal) fullLocals fullSt) ∧
      resumeFrame resumptionProgram resumptionEvalFuel pf =
        some (.word expectedResumptionTotal, resLocals, resSt) ∧
      resSt.trace = fullSt.trace ∧
      fullSt.live = [] ∧
      FrameChecked fullSt.trace ∧
      (fullSt.mintKinds.map Prod.fst).Nodup ∧
      (∀ r, (frameToActs fullSt.trace).count (.mint r) =
        (frameToActs fullSt.trace).count (.consume r)) ∧
      (∀ id ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs fullSt.trace).count (.mint id) = 1 ∧
        (frameToActs fullSt.trace).count (.consume id) = 1) ∧
      (∀ i ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs (postMintOf fullSt.trace)).count (.consume i) = 1) :=
  checkSplitAndResume_sound resumptionProgram expectedResumptionTotal
    (checkBorrowedBreakState firstTicketAmount) resumption_split_and_resume_ok

/-- End-to-end theorem for the equal-valued tickets control (`14`, `14`, `14` -> `42`). -/
theorem equal_tickets_end_to_end :
    ∃ pf fullLocals fullSt resLocals resSt,
      evalEntry equalTicketsProgram resumptionEvalFuel mainEntryName
        (some (mainEntryName, mainBorrowedExitBlock)) = some (.paused pf) ∧
      checkBorrowedBreakState equalTicketAmount pf = true ∧
      liveDebt [] pf.state.trace = some pf.state.live ∧
      evalEntry equalTicketsProgram resumptionEvalFuel mainEntryName none =
        some (.returned (.word expectedResumptionTotal) fullLocals fullSt) ∧
      resumeFrame equalTicketsProgram resumptionEvalFuel pf =
        some (.word expectedResumptionTotal, resLocals, resSt) ∧
      resSt.trace = fullSt.trace ∧
      fullSt.live = [] ∧
      FrameChecked fullSt.trace ∧
      (fullSt.mintKinds.map Prod.fst).Nodup ∧
      (∀ r, (frameToActs fullSt.trace).count (.mint r) =
        (frameToActs fullSt.trace).count (.consume r)) ∧
      (∀ id ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs fullSt.trace).count (.mint id) = 1 ∧
        (frameToActs fullSt.trace).count (.consume id) = 1) ∧
      (∀ i ∈ fullSt.mintKinds.map Prod.fst,
        (frameToActs (postMintOf fullSt.trace)).count (.consume i) = 1) :=
  checkSplitAndResume_sound equalTicketsProgram expectedResumptionTotal
    (checkBorrowedBreakState equalTicketAmount) equal_tickets_split_and_resume_ok

end Vesper.LinearGeneratorResumptionProof

#print axioms Vesper.LinearGeneratorResumptionProof.resumption_split_and_resume_ok
#print axioms Vesper.LinearGeneratorResumptionProof.equal_tickets_split_and_resume_ok
#print axioms Vesper.LinearGeneratorResumptionProof.compiled_program_paused_live_debt
#print axioms Vesper.LinearGeneratorResumptionProof.checkSplitAndResume_sound
#print axioms Vesper.LinearGeneratorResumptionProof.resumption_end_to_end
#print axioms Vesper.LinearGeneratorResumptionProof.equal_tickets_end_to_end
