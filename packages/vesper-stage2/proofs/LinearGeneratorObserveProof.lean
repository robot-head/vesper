import ObserveExtract
import LinearExhaustionBridge

/-!
Custody and Chrono-journal invariants proved directly against the Lean code
emitted by `vesper emit --emit lean` from `packages/vesper-run/src/observe.ves`
and `packages/vesper-check-data/src/util.ves`, connected to
`Vesper.LinearExhaustionBridge.liveDebt_balance`.
-/

namespace Vesper.LinearGeneratorObserveProof

open Vesper
open Vesper.LinearExhaustionBridge

/-- Capacity limit for tracked linear resource entries (`MAX_RESOURCES`). -/
def maxResources : Nat := 4096

/-- Capacity limit for combined mint and consume events (`MAX_EVENTS`). -/
def maxEvents : Nat := 8192

/-- State byte denoting a live resource entry (`ENTRY_LIVE`). -/
def entryLiveByte : UInt8 := 1

/-- State byte denoting a consumed resource entry (`ENTRY_CONSUMED`). -/
def entryConsumedByte : UInt8 := 0

/-- Chrono journal tag for resource allocation (`MINT`). -/
def chronoTagMint : UInt64 := 0

/-- Chrono journal tag for a sink move (`SINK_MOVE`). -/
def chronoTagSinkMove : UInt64 := 1

/-- Chrono journal tag for linear unpacking / retirement (`UNPACK`). -/
def chronoTagUnpack : UInt64 := 3

/-- Test kind tag for the `Ticket` linear struct. -/
def kindTicket : UInt32 := 101

/-- Test kind tag for the outer delegated generator cursor. -/
def kindOuterCursor : UInt32 := 102

/-- Test kind tag for the inner delegated generator frame. -/
def kindInnerFrame : UInt32 := 103

/-- Test kind tag for the active outer continuation enum. -/
def kindOuterCont : UInt32 := 104

/-- Test kind tag for the active inner continuation enum. -/
def kindInnerCont : UInt32 := 105

/-- Expected count of live linear values immediately after borrowed `break`. -/
def pausedLiveCount : Nat := 5

/-- Translate the Chrono structural journal (`MINT` / `UNPACK`) to `FrameAction`s.
    `SINK_MOVE` events preserve custody without minting or retiring debt. -/
def historyToFrameTrace (hist : Array Observation) : List FrameAction :=
  hist.toList.filterMap fun ev =>
    if ev.tag == chronoTagMint then
      some (.mint ev.target.toNat)
    else if ev.tag == chronoTagUnpack then
      some (.consume ev.target.toNat)
    else
      none

/-- Count entries whose state byte equals `entryLiveByte`. -/
def liveEntryCount (o : Obs) : Nat :=
  o.states.toList.count entryLiveByte

/-- Helper simplifying `journal` when `o` is not truncated and below `maxEvents`. -/
theorem journal_append (o : Obs) (tag target : UInt64)
    (hnot : o.truncated = false) (hcap : o.history.size < maxEvents) :
    journal o tag target = ((), { o with history := o.history.push ⟨tag, target, o.span⟩ }) := by
  have hlt : ¬ (Nat.toUInt64 o.history.size ≥ (8192 : UInt64)) := by
    change ¬ (8192 ≤ (Nat.toUInt64 o.history.size).toNat)
    have hsize : (Nat.toUInt64 o.history.size).toNat = o.history.size := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold maxEvents at hcap; omega)
    rw [hsize]
    unfold maxEvents at hcap
    omega
  simp [journal, hnot, hlt]

/-- `obs_mint` appends a fresh `entryLiveByte` slot, increments `events`, returns
    the 1-based serial `n32 (entry_kinds.size + 1)`, and marks that slot live. -/
theorem obs_mint_allocates_fresh_live (o : Obs) (kind : UInt32)
    (hnot : o.truncated = false)
    (hres : o.entry_kinds.size < maxResources)
    (hevt : o.events.toNat < maxEvents)
    (hlen : o.states.size = o.entry_kinds.size)
    (hhist : o.chrono = true → o.history.size < maxEvents) :
    let (serial, o') := obs_mint o kind
    serial = n32 (Nat.toUInt64 (o.entry_kinds.size + 1)) ∧
    o'.entry_kinds = o.entry_kinds.push kind ∧
    o'.states = o.states.push entryLiveByte ∧
    o'.events = inc o.events ∧
    obs_entry_live o' (Nat.toUInt64 o.entry_kinds.size) = true ∧
    (o.chrono = true →
      o'.history = o.history.push ⟨chronoTagMint, Nat.toUInt64 (o.entry_kinds.size + 1), o.span⟩) := by
  have hresLt : ¬ (Nat.toUInt64 o.entry_kinds.size ≥ (4096 : UInt64)) := by
    change ¬ (4096 ≤ (Nat.toUInt64 o.entry_kinds.size).toNat)
    have hsz : (Nat.toUInt64 o.entry_kinds.size).toNat = o.entry_kinds.size := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold maxResources at hres; omega)
    rw [hsz]
    unfold maxResources at hres
    omega
  have hevtLt : ¬ (o.events ≥ (8192 : UInt64)) := by
    change ¬ (8192 ≤ o.events.toNat)
    unfold maxEvents at hevt
    omega
  have hidxNat : (Nat.toUInt64 o.entry_kinds.size).toNat = o.entry_kinds.size := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold maxResources at hres; omega)
  have hmod : o.states.size % 18446744073709551616 = o.states.size :=
    Nat.mod_eq_of_lt (by unfold maxResources at hres; omega)
  have hltS : ¬ (4096 ≤ UInt64.ofNat o.states.size) := by
    change ¬ (4096 ≤ o.states.size % 18446744073709551616)
    rw [hmod]
    unfold maxResources at hres
    omega
  cases hch : o.chrono with
  | false =>
    simp [obs_mint, obs_entry_live, u8_at, hnot, hevtLt, hch, entryLiveByte,
      Array.size_push, ← hlen, hmod, hltS]
  | true =>
    have hh : o.history.size < maxEvents := hhist hch
    have hltH : ¬ (8192 ≤ UInt64.ofNat o.history.size) := by
      change ¬ (8192 ≤ o.history.size % 18446744073709551616)
      rw [Nat.mod_eq_of_lt (by unfold maxEvents at hh; omega)]
      unfold maxEvents at hh; omega
    simp [obs_mint, obs_entry_live, u8_at, journal, hnot, hevtLt, hch, entryLiveByte,
      Array.size_push, ← hlen, hmod, hltS, hltH, chronoTagMint]

/-- `obs_sink` never changes `entry_kinds`, `states`, or `events`. -/
theorem obs_sink_preserves_states (o : Obs) (serial : UInt32) :
    let o' := (obs_sink o serial).2
    o'.entry_kinds = o.entry_kinds ∧
    o'.states = o.states ∧
    o'.events = o.events := by
  simp only [obs_sink, journal, «$block_obs_sink_0», «$block_obs_sink_1»,
    «$block_obs_sink_2», «$block_obs_sink_3», «$block_obs_sink_4»,
    «$block_obs_sink_5», «$block_obs_sink_6», «$block_journal_0»,
    «$block_journal_1», «$block_journal_2», «$block_journal_3»,
    «$block_journal_4», «$block_journal_5», «$block_journal_6», Id.run, Pure.pure]
  repeat (first | split | simp)

/-- Once a live serial is consumed by `obs_consume`, its state byte becomes
    `entryConsumedByte` and a second `obs_consume` on the same serial is a no-op. -/
theorem obs_consume_retires_live_once (o : Obs) (serial : UInt32)
    (hne : serial ≠ 0)
    (hlive : obs_entry_live o (w serial - 1) = true) :
    let o1 := (obs_consume o serial).2
    o1.entry_kinds = o.entry_kinds ∧
    obs_entry_live o1 (w serial - 1) = false ∧
    obs_consume o1 serial = ((), o1) := by
  have hneBool : (serial == (0 : UInt32)) = false := beq_eq_false_iff_ne.mpr hne
  have hslotEq : u8_at o.states (w serial - 1) = (1 : UInt8) := by
    simpa [obs_entry_live] using hlive
  have hne1 : (u8_at o.states (w serial - 1) != (1 : UInt8)) = false := by
    simp [hslotEq]
  have hlt : (w serial - 1).toNat < o.states.size := by
    unfold u8_at at hslotEq
    simp only [«$block_u8_at_0», Id.run, Pure.pure] at hslotEq
    cases hget : o.states[(w serial - 1).toNat]? with
    | none =>
      simp [hget, «$block_u8_at_1»] at hslotEq
    | some val =>
      exact (Array.getElem?_eq_some_iff.mp hget).1
  have hshape :
      ((obs_consume o serial).2).entry_kinds = o.entry_kinds ∧
      ((obs_consume o serial).2).states = o.states.setIfInBounds (w serial - 1).toNat (0 : UInt8) := by
    cases hch : o.chrono with
    | false =>
      simp only [obs_consume, «$block_obs_consume_0», hneBool, Bool.false_eq_true, ite_false,
        «$block_obs_consume_2», «$block_obs_consume_3», hne1, «$block_obs_consume_6»,
        «$block_obs_consume_7», hch, «$block_obs_consume_10», «$block_obs_consume_11»,
        Id.run, Pure.pure]
      split <;> simp [«$block_obs_consume_12», «$block_obs_consume_13», «$block_obs_consume_14»]
    | true =>
      simp only [obs_consume, «$block_obs_consume_0», hneBool, Bool.false_eq_true, ite_false,
        «$block_obs_consume_2», «$block_obs_consume_3», hne1, «$block_obs_consume_6»,
        «$block_obs_consume_7», hch, ite_true, «$block_obs_consume_9»,
        «$block_obs_consume_11», Id.run, Pure.pure]
      split <;> simp [«$block_obs_consume_12», «$block_obs_consume_13», «$block_obs_consume_14»]
  generalize hO1 : (obs_consume o serial).2 = o1 at hshape ⊢
  have hbyte : u8_at o1.states (w serial - 1) = (0 : UInt8) := by
    simp [u8_at, hshape.2, hlt]
  have hliveF : obs_entry_live o1 (w serial - 1) = false := by
    simp [obs_entry_live, hbyte]
  have hnoop : obs_consume o1 serial = ((), o1) := by
    simp [obs_consume, hneBool, hbyte]
  exact ⟨hshape.1, hliveF, hnoop⟩

/-- Run the 6-occurrence delegated-resumption observer lifecycle (matching the
    outer cursor, inner delegated frame, active outer/inner continuations,
    captured ticket, and first yielded ticket), returning the paused snapshot
    after borrowed `break` and the completed snapshot after owned resumption. -/
def runResumptionObserver : Obs × Obs :=
  let o0 := (begin_chrono default).2
  let (sCap, o1) := obs_mint o0 kindTicket
  let (sCur, o2) := obs_mint o1 kindOuterCursor
  let (sInner, o3) := obs_mint o2 kindInnerFrame
  let (sOuterCont, o4) := obs_mint o3 kindOuterCont
  let (sInnerCont, o5) := obs_mint o4 kindInnerCont
  let (sFirst, o6) := obs_mint o5 kindTicket
  let o7 := (obs_sink o6 sCur).2
  let o8 := (obs_sink o7 sInner).2
  let oPaused := (obs_consume o8 sFirst).2
  let o9 := (obs_sink oPaused sCur).2
  let o10 := (obs_consume o9 sInnerCont).2
  let o11 := (obs_consume o10 sOuterCont).2
  let o12 := (obs_consume o11 sInner).2
  let o13 := (obs_consume o12 sCap).2
  let oDone := (obs_consume o13 sCur).2
  (oPaused, oDone)

/-- Check that `runResumptionObserver` keeps 5 entries live across borrowed `break`
    (retiring only the first yielded ticket), retires all entries on owned
    resumption without truncation, and produces a balanced `FrameChecked` trace
    whose `MINT` and `UNPACK` events match 1-to-1. -/
def checkResumptionObserverLifecycle : Bool :=
  let (paused, done) := runResumptionObserver
  let pausedTrace := historyToFrameTrace paused.history
  let doneTrace := historyToFrameTrace done.history
  !paused.truncated &&
  !done.truncated &&
  liveEntryCount paused == pausedLiveCount &&
  obs_entry_live paused 0 &&
  obs_entry_live paused 1 &&
  obs_entry_live paused 2 &&
  obs_entry_live paused 3 &&
  obs_entry_live paused 4 &&
  !(obs_entry_live paused 5) &&
  liveEntryCount done == 0 &&
  done.entry_kinds.size == 6 &&
  (liveDebt [] pausedTrace).isSome &&
  (liveDebt [] doneTrace == some [])

/-- Kernel-checked observer lifecycle for the delegated resumption fixture. -/
theorem obs_resumption_lifecycle_ok : checkResumptionObserverLifecycle = true := by
  decide +kernel

/-- Omitting the final cursor consume leaves non-empty `liveDebt` in `historyToFrameTrace`. -/
def checkOmittedCursorConsume : Bool :=
  let o0 := (begin_chrono default).2
  let (sCur, o1) := obs_mint o0 kindOuterCursor
  let o2 := (obs_sink o1 sCur).2
  liveDebt [] (historyToFrameTrace o2.history) == some [1]

/-- Kernel-checked negative control: `obs_sink` alone never retires a cursor. -/
theorem obs_omitted_cursor_leaves_live_debt : checkOmittedCursorConsume = true := by
  decide +kernel

/-- Connect the completed observer journal directly to
    `Vesper.LinearExhaustionBridge.liveDebt_balance`. -/
theorem obs_resumption_trace_balanced :
    let doneTrace := historyToFrameTrace runResumptionObserver.2.history
    FrameChecked doneTrace ∧
    ∀ r, (frameToActs doneTrace).count (.mint r) =
      (frameToActs doneTrace).count (.consume r) := by
  have ok := obs_resumption_lifecycle_ok
  unfold checkResumptionObserverLifecycle at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have hdone : FrameChecked (historyToFrameTrace runResumptionObserver.2.history) := by
    exact ok.2
  exact ⟨hdone, fun r => frame_balance hdone r⟩

end Vesper.LinearGeneratorObserveProof

#print axioms Vesper.LinearGeneratorObserveProof.journal_append
#print axioms Vesper.LinearGeneratorObserveProof.obs_mint_allocates_fresh_live
#print axioms Vesper.LinearGeneratorObserveProof.obs_sink_preserves_states
#print axioms Vesper.LinearGeneratorObserveProof.obs_consume_retires_live_once
#print axioms Vesper.LinearGeneratorObserveProof.obs_resumption_lifecycle_ok
#print axioms Vesper.LinearGeneratorObserveProof.obs_omitted_cursor_leaves_live_debt
#print axioms Vesper.LinearGeneratorObserveProof.obs_resumption_trace_balanced
