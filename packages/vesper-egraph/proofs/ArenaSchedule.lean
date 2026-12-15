namespace Vesper.ArenaCorrespondence
open HandlerGrades

-- A different calling environment may be supplied at every allocation,
-- including after branches whose selection depends on earlier addresses.
inductive Caller where
  | arm (registers stack output : ArenaArm.Memory)
  | x86 (state : VesperProofs.ArenaX86.Caller)

abbrev Reply := Option (UInt64 × UInt64 × UInt64)

-- Outer none indicates a trap, bad status or invalid discriminant.
-- Inner none is the allocator's ordinary refusal.
def decodeReply (status tag address cursor work : UInt64) : Option Reply :=
  if status ≠ 0 then none
  else if tag = 0 then some none
  else if tag = 1 then some (some (address, cursor, work))
  else none

def armReply : Option ArenaArm.Return → Option Reply
  | some (status, tag, address, cursor, work) => decodeReply status tag address cursor work
  | none => none

def x86Reply : Option VesperProofs.ArenaX86.Observation → Option Reply
  | none => none
  | some obs =>
    match obs.status, obs.result with
    | .word status, ((_, .word tag), (_, .word address), (_, .word cursor), (_, .word work)) =>
      decodeReply status tag address cursor work
    | _, _ => none

def callLinked (p n lim al : UInt64) : Caller → Option Reply
  | .arm regs stack out =>
    armReply (ArenaArm.invoke allocator_dynamic_arm (ArenaArm.entry p n lim al regs stack out))
  | .x86 state =>
    x86Reply (VesperProofs.ArenaX86.run allocator_dynamic_x86 state p n lim al)

theorem linked_dispatch (p n lim al : UInt64) (caller : Caller) :
    callLinked p n lim al caller = some (dispatch_arena p n lim al) := by
  cases caller with
  | arm regs stack out =>
    refine (congrArg armReply (ArenaArm.emitted_result p n lim al regs stack out)).trans ?_
    cases dispatch_arena p n lim al with
    | none => rfl
    | some x => obtain ⟨_, _, _⟩ := x; rfl
  | x86 state =>
    refine (congrArg x86Reply (VesperProofs.ArenaX86.emitted_result state p n lim al)).trans ?_
    cases dispatch_arena p n lim al with
    | none => rfl
    | some x => obtain ⟨_, _, _⟩ := x; rfl

def linkedRun (s : Scope) (callers : List UInt64 → Caller) (history : List UInt64)
    (cursor : UInt64) : Schedule Program → Option Result
  | .done body =>
    some (viaPrelude (arena s.limit.toNat) body (finish (arena s.limit.toNat)) cursor.toNat)
  | .alloc a next =>
    match callLinked cursor a.bytes s.limit a.alignment (callers history) with
    | none => none
    | some none => some ⟨(.value s.limit.toNat, cursor.toNat), 0⟩
    | some (some (address, state, work)) =>
      (linkedRun s callers (address :: history) state (next address.toNat)).map (charge work.toNat)

theorem linked_run (s : Scope) (callers : List UInt64 → Caller) (history : List UInt64)
    (cursor : UInt64) (jobs : Schedule Program) :
    linkedRun s callers history cursor jobs = some (runDynamic s cursor jobs) := by
  induction jobs generalizing cursor history with
  | done => rfl
  | alloc a next ih =>
    rw [linkedRun, linked_dispatch, runDynamic]
    cases dispatch_arena cursor a.bytes s.limit a.alignment with
    | none => rfl
    | some result =>
      obtain ⟨address, state, work⟩ := result
      simp only [ih, Option.map_some]

theorem linked_sequence (s : Scope) (callers : List UInt64 → Caller)
    (cursor : UInt64) (jobs : Schedule Program)
    (positive : along (fun _ a => a.alignment ≠ 0) cursor.toNat jobs) :
    linkedRun s callers [] cursor jobs =
      some (viaPrelude (arena s.limit.toNat) (dispatchAll cursor.toNat jobs)
        (finish (arena s.limit.toNat)) cursor.toNat) := by
  rw [linked_run, dynamic_sequence s cursor jobs positive]

end Vesper.ArenaCorrespondence
