import Std
import Lean.Elab.BuiltinTerm

/- A single worker-local stack lease. The driver owns it while a read
   is outstanding. A request identity includes its park generation.
   A cancellation acknowledgement is distinct from a physical completion.
   Each transition consumes the old state, including the cleanup state. -/
namespace Vesper.FiberLease

structure Lease where
  worker : Nat
  base : Nat
  fiber : Nat
  deriving DecidableEq

inductive Phase where
  | running | yielded | reading | exited
  deriving DecidableEq

structure State (α : Type) where
  lease : Lease
  generation : Nat
  phase : Phase
  cancelled : Bool
  published : α
  draft : α

inductive Event (α : Type) where
  | write (value : α)
  | parkYield | submit | cancel | acknowledge
  | resumeYield (generation : Nat)
  | complete (generation : Nat)
  | commit | unwind

variable {α : Type} {valid : α → Prop} {s t : State α} {e : Event α}

-- Only the publication edge requires the draft invariant. A draft may
-- temporarily break it while parked, including during cleanup I/O.
inductive Step (valid : α → Prop) (s : State α) : Event α → State α → Prop where
  | write (h : s.phase = .running) (v : α) :
      Step valid s (.write v) { s with draft := v }
  | parkYield (h : s.phase = .running) :
      Step valid s .parkYield { s with phase := .yielded, generation := s.generation + 1 }
  | submit (h : s.phase = .running) :
      Step valid s .submit { s with phase := .reading, generation := s.generation + 1 }
  | cancel (h : s.phase ≠ .exited) :
      Step valid s .cancel { s with cancelled := true }
  | acknowledge (h : s.phase = .reading) (c : s.cancelled = true) :
      Step valid s .acknowledge s
  | resumeYield (h : s.phase = .yielded) :
      Step valid s (.resumeYield s.generation) { s with phase := .running }
  | complete (h : s.phase = .reading) :
      Step valid s (.complete s.generation) { s with phase := .running }
  | commit (h : s.phase = .running) (c : s.cancelled = false) (v : valid s.draft) :
      Step valid s .commit { s with published := s.draft, phase := .exited }
  | unwind (h : s.phase = .running) :
      Step valid s .unwind { s with draft := s.published, phase := .exited }

inductive Run (valid : α → Prop) : State α → List (Event α) → State α → Prop where
  | nil {s : State α} : Run valid s [] s
  | cons {s t u : State α} {e : Event α} {es : List (Event α)} :
      Step valid s e u → Run valid u es t → Run valid s (e :: es) t

variable {es : List (Event α)}

theorem stable_lease (run : Run valid s es t) :
    t.lease = s.lease ∧ s.generation ≤ t.generation := by
  induction run with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons step _ ih =>
    refine ⟨ih.1.trans ?_, Nat.le_trans ?_ ih.2⟩ <;> cases step <;> simp

theorem publication_safe (run : Run valid s es t) (initial : valid s.published) :
    valid t.published := by
  induction run with
  | nil => exact initial
  | cons step _ ih => apply ih; cases step <;> assumption

theorem cancellation_preserves_publication (run : Run valid s es t)
    (cancel : s.cancelled = true) :
    t.cancelled = true ∧ t.published = s.published := by
  induction run with
  | nil => exact ⟨cancel, rfl⟩
  | cons step _ ih => cases step <;> simp_all

theorem reading_requires_completion (run : Run valid s es t)
    (park : s.phase = .reading) (done : t.phase = .exited) :
    Event.complete s.generation ∈ es := by
  induction run with
  | nil => simp_all
  | cons step _ ih => cases step <;> simp_all

theorem no_resume_after_exit (run : Run valid s es t) (done : s.phase = .exited) :
    es = [] ∧ t = s := by
  cases run with
  | nil => exact ⟨rfl, rfl⟩
  | cons step _ => cases step <;> simp_all

-- Each accepted terminal completion removes exactly its own ticket.
-- The list represents indices whose terminal slot is still empty.
structure Barrier where
  epoch : Nat
  pending : List Nat

def terminal (b : Barrier) (epoch index : Nat) : Barrier :=
  if epoch = b.epoch then { b with pending := b.pending.erase index } else b

theorem stale_completion (b : Barrier) (epoch index : Nat) (old : epoch ≠ b.epoch) :
    terminal b epoch index = b := by simp [terminal, old]

theorem repeated_completion (b : Barrier) (index : Nat) (unique : b.pending.Nodup) :
    let next := terminal b b.epoch index
    terminal next b.epoch index = next := by
  simp [terminal]
  exact unique.not_mem_erase

def drain (b : Barrier) : List (Nat × Nat) → Barrier
  | [] => b
  | (epoch, index) :: rest => drain (terminal b epoch index) rest

theorem barrier_exact (b : Barrier) (unique : b.pending.Nodup)
    (events : List (Nat × Nat)) (index : Nat) :
    index ∈ (drain b events).pending ↔
    index ∈ b.pending ∧ (b.epoch, index) ∉ events := by
  induction events generalizing b with
  | nil => simp [drain]
  | cons event events ih =>
    obtain ⟨epoch, ticket⟩ := event
    have fresh : (terminal b epoch ticket).pending.Nodup := by
      unfold terminal
      split
      · exact unique.erase _
      · exact unique
    rw [drain, ih _ fresh]
    by_cases current : epoch = b.epoch
    · subst epoch
      simp [terminal, unique.mem_erase_iff]
      grind
    · simp [terminal, current, Ne.symm current]

theorem barrier_ready (b : Barrier) (unique : b.pending.Nodup)
    (events : List (Nat × Nat)) :
    (drain b events).pending = [] ↔ ∀ i ∈ b.pending, (b.epoch, i) ∈ events := by
  simp only [List.eq_nil_iff_forall_not_mem, barrier_exact b unique]
  simp

-- The shard represents the pending set by a table of terminal results
-- and a separate remaining count. Only the admitted prefix is live.
structure Tickets where
  epoch : Nat
  count : Nat
  slot : Nat → Option UInt64
  remaining : Nat

def Tickets.fresh (epoch count : Nat) : Tickets :=
  ⟨epoch, count, fun _ => none, count⟩

def Tickets.completeAt (t : Tickets) (epoch index : Nat) (result : UInt64) : Tickets :=
  if epoch = t.epoch ∧ index < t.count ∧ t.slot index = none then
    { t with remaining := t.remaining - 1,
             slot := fun i => if i = index then some result else t.slot i }
  else t

structure Represents (t : Tickets) (b : Barrier) : Prop where
  generation : t.epoch = b.epoch
  unique : b.pending.Nodup
  counter : t.remaining = b.pending.length
  empty : ∀ i, i ∈ b.pending ↔ i < t.count ∧ t.slot i = none

theorem complete_at (t : Tickets) (b : Barrier) (h : Represents t b)
    (e i : Nat) (result : UInt64) :
    Represents (t.completeAt e i result) (terminal b e i) ∧
    ((e = t.epoch ∧ i < t.count ∧ t.slot i = none) → 0 < t.remaining) := by
  by_cases current : e = b.epoch
  · subst e
    by_cases pending : i ∈ b.pending
    · have ok := (h.empty i).mp pending
      have decr := List.length_erase_of_mem pending
      have pos := List.length_pos_of_mem pending
      simp only [Tickets.completeAt, h.generation, ok.1, ok.2, terminal, and_self, ite_true]
      refine ⟨⟨rfl, h.unique.erase _, ?_, ?_⟩, ?_⟩
      · simp [h.counter, decr]
      · intro j
        by_cases same : j = i
        · subst j
          simp [h.unique.not_mem_erase]
        · simp [h.unique.mem_erase_iff, same, h.empty]
      · simp [h.counter, pos]
    · have absent := mt (h.empty i).mpr pending
      simp [Tickets.completeAt, terminal, h.generation, absent, List.erase_of_not_mem pending, h]
  · simp [Tickets.completeAt, terminal, h.generation, current, h]

def Tickets.deliver (t : Tickets) : List ((Nat × Nat) × UInt64) → Tickets
  | [] => t
  | ((e, i), value) :: rest => (t.completeAt e i value).deliver rest

theorem batch_barrier (epoch n : Nat) (events : List ((Nat × Nat) × UInt64)) :
    ((Tickets.fresh epoch n).deliver events).remaining = 0 ↔
      ∀ i, i < n → (epoch, i) ∈ events.map Prod.fst := by
  have run (t : Tickets) (b : Barrier) (h : Represents t b) :
      Represents (t.deliver events) (drain b (events.map Prod.fst)) := by
    induction events generalizing t b with
    | nil => exact h
    | cons event rest ih =>
      obtain ⟨⟨e, i⟩, v⟩ := event
      exact ih _ _ (complete_at t b h e i v).1
  let b : Barrier := ⟨epoch, List.range n⟩
  have initial : Represents (Tickets.fresh epoch n) b :=
    ⟨rfl, List.nodup_range, by simp [Tickets.fresh, b], by simp [Tickets.fresh, b]⟩
  rw [(run _ _ initial).counter, List.length_eq_zero_iff, barrier_ready b initial.unique]
  simp [b]

end Vesper.FiberLease

namespace Vesper.FiberLease.Worker

/-! The ABI and standalone scheduler use the same Rust policy module.
Read all three bodies, rejecting unsupported syntax, including extra code
after a return. The interpreted fragment operates on booleans, unsigned
comparisons, checked subtraction, and optional terminal results. -/

-- Reify only the input bytes. Decoding a long string literal inside the
-- kernel exceeds the native auditor's memory budget. All tokenization,
-- parsing and evaluation still run in the kernel.
open Lean Elab in
local elab "rust_bytes " path:str : term => do
  let .lit (.strVal text) ← Term.elabTerm (← `(include_str $path)) none
    | throwError "expected a Rust source literal"
  Meta.mkListLit (mkConst ``UInt8) (text.toUTF8.data.toList.map toExpr)

def source : List UInt8 := rust_bytes "../crates/vesper-fiber-abi/src/escrow/policy.rs"

inductive Test where
  | current | admitted | vacant | finished | uncancelled | empty
  | occupied | cancelled | outstanding
  deriving DecidableEq

def parseTest : List String → Option Test
  | ["current", "==", "issued"] => some .current
  | ["index", "<", "count"] => some .admitted
  | ["!occupied"] => some .vacant
  | ["occupied"] => some .occupied
  | ["completed"] => some .finished
  | ["!cancelled"] => some .uncancelled
  | ["cancelled"] => some .cancelled
  | ["remaining", "==", "0"] => some .empty
  | ["remaining", "!=", "0"] => some .outstanding
  | _ => none

structure Policy where
  terminal : List Test
  decrement : Nat
  claim : List Test
  poll : List Test
  defaultResult : UInt64
  deriving DecidableEq

-- The grammar consists entirely of ASCII tokens. Scan the original bytes
-- so kernel replay need not decode the whole file through String.toList.
def tokens (src : List UInt8) : List String :=
  let chars := src.map fun byte => Char.ofNat byte.toNat
  (chars.splitOnP Char.isWhitespace).filterMap
    fun word => if word.isEmpty then none else some (String.ofList word)

def conjunction (words : List String) : Option (List Test) :=
  (words.splitOn "&&").mapM parseTest

noncomputable def parse (src : List UInt8) : Option Policy := do
  let [[], terminal, claim, poll] := (tokens src).splitOn "pub(super)" | none
  let [["fn", "remaining_after(", "current:", "u64,", "issued:", "u64,", "index:", "usize,",
       "count:", "usize,", "occupied:", "bool,", "remaining:", "usize,", ")", "->",
       "Option<usize>"], "if" :: condition, [update, "}", "else"], ["None", "}", "}"]] :=
    terminal.splitOn "{" | none
  let terminal ← conjunction condition
  let decrement ← match update with
    | "remaining.checked_sub(1)" => some 1
    | "remaining.checked_sub(2)" => some 2
    | _ => none
  let [["fn", "can_claim(completed:", "bool,", "cancelled:", "bool,", "remaining:", "usize)",
        "->", "bool"], body] := claim.splitOn "{" | none
  let [expression, []] := body.splitOn "}" | none
  let claim ← conjunction expression
  let [["fn", "poll_argument(remaining:", "usize,", "first:", "Option<u64>)", "->", "Option<u64>"],
       "if" :: barrier, [first, "}", "else"], ["None", "}", "}"]] := poll.splitOn "{" | none
  let poll ← conjunction barrier
  let defaultResult ← match first with
    | "Some(first.unwrap_or_default())" => some 0
    | "Some(first.unwrap_or(1))" => some 1
    | _ => none
  return ⟨terminal, decrement, claim, poll, defaultResult⟩

def guards : Policy :=
  ⟨[.current, .admitted, .vacant], 1, [.finished, .uncancelled, .empty], [.empty], 0⟩

theorem decoded : parse source = some guards := by decide +kernel

structure Inputs where
  current : Nat := 0
  issued : Nat := 0
  index : Nat := 0
  count : Nat := 0
  occupied : Bool := false
  completed : Bool := false
  cancelled : Bool := false
  remaining : Nat

def Test.eval (a : Inputs) : Test → Bool
  | .current => a.current == a.issued
  | .admitted => a.index < a.count
  | .vacant => !a.occupied
  | .occupied => a.occupied
  | .finished => a.completed
  | .uncancelled => !a.cancelled
  | .cancelled => a.cancelled
  | .empty => a.remaining == 0
  | .outstanding => a.remaining != 0

def Policy.remainingAfter (p : Policy) (t : Tickets) (issued index : Nat) : Option Nat :=
  let args : Inputs := {
    current := t.epoch, issued, index, count := t.count,
    occupied := (t.slot index).isSome, remaining := t.remaining
  }
  if p.terminal.all (Test.eval args) && p.decrement ≤ t.remaining then
    some (t.remaining - p.decrement)
  else none

def Policy.canClaim (p : Policy) (completed cancelled : Bool) (remaining : Nat) : Bool :=
  p.claim.all (Test.eval { completed, cancelled, remaining })

def Policy.pollArgument (p : Policy) (t : Tickets) : Option UInt64 :=
  if p.poll.all (Test.eval { remaining := t.remaining }) then
    some ((t.slot 0).getD p.defaultResult)
  else none

theorem claim_exact (completed cancelled : Bool) (remaining : Nat) :
    guards.canClaim completed cancelled remaining = true ↔
    completed = true ∧ cancelled = false ∧ remaining = 0 := by
  simp [Policy.canClaim, guards, Test.eval]

theorem poll_exact (t : Tickets) :
    guards.pollArgument t =
      if t.remaining = 0 then some ((t.slot 0).getD 0) else none := by
  simp [Policy.pollArgument, guards, Test.eval]

abbrev Completion := (Nat × Nat) × UInt64

def complete (p : Policy) (t : Tickets) (e : Completion) : Tickets :=
  match p.remainingAfter t e.1.1 e.1.2 with
  | none => t
  | some remaining =>
    {t with remaining, slot := fun i => if i = e.1.2 then some e.2 else t.slot i}

theorem completion_exact {t : Tickets} {b : Barrier} (rep : Represents t b) (e : Completion) :
    complete guards t e = t.completeAt e.1.1 e.1.2 e.2 := by
  obtain ⟨⟨epoch, index⟩, result⟩ := e
  have pos := (complete_at t b rep epoch index result).2
  simp [complete, Policy.remainingAfter, guards, Test.eval, Tickets.completeAt]
  split <;> split <;> simp_all <;> grind

inductive Owner where
  | task | retained | ring | free
  deriving DecidableEq

structure Cell where
  tickets : Tickets
  owner : Owner
  cancelled : Bool

def fresh (epoch n : Nat) : Cell := ⟨.fresh epoch n, .task, false⟩

/-- A cancellation edge records delivery once. An acknowledgement alone
does not deliver an I/O terminal. Poll outcomes may suspend repeatedly. -/
inductive Input where
  | terminal (cqe : Completion)
  | cancel | acknowledge | fault | recover | drop
  | exit (completed : Bool)
  | poll (ready : Bool)

inductive Action where
  | wait | retain | recover | claim | detach
  | invoke (argument : UInt64) (ready : Bool)
  deriving DecidableEq

def action (p : Policy) (s : Cell) : Input → Action
  | .fault => if s.owner = .task then .retain else .wait
  | .recover => if s.owner = .retained then .recover else .wait
  | .drop => if s.owner = .task then .detach else .wait
  | .exit completed =>
    if s.owner ≠ .task then .wait
    else if p.canClaim completed s.cancelled s.tickets.remaining then .claim
    else .detach
  | .poll ready =>
    if s.owner ≠ .ring then .wait else
    match p.pollArgument s.tickets with
    | none => .wait
    | some arg => .invoke arg ready
  | _ => .wait

def after (owner : Owner) : Action → Owner
  | .wait => owner
  | .retain => .retained
  | .recover => .task
  | .claim => .free
  | .detach => .ring
  | .invoke _ ready => if ready then .free else .ring

def advance (p : Policy) (s : Cell) (e : Input) : Cell where
  owner := after s.owner (action p s e)
  tickets := match e with
    | .terminal cqe => complete p s.tickets cqe
    | _ => s.tickets
  cancelled := match e with
    | .cancel => true
    | _ => s.cancelled

def run (p : Policy) (s : Cell) (events : List Input) : Cell :=
  events.foldl (advance p) s

def completions (events : List Input) : List Completion :=
  events.filterMap (fun e => match e with
    | .terminal cqe => some cqe
    | _ => none)

theorem ticket_history {s : Cell} {b : Barrier} (rep : Represents s.tickets b)
    (events : List Input) :
    (run guards s events).tickets = s.tickets.deliver (completions events) := by
  induction events generalizing s b with
  | nil => rfl
  | cons event events ih =>
    change (run guards (advance guards s event) events).tickets = _
    cases event with
    | terminal cqe =>
      have one : (advance guards s (.terminal cqe)).tickets =
          s.tickets.completeAt cqe.1.1 cqe.1.2 cqe.2 := completion_exact rep cqe
      have next := (complete_at s.tickets b rep cqe.1.1 cqe.1.2 cqe.2).1
      rw [ih (one.symm ▸ next), one]
      rfl
    | _ => exact ih (s := advance guards s _) rep

def actions (p : Policy) (s : Cell) : List Input → List Action
  | [] => []
  | e :: rest => action p s e :: actions p (advance p s e) rest

def attached : Owner → Nat
  | .task | .retained => 1
  | _ => 0

def queued : Owner → Nat
  | .ring => 1
  | _ => 0

def claimed : Action → Bool
  | .claim => true
  | _ => false

def detached : Action → Bool
  | .detach => true
  | _ => false

def reaped : Action → Bool
  | .invoke _ true => true
  | _ => false

private theorem one_event (p : Policy) (s : Cell) (e : Input) :
    let act := action p s e
    let next := (advance p s e).owner
    attached s.owner = attached next + (claimed act).toNat + (detached act).toNat ∧
    queued s.owner + (detached act).toNat = queued next + (reaped act).toNat := by
  cases owner : s.owner <;> cases e <;>
    simp [advance, action, owner, after, claimed, detached, reaped, attached, queued]
  · rename_i completed
    cases p.canClaim completed s.cancelled s.tickets.remaining <;> exact ⟨rfl, rfl⟩
  · rename_i ready
    cases p.pollArgument s.tickets <;> cases ready <;> exact ⟨rfl, rfl⟩

/-- The runtime may retain and recover a faulting task multiple times.
Every normal claim or detach consumes one attached lease. Each detach
must be accounted for by a queued entry or one successful cleanup. -/
theorem accounting (p : Policy) (s : Cell) (events : List Input) :
    let trace := actions p s events
    let last := (run p s events).owner
    attached s.owner = attached last + trace.countP claimed + trace.countP detached ∧
    queued s.owner + trace.countP detached = queued last + trace.countP reaped := by
  induction events generalizing s with
  | nil => simp [actions, run]
  | cons e es ih =>
    have one := one_event p s e
    have rest := ih (advance p s e)
    simp only [run, List.foldl_cons, actions, List.countP_cons] at *
    have bit (flag : Bool) : flag.toNat = if flag then 1 else 0 := by cases flag <;> rfl
    simp only [bit] at one
    omega

theorem fresh_rep (epoch n : Nat) :
    Represents (fresh epoch n).tickets ⟨epoch, List.range n⟩ :=
  ⟨rfl, List.nodup_range, by simp [fresh, Tickets.fresh], by simp [fresh, Tickets.fresh]⟩

def AllTerminal (epoch n : Nat) (events : List Input) : Prop :=
  ∀ i, i < n → (epoch, i) ∈ (completions events).map Prod.fst

theorem ready_iff (epoch n : Nat) (events : List Input) :
    (run guards (fresh epoch n) events).tickets.remaining = 0 ↔ AllTerminal epoch n events := by
  rw [ticket_history (fresh_rep epoch n)]
  exact batch_barrier ..

def firstResult (epoch : Nat) : List Completion → Option UInt64
  | [] => none
  | ((generation, i), result) :: rest =>
    if generation = epoch ∧ i = 0 then some result else firstResult epoch rest

theorem first_slot (t : Tickets) (events : List Completion) :
    (t.deliver events).slot 0 =
    if t.count = 0 ∨ (t.slot 0).isSome then t.slot 0 else firstResult t.epoch events := by
  induction events generalizing t with
  | nil => cases h : t.slot 0 <;> simp [Tickets.deliver, firstResult, h]
  | cons e rest ih =>
    obtain ⟨⟨epoch, i⟩, result⟩ := e
    rw [Tickets.deliver, ih, firstResult]
    by_cases zero : i = 0
    · subst i
      cases h : t.slot 0 <;> simp [Tickets.completeAt, h]
      by_cases current : epoch = t.epoch <;> cases n : t.count <;> simp [current, n, h]
    · unfold Tickets.completeAt
      split <;> simp [zero, Ne.symm zero]

def callbackArg (epoch n : Nat) (events : List Input) : UInt64 :=
  if n = 0 then 0 else (firstResult epoch (completions events)).getD 0

theorem poll_history (epoch n : Nat) (events : List Input)
    (waiting : (run guards (fresh epoch n) events).owner = .ring) (ready : Bool) :
    let s := run guards (fresh epoch n) events
    (AllTerminal epoch n events →
      action guards s (.poll ready) = .invoke (callbackArg epoch n events) ready) ∧
    (¬ AllTerminal epoch n events → action guards s (.poll ready) = .wait) ∧
    ((advance guards s (.poll ready)).owner = .free ↔
      AllTerminal epoch n events ∧ ready = true) := by
  have barrier := ready_iff epoch n events
  have arg : ((run guards (fresh epoch n) events).tickets.slot 0).getD 0 =
      callbackArg epoch n events := by
    rw [ticket_history (fresh_rep epoch n), first_slot]
    by_cases zero : n = 0 <;> simp [callbackArg, fresh, Tickets.fresh, zero]
  by_cases all : AllTerminal epoch n events
  · have empty := barrier.mpr all
    simp [action, advance, after, waiting, poll_exact, empty, arg, all]
  · have outstanding := mt barrier.mp all
    simp [action, advance, after, waiting, poll_exact, outstanding, all]

theorem exit_history (epoch n : Nat) (events : List Input)
    (live : (run guards (fresh epoch n) events).owner = .task) (completed : Bool) :
    let s := run guards (fresh epoch n) events
    (action guards s (.exit completed) = .claim ↔
      completed = true ∧ s.cancelled = false ∧ AllTerminal epoch n events) ∧
    (action guards s (.exit completed) = .detach ↔
      completed = false ∨ s.cancelled = true ∨ ¬ AllTerminal epoch n events) := by
  simp [action, live, claim_exact, ready_iff]
  grind

theorem cancellation_history (s : Cell) (events : List Input) (p : Policy) :
    (run p s events).cancelled = true ↔ s.cancelled = true ∨ Input.cancel ∈ events := by
  induction events generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    change (run p (advance p s e) es).cancelled = true ↔ _
    rw [ih]
    cases e <;> simp [advance]

theorem release_once (p : Policy) (epoch n : Nat) (es : List Input) :
    let trace := actions p (fresh epoch n) es
    let last := (run p (fresh epoch n) es).owner
    trace.countP detached ≤ 1 ∧ trace.countP claimed + trace.countP reaped ≤ 1 ∧
    (last = .free ↔ trace.countP claimed + trace.countP reaped = 1) ∧
    (last = .ring ↔ trace.countP detached = 1 ∧ trace.countP reaped = 0) := by
  have h := accounting p (fresh epoch n) es
  change 1 = _ ∧ 0 + _ = _ at h
  dsimp only
  generalize List.countP claimed (actions p (fresh epoch n) es) = claims at h ⊢
  generalize List.countP detached (actions p (fresh epoch n) es) = transfers at h ⊢
  generalize List.countP reaped (actions p (fresh epoch n) es) = cleanups at h ⊢
  cases terminal : (run p (fresh epoch n) es).owner <;>
    simp [terminal, attached, queued] at h ⊢ <;> omega

theorem pending_cleanup (p : Policy) (s : Cell) (waiting : s.owner = .ring) :
    advance p s (.poll false) = s := by
  obtain ⟨tickets, owner, cancelled⟩ := s
  change owner = .ring at waiting
  subst owner
  cases ready : p.pollArgument tickets <;> simp [advance, action, ready, after]

/-- Read and interpret the production source. The observables quantify
over all finite traces, including repeated recovery, cancellation,
duplicate or delayed terminal reports and arbitrary reaper retries. -/
theorem worker_policy (epoch n : Nat) (events : List Input) :
    ∃ p, parse source = some p ∧
      let s := run p (fresh epoch n) events
      let trace := actions p (fresh epoch n) events
      (s.tickets.remaining = 0 ↔ AllTerminal epoch n events) ∧
      (s.cancelled = true ↔ Input.cancel ∈ events) ∧
      trace.countP detached ≤ 1 ∧ trace.countP claimed + trace.countP reaped ≤ 1 ∧
      (s.owner = .free ↔ trace.countP claimed + trace.countP reaped = 1) ∧
      (s.owner = .ring ↔ trace.countP detached = 1 ∧ trace.countP reaped = 0) ∧
      (s.owner = .task → ∀ completed,
        (action p s (.exit completed) = .claim ↔
          completed = true ∧ s.cancelled = false ∧ AllTerminal epoch n events) ∧
        (action p s (.exit completed) = .detach ↔
          completed = false ∨ s.cancelled = true ∨ ¬ AllTerminal epoch n events)) ∧
      (s.owner = .ring → advance p s (.poll false) = s ∧ ∀ ready,
        (AllTerminal epoch n events →
          action p s (.poll ready) = .invoke (callbackArg epoch n events) ready) ∧
        (¬ AllTerminal epoch n events → action p s (.poll ready) = .wait) ∧
        ((advance p s (.poll ready)).owner = .free ↔
          AllTerminal epoch n events ∧ ready = true)) := by
  obtain ⟨detach, release, free, ring⟩ := release_once guards epoch n events
  refine ⟨guards, decoded, ready_iff epoch n events, ?_, detach, release, free, ring,
    exit_history epoch n events, fun h => ⟨pending_cleanup _ _ h, poll_history epoch n events h⟩⟩
  simpa [fresh] using cancellation_history (fresh epoch n) events guards

theorem release_requires_zero (s : Cell) (e : Input)
    (safe : s.owner = .free → s.tickets.remaining = 0)
    (released : (advance guards s e).owner = .free) :
    (advance guards s e).tickets.remaining = 0 := by
  cases owner : s.owner <;> cases e <;>
    simp [advance, action, owner, after, poll_exact, claim_exact] at released ⊢
  all_goals first
    | exact safe owner
    | simp [complete, Policy.remainingAfter, guards, Test.eval, safe owner]
    | grind

theorem no_early_release (epoch n : Nat) (events : List Input)
    (free : (run guards (fresh epoch n) events).owner = .free) :
    AllTerminal epoch n events := by
  have preserves (events : List Input) (s : Cell) (safe : s.owner = .free → s.tickets.remaining = 0) :
      (run guards s events).owner = .free → (run guards s events).tickets.remaining = 0 := by
    induction events generalizing s with
    | nil => exact safe
    | cons e es ih => exact ih _ (release_requires_zero s e safe)
  exact (ready_iff epoch n events).mp (preserves events _ (by simp [fresh]) free)

/-- A history starts at one admission, indexed by the slot generation.
Interleaving tasks amounts to projecting the events to each lease. -/
structure History where
  epoch : Nat
  count : Nat
  events : List Input

def History.last (p : Policy) (h : History) : Cell :=
  run p (fresh h.epoch h.count) h.events

def History.trace (p : Policy) (h : History) : List Action :=
  actions p (fresh h.epoch h.count) h.events

def totals (histories : List History) (f : History → Nat) : Nat :=
  (histories.map f).sum

/-- Count both outcomes of transfer to the reaper. In particular a
pending callback has not consumed a second lease or returned one. -/
theorem ledger (p : Policy) (histories : List History) :
    let attachedCount := totals histories (fun h => attached (h.last p).owner)
    let queuedCount := totals histories (fun h => queued (h.last p).owner)
    let claims := totals histories (fun h => (h.trace p).countP claimed)
    let transfers := totals histories (fun h => (h.trace p).countP detached)
    let completed := totals histories (fun h => (h.trace p).countP reaped)
    histories.length = attachedCount + claims + transfers ∧
    transfers = queuedCount + completed ∧
    histories.length = attachedCount + queuedCount + claims + completed := by
  induction histories with
  | nil => simp [totals]
  | cons h hs ih =>
    have step := accounting p (fresh h.epoch h.count) h.events
    change 1 = _ ∧ 0 + _ = _ at step
    simp only [History.trace, History.last, totals, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

/-- A successful drain, with no attached tasks (including retained tasks)
or pending reapers, discharges *each* admission exactly once and has a
matching terminal for every ticket. -/
theorem drain_complete (p : Policy) (production : parse source = some p)
    (histories : List History)
    (noTasks : totals histories (fun h => attached (h.last p).owner) = 0)
    (noReapers : totals histories (fun h => queued (h.last p).owner) = 0) :
    histories.length = totals histories (fun h => (h.trace p).countP claimed) +
      totals histories (fun h => (h.trace p).countP reaped) ∧
    ∀ h ∈ histories,
      (h.trace p).countP claimed + (h.trace p).countP reaped = 1 ∧
      AllTerminal h.epoch h.count h.events := by
  have hp := Option.some.inj (production.symm.trans decoded)
  subst p
  constructor
  · simpa [noTasks, noReapers] using (ledger guards histories).2.2
  · intro h member
    have each (hs : List History) (f : History → Nat) (empty : totals hs f = 0)
        (mem : h ∈ hs) : f h = 0 := by
      induction hs with
      | nil => cases mem
      | cons x xs ih =>
        simp [totals] at empty
        rcases List.mem_cons.mp mem with eq | rest
        · exact eq ▸ empty.1
        · exact ih empty.2 rest
    have a := each _ _ noTasks member
    have q := each _ _ noReapers member
    have free : (h.last guards).owner = .free := by
      cases final : (h.last guards).owner <;> simp [final, attached, queued] at a q ⊢
    exact ⟨(release_once guards h.epoch h.count h.events).2.2.1.mp free,
      no_early_release _ _ _ free⟩

/-- The slab is reused. Reservation clears only the live prefix and the
first result slot, even when the prefix is empty. Hide the unused suffix
without assuming the other slots are zeroed. -/
def view (t : Tickets) : Tickets :=
  { t with slot := fun i => if i < max t.count 1 then t.slot i else none }

theorem reuse (epoch n : Nat) (previous : Nat → Option UInt64) :
    view ⟨epoch, n, (fun i => if i < max n 1 then none else previous i), n⟩ =
    Tickets.fresh epoch n := by
  simp [view, Tickets.fresh]
  funext i
  by_cases h : i < max n 1 <;> simp [h]

theorem suffix_hidden (p : Policy) (production : parse source = some p)
    (t : Tickets) (e : Completion) :
    view (complete p t e) = complete p (view t) e ∧
    p.pollArgument (view t) = p.pollArgument t := by
  have hp := Option.some.inj (production.symm.trans decoded)
  subst p
  have first : 0 < max t.count 1 := by omega
  constructor
  · by_cases live : e.1.2 < t.count
    · have inView : e.1.2 < max t.count 1 := by omega
      have same : guards.remainingAfter (view t) e.1.1 e.1.2 =
          guards.remainingAfter t e.1.1 e.1.2 := by
        simp [Policy.remainingAfter, view, inView, guards, Test.eval]
        grind
      unfold complete
      rw [same]
      split
      · rfl
      · simp [view]
        funext i
        by_cases eq : i = e.1.2 <;> simp [eq, inView]
    · simp [complete, Policy.remainingAfter, guards, Test.eval, view, live]
  · simp [poll_exact, view, first]

/- The two method bodies run in both scheduler adapters. Interpret only
the lease and cancellation effects. A matching state has an admitted task
with a live escrow lease and a worker, as required by record_exit. -/
def taskSource : List UInt8 := rust_bytes "../crates/vesper-fiber-abi/src/cleanup.rs"
def finishSource : List UInt8 := rust_bytes "../crates/vesper-fiber-abi/src/escrow/finish.rs"

structure Cleanup where
  either : Bool
  fresh : Bool
  delivered : Bool
  equal : Bool
  yes : Action
  no : Action
  deriving DecidableEq

def polarity (positive negative token : String) : Option Bool :=
  if positive == token then some true else if negative == token then some false else none

def transfer : String → Option Action
  | "shard.pool.claim(lease.0);" => some .claim
  | "shard.detach(lease);" => some .detach
  | _ => none

noncomputable def parseTask (task : List UInt8) : Option (Bool × Bool × Bool) := do
  let [imports, cancel, test, install, record, bound, lease, forward, fields] :=
    (tokens task).splitOn "{" | none
  guard <| imports == ["use", "super::{CancelPoint,", "Exit,", "NativeTask,", "TaskRecord};", "impl", "NativeTask"]
  guard <| cancel == ["pub(super)", "fn", "take_cancel(&mut", "self,", "requested:", "bool,", "at:", "CancelPoint)",
        "->", "bool"]
  let [_, _, join, _, _, first] := test | none
  guard <| test == ["if", "(requested", join, "self.scope_cancelled())", "&&", first]
  guard <| install == ["self.cancel", "=", "Some(at);", "true", "}", "else"]
  guard <| record == ["false", "}", "}", "pub(super)", "fn", "record_exit(&mut", "self,", "e:", "&Exit)"]
  guard <| bound == ["if", "let", "Some(scope)", "=", "&self.scope"]
  guard <| lease == ["let", "mut", "scope", "=", "scope.borrow_mut();", "if", "let", "Some(lease)", "=",
        "self.escrow.take()"]
  let [_, _, _, _, _, _, _, sent, _, _, _] := forward | none
  guard <| forward == ["let", "shard", "=", "scope.shard.as_ref().expect(\"admitted", "worker\");",
        "shard.finish(lease,", "e.status,", sent, "}", "scope.live.remove(&e.fiber_id);",
        "scope.records.push(TaskRecord"]
  guard <| fields == ["fiber_id:", "e.fiber_id,", "status:", "e.status,", "result:", "e.result,", "cancelled:",
        "self.cancel,", "parks:", "e.parks,", "});", "}", "}", "}"]
  return (← polarity "||" "&&" join, ← polarity "self.cancel.is_none()" "self.cancel.is_some()" first,
          ← polarity "self.cancel.is_some());" "self.cancel.is_none());" sent)

noncomputable def parseFinish (finish : List UInt8) : Option (Bool × Action × Action) := do
  let [worker, signature, decision, accept, reject] :=
    (tokens finish).splitOn "{" | none
  guard <| worker == ["use", "super::{NativeLease,", "SharedWorker,", "policy};", "impl", "SharedWorker"]
  guard <| signature == ["///", "A", "return", "with", "outstanding", "tickets", "still", "owes",
        "compensation.", "Failure,", "///", "cancellation", "and", "owner", "loss", "always",
        "transfer", "the", "lease", "to", "the", "ring.",
        "pub", "fn", "finish(&self,", "lease:", "NativeLease,", "status:", "u64,", "cancelled:", "bool)"]
  let [_, _, _, _, _, _, _, _, cmp, _, _, _, _] := decision | none
  guard <| decision == ["let", "mut", "shard", "=", "self.0.borrow_mut();", "if", "policy::can_claim(",
        "status", cmp, "crate::abi::exit::COMPLETE,", "cancelled,",
        "lease.0.state.slot.remaining.get(),", ")"]
  let [yes, _, _] := accept | none
  guard <| accept == [yes, "}", "else"]
  let [no, _, _, _] := reject | none
  guard <| reject == [no, "}", "}", "}"]
  return (← polarity "==" "!=" cmp, ← transfer yes, ← transfer no)

noncomputable def parseCleanup (task finish : List UInt8) : Option Cleanup := do
  let (either, first, sent) ← parseTask task
  let (equal, yes, no) ← parseFinish finish
  return ⟨either, first, sent, equal, yes, no⟩

def cleanup : Cleanup := ⟨true, true, true, true, .claim, .detach⟩

theorem task_decoded : parseTask taskSource = some (true, true, true) := by decide +kernel

theorem finish_decoded : parseFinish finishSource = some (true, .claim, .detach) := by decide +kernel

theorem cleanup_decoded : parseCleanup taskSource finishSource = some cleanup := by
  rw [parseCleanup, task_decoded, finish_decoded]
  rfl

inductive CancelPoint where
  | beforeStart | afterYield | duringIo
  deriving DecidableEq

inductive Operation where
  | yieldOp | readOp
  deriving DecidableEq

structure Dispatch where
  initial : Bool
  wrapped : Bool
  yieldRejectsDifferent : Bool
  yieldTag : Operation
  readRejectsDifferent : Bool
  readTag : Operation
  before : CancelPoint
  after : CancelPoint
  during : CancelPoint
  deriving DecidableEq

def opTag : String → Option Operation
  | "OP_YIELD" => some .yieldOp
  | "OP_READ" => some .readOp
  | _ => none

def pointTag : String → Option CancelPoint
  | "CancelPoint::BeforeStart," => some .beforeStart
  | "CancelPoint::AfterYield" => some .afterYield
  | "CancelPoint::DuringIo," => some .duringIo
  | _ => none

def dispatchSource : List UInt8 := rust_bytes "../crates/vesper-fiber-abi/src/resume.rs"

noncomputable def parseDispatch (src : List UInt8) : Option Dispatch := do
  let [imports, signature, beginning, unwrap, fresh, parked] := (tokens src).splitOn "{" | none
  guard <| imports == ["use", "super::{CancelPoint,", "Event,", "NativeTask,", "OP_READ,",
      "OP_YIELD,", "State};", "impl", "NativeTask"]
  guard <| signature == ["pub(super)", "fn", "validate_resume(", "&mut", "self,", "state:", "&State,",
      "mut", "event:", "Event,", ")", "->", "Result<(Event,", "bool),", "&'static", "str>"]
  let ["let", "mut", "requested", "=", initial, "while", "let", "Event::Cancelled(inner)",
      "=", "event"] := beginning | none
  let ["requested", "=", active, "event", "=", "*inner;", "}", "let", "point", "=", "match",
      "(state,", "&event)"] := unwrap | none
  let ["(State::Fresh(_),", "Event::Start)", "=>", before, "(State::Fresh(_),", "_)", "=>",
      "return", "Err(\"resumed", "before", "start\"),", "(State::Parked(_),",
      "Event::Start)", "=>", "return", "Err(\"started", "twice\"),", "(State::Parked(k),",
      "Event::Yield)", "if", "k.request().op", yieldCmp, yieldOp, "=>"] := fresh | none
  let after :: "}" :: "(State::Parked(k)," :: "Event::Io(_))" :: "if" :: "k.request().op" ::
      readCmp :: readOp :: "=>" :: during :: rest := parked | none
  guard <| rest == ["(_,", "Event::Yield)", "=>", "return", "Err(\"yield",
      "delivered", "to", "a", "read\"),", "(_,", "Event::Io(_))", "=>", "return",
      "Err(\"I/O", "delivered", "to", "a", "yield\"),", "(_,", "Event::Cancelled(_))", "=>",
      "unreachable!(\"unwrapped", "above\"),", "};", "Ok((event,",
      "self.take_cancel(requested,", "point)))", "}", "}"]
  return ⟨← polarity "true;" "false;" initial, ← polarity "true;" "false;" active,
    ← polarity "==" "!=" yieldCmp, ← opTag yieldOp, ← polarity "==" "!=" readCmp,
    ← opTag readOp, ← pointTag before, ← pointTag after, ← pointTag during⟩

def dispatch : Dispatch :=
  ⟨false, true, true, .yieldOp, true, .readOp, .beforeStart, .afterYield, .duringIo⟩

theorem dispatch_decoded : parseDispatch dispatchSource = some dispatch := by decide +kernel

-- Neither a truncated import nor a statement appended after the
-- validated body can be admitted by the production decoder.
theorem dispatch_strict :
    parseDispatch dispatchSource.tail = none ∧
    parseDispatch (dispatchSource ++ "return;".toUTF8.data.toList) = none := by
  decide +kernel

structure Attempt where
  requested : Bool
  scope : Bool
  point : CancelPoint

def Attempt.active (a : Attempt) : Bool := a.requested || a.scope

def Cleanup.takeCancel (c : Cleanup) (a : Attempt) (prev : Option CancelPoint) : Bool :=
  (if c.either then a.requested || a.scope else a.requested && a.scope) &&
  (if c.fresh then prev.isNone else prev.isSome)

def deliveries (c : Cleanup) (prev : Option CancelPoint) : List Attempt → List CancelPoint
  | [] => []
  | a :: rest =>
    if c.takeCancel a prev then a.point :: deliveries c (some a.point) rest
    else deliveries c prev rest

theorem no_redelivery (atPoint : CancelPoint) (attempts : List Attempt) :
    deliveries cleanup (some atPoint) attempts = [] := by
  induction attempts with
  | nil => rfl
  | cons a rest ih => rw [deliveries, ite_eq_right (by simp [Cleanup.takeCancel, cleanup]), ih]

theorem delivery_once (attempts : List Attempt) :
    deliveries cleanup none attempts = ((attempts.find? Attempt.active).map Attempt.point).toList := by
  induction attempts with
  | nil => rfl
  | cons a rest ih =>
    rw [deliveries, List.find?_cons]
    rw [show cleanup.takeCancel a none = a.active by simp [Cleanup.takeCancel, cleanup, Attempt.active]]
    cases a.active
    · simp [ih]
    · simp [no_redelivery]

def Cleanup.recordExit (c : Cleanup) (p : Policy) (complete status : UInt64) (sent : Bool)
    (remaining : Nat) : Action :=
  let completed := if c.equal then status == complete else status != complete
  let cancelled := if c.delivered then sent else !sent
  if p.canClaim completed cancelled remaining then c.yes else c.no

theorem method_exit (complete status : UInt64) (s : Cell) (live : s.owner = .task) :
    cleanup.recordExit guards complete status s.cancelled s.tickets.remaining =
    action guards s (.exit (status == complete)) := by
  simp [Cleanup.recordExit, cleanup, action, live]

inductive Notice where
  | resume (a : Attempt)
  | terminal (cqe : Completion)
  | acknowledge | fault | recover

def attempts (ns : List Notice) : List Attempt :=
  ns.filterMap fun n => match n with | .resume a => some a | _ => none

def project (c : Cleanup) (prev : Option CancelPoint) : List Notice → List Input
  | [] => []
  | .terminal e :: rest => .terminal e :: project c prev rest
  | .acknowledge :: rest => .acknowledge :: project c prev rest
  | .fault :: rest => .fault :: project c prev rest
  | .recover :: rest => .recover :: project c prev rest
  | .resume a :: rest =>
    if c.takeCancel a prev then .cancel :: project c (some a.point) rest else project c prev rest

theorem projection (c : Cleanup) (prev : Option CancelPoint) (ns : List Notice) :
    Input.cancel ∈ project c prev ns ↔ deliveries c prev (attempts ns) ≠ [] := by
  induction ns generalizing prev with
  | nil => simp [project, attempts, deliveries]
  | cons n rest ih =>
    cases n with
    | resume a =>
      change Input.cancel ∈ project c prev (.resume a :: rest) ↔
        deliveries c prev (a :: attempts rest) ≠ []
      rw [project, deliveries]
      split <;> simp [ih]
    | _ => simp [project, ih, attempts]

theorem delivery_history (epoch n : Nat) (ns : List Notice) :
    (run guards (fresh epoch n) (project cleanup none ns)).cancelled = true ↔
      (attempts ns).any Attempt.active = true := by
  rw [cancellation_history, projection, delivery_once]
  simp [fresh, List.find?_eq_none]

def terminals (ns : List Notice) : List Completion :=
  ns.filterMap fun n => match n with | .terminal e => some e | _ => none

theorem project_terminals (c : Cleanup) (prev : Option CancelPoint) (ns : List Notice) :
    completions (project c prev ns) = terminals ns := by
  induction ns generalizing prev with
  | nil => rfl
  | cons n rest ih =>
    cases n with
    | resume a =>
      rw [project]
      split
      · exact ih (some a.point)
      · exact ih prev
    | terminal e => exact congrArg (List.cons e) (ih prev)
    | _ => exact ih prev

def drainedBatch (epoch n : Nat) (ns : List Notice) : Prop :=
  ∀ i, i < n → (epoch, i) ∈ (terminals ns).map Prod.fst

/-- The numeric ABI constant is a parameter. The proof holds for every
value of COMPLETE and every return register, including unknown statuses.
A notice of a resume represents a validated event with the owner returned,
so a cancellation acknowledgement cannot trigger delivery. -/
theorem cleanup_history (epoch n : Nat) (ns : List Notice) (complete status : UInt64)
    (live : (run guards (fresh epoch n) (project cleanup none ns)).owner = .task) :
    ∃ c p, parseCleanup taskSource finishSource = some c ∧ parse source = some p ∧
      let events := project c none ns
      let s := run p (fresh epoch n) events
      let effect := c.recordExit p complete status s.cancelled s.tickets.remaining
      deliveries c none (attempts ns) =
        (((attempts ns).find? Attempt.active).map Attempt.point).toList ∧
      effect = action p s (.exit (status == complete)) ∧
      (effect = .claim ↔ status = complete ∧
        (attempts ns).any Attempt.active = false ∧ drainedBatch epoch n ns) ∧
      (effect = .detach ↔ status ≠ complete ∨
        (attempts ns).any Attempt.active = true ∨ ¬ drainedBatch epoch n ns) := by
  refine ⟨cleanup, guards, cleanup_decoded, decoded, delivery_once _, method_exit _ _ _ live, ?_⟩
  rw [method_exit complete status _ live]
  have sent := delivery_history epoch n ns
  have eqSent := Bool.eq_iff_iff.mpr sent
  have h := exit_history epoch n _ live (status == complete)
  simpa [AllTerminal, project_terminals, drainedBatch, eqSent] using h

-- The payload ranges over the scheduler's entire completion, including its
-- owners. A fresh task has no pending opcode. A parked task has a u32 opcode.
inductive Wake (α : Type) where
  | start | yielded | io (completion : α) | cancelled (interrupted : Wake α)

def Wake.inner : Wake α → Wake α
  | .cancelled w => w.inner
  | w => w

def Wake.wrapped : Wake α → Bool
  | .cancelled _ => true
  | _ => false

def Dispatch.strip (d : Dispatch) (sent : Bool) : Wake α → Bool × Wake α
  | .cancelled w => d.strip d.wrapped w
  | w => (sent, w)

theorem interrupted (w : Wake α) (sent : Bool) :
    dispatch.strip sent w = (sent || w.wrapped, w.inner) := by
  induction w generalizing sent with
  | cancelled w ih =>
    rw [Dispatch.strip, ih]
    simp [dispatch, Wake.wrapped, Wake.inner]
  | _ => simp [Dispatch.strip, Wake.inner, Wake.wrapped]

def Dispatch.route (d : Dispatch) (tags : Operation → UInt32) :
    Option UInt32 → Wake α → Option CancelPoint
  | none, .start => some d.before
  | some op, .yielded =>
    if (op != tags d.yieldTag) == d.yieldRejectsDifferent then none else some d.after
  | some op, .io _ =>
    if (op != tags d.readTag) == d.readRejectsDifferent then none else some d.during
  | _, _ => none

def Dispatch.validate (d : Dispatch) (tags : Operation → UInt32)
    (op : Option UInt32) (event : Wake α) (scope : Bool) : Option Attempt :=
  let (requested, w) := d.strip d.initial event
  (d.route tags op w).map fun point => ⟨requested, scope, point⟩

def Expected (tags : Operation → UInt32) (op : Option UInt32) (w : Wake α)
    (point : CancelPoint) : Prop :=
  match point with
  | .beforeStart => op = none ∧ w = .start
  | .afterYield => op = some (tags .yieldOp) ∧ w = .yielded
  | .duringIo => op = some (tags .readOp) ∧ ∃ data, w = .io data

theorem validates_exactly (tags : Operation → UInt32) (op : Option UInt32) (event : Wake α)
    (scope : Bool) (a : Attempt) :
    dispatch.validate tags op event scope = some a ↔
      a.requested = event.wrapped ∧ a.scope = scope ∧ Expected tags op event.inner a.point := by
  obtain ⟨requested, localScope, point⟩ := a
  rw [Dispatch.validate, interrupted]
  generalize event.inner = w
  cases point <;> cases op <;> cases w <;>
    simp [Dispatch.route, dispatch, Expected] <;> grind

inductive Arrival (α : Type) where
  | resume (op : Option UInt32) (event : Wake α) (scope : Bool)
  | terminal (done : Completion)
  | acknowledge | fault | recover

def Arrival.notice (d : Dispatch) (tags : Operation → UInt32) : Arrival α → Notice
  | .resume op event scope =>
    match d.validate tags op event scope with
    | some a => .resume a
    | none => .fault
  | .terminal done => .terminal done
  | .acknowledge => .acknowledge
  | .fault => .fault
  | .recover => .recover

def Arrival.eligible (tags : Operation → UInt32) : Arrival α → Attempt → Prop
  | .resume op event scope, a =>
    a.requested = event.wrapped ∧ a.scope = scope ∧ Expected tags op event.inner a.point
  | _, _ => False

theorem fault_iff (tags : Operation → UInt32) (op : Option UInt32) (event : Wake α)
    (scope : Bool) :
    Arrival.notice dispatch tags (.resume op event scope) = .fault ↔
      ¬ ∃ point, Expected tags op event.inner point := by
  have accepted : (∃ a, dispatch.validate tags op event scope = some a) ↔
      ∃ point, Expected tags op event.inner point := by
    simp only [validates_exactly]
    exact ⟨fun ⟨a, _, _, good⟩ => ⟨a.point, good⟩,
      fun ⟨p, good⟩ => ⟨⟨event.wrapped, scope, p⟩, rfl, rfl, good⟩⟩
  rw [← accepted]
  cases h : dispatch.validate tags op event scope <;> simp [Arrival.notice, h]

theorem validated_attempts (tags : Operation → UInt32) (history : List (Arrival α)) (a : Attempt) :
    a ∈ attempts (history.map (Arrival.notice dispatch tags)) ↔
      ∃ e ∈ history, e.eligible tags a := by
  simp only [attempts, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, member, rfl⟩, found⟩
    refine ⟨e, member, ?_⟩
    cases e <;> simp [Arrival.notice, Arrival.eligible] at *
    rename_i op event scope
    cases h : dispatch.validate tags op event scope <;> simp [h] at found
    subst a
    exact (validates_exactly _ _ _ _ _).mp h
  · rintro ⟨e, member, valid⟩
    refine ⟨_, ⟨e, member, rfl⟩, ?_⟩
    cases e <;> simp [Arrival.notice, Arrival.eligible] at *
    rw [(validates_exactly _ _ _ _ _).mpr valid]

theorem validated_history (tags : Operation → UInt32) (history : List (Arrival α))
    (epoch n : Nat) (complete status : UInt64)
    (live : (run guards (fresh epoch n)
      (project cleanup none (history.map (Arrival.notice dispatch tags)))).owner = .task) :
    ∃ d c p, parseDispatch dispatchSource = some d ∧ parseCleanup taskSource finishSource = some c ∧
      parse source = some p ∧
      let ns := history.map (Arrival.notice d tags)
      let s := run p (fresh epoch n) (project c none ns)
      deliveries c none (attempts ns) = (((attempts ns).find? Attempt.active).map Attempt.point).toList ∧
      (c.recordExit p complete status s.cancelled s.tickets.remaining = .claim ↔
        status = complete ∧ (¬ ∃ e ∈ history, ∃ a, e.eligible tags a ∧ a.active = true) ∧
          drainedBatch epoch n ns) := by
  let ns := history.map (Arrival.notice dispatch tags)
  obtain ⟨c, p, dc, dp, once, _, claim, _⟩ := cleanup_history epoch n ns complete status live
  refine ⟨dispatch, c, p, dispatch_decoded, dc, dp, once, ?_⟩
  have fired : (attempts ns).any Attempt.active = true ↔
      ∃ e ∈ history, ∃ a, e.eligible tags a ∧ a.active = true := by
    rw [List.any_eq_true]
    simp only [ns, validated_attempts]
    grind
  rw [claim, ← fired]
  simp [ns]

end Vesper.FiberLease.Worker
