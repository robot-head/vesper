import Std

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
