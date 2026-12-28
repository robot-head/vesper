/-
  SyncFutexSafety.lean

  State-machine proofs about `@vesper-std/sync`. They are safety properties of
  each model; none says that a parked thread is woken.
  1. 3-state futex `RawMutex`: mutual exclusion, and that a contended unlock
     raises the wake epoch.
  2. Sequence-counter `Condvar`: a notify raises the sequence and the epoch.
  3. Writer-preferring `RawRwLock`: never an active writer with an active
     reader, and a lock that nothing holds can still admit a reader.
  4. `Once`: monotonicity once `Complete`, and safe retry after `Fail`.
-/

namespace Vesper.Sync

/-! ## 1. Three-State Futex `RawMutex` -/

inductive RawMutexWord where
  | unlocked
  | locked
  | contended
  deriving DecidableEq, Repr

structure RawMutexState where
  word : RawMutexWord
  holders : Nat
  waiters : Nat
  epoch : Nat
  deriving DecidableEq, Repr

def RawMutexInv (s : RawMutexState) : Prop :=
  (s.word = .unlocked → s.holders = 0) ∧
  (s.word ≠ .unlocked → s.holders = 1) ∧
  s.holders ≤ 1

inductive RawMutexStep : RawMutexState → RawMutexState → Prop where
  | acquireFast {w e} :
      RawMutexStep
        { word := .unlocked, holders := 0, waiters := w, epoch := e }
        { word := .locked, holders := 1, waiters := w, epoch := e }
  | acquireContended {w e} :
      RawMutexStep
        { word := .unlocked, holders := 0, waiters := w, epoch := e }
        { word := .contended, holders := 1, waiters := w, epoch := e }
  | markContended {w e} :
      RawMutexStep
        { word := .locked, holders := 1, waiters := w, epoch := e }
        { word := .contended, holders := 1, waiters := w + 1, epoch := e }
  | parkAlreadyContended {w e} :
      RawMutexStep
        { word := .contended, holders := 1, waiters := w, epoch := e }
        { word := .contended, holders := 1, waiters := w + 1, epoch := e }
  | unlockFast {w e} :
      RawMutexStep
        { word := .locked, holders := 1, waiters := w, epoch := e }
        { word := .unlocked, holders := 0, waiters := w, epoch := e }
  | unlockContended {w e} :
      RawMutexStep
        { word := .contended, holders := 1, waiters := w, epoch := e }
        { word := .unlocked, holders := 0, waiters := w.pred, epoch := e + 1 }

theorem rawMutex_init_inv :
    RawMutexInv { word := .unlocked, holders := 0, waiters := 0, epoch := 0 } := by
  refine ⟨fun _ => rfl, fun h => (h rfl).elim, Nat.zero_le 1⟩

theorem rawMutex_step_preserves_inv {s s' : RawMutexState}
    (hstep : RawMutexStep s s') : RawMutexInv s' := by
  cases hstep with
  | acquireFast =>
      refine ⟨fun h => (by cases h), fun _ => rfl, Nat.le_refl 1⟩
  | acquireContended =>
      refine ⟨fun h => (by cases h), fun _ => rfl, Nat.le_refl 1⟩
  | markContended =>
      refine ⟨fun h => (by cases h), fun _ => rfl, Nat.le_refl 1⟩
  | parkAlreadyContended =>
      refine ⟨fun h => (by cases h), fun _ => rfl, Nat.le_refl 1⟩
  | unlockFast =>
      refine ⟨fun _ => rfl, fun h => (h rfl).elim, Nat.zero_le 1⟩
  | unlockContended =>
      refine ⟨fun _ => rfl, fun h => (h rfl).elim, Nat.zero_le 1⟩

theorem rawMutex_mutual_exclusion {s : RawMutexState} (hinv : RawMutexInv s) :
    s.holders ≤ 1 :=
  hinv.2.2

/-- A step from a `contended` lock that unlocks it raises `epoch`, so a waiter
    that read the epoch before it does not park on it. -/
theorem rawMutex_contended_unlock_raises_epoch {w e : Nat} :
    ∀ s', RawMutexStep
      { word := .contended, holders := 1, waiters := w, epoch := e } s' →
      s'.word = .unlocked → s'.epoch > e := by
  intro s' hstep hunlocked
  cases hstep with
  | parkAlreadyContended => cases hunlocked
  | unlockContended => exact Nat.lt_succ_self e

/-! ## 2. Sequence-Counter `Condvar` -/

structure CondvarState where
  seq : Nat
  epoch : Nat
  deriving DecidableEq, Repr

inductive CondvarNotify : CondvarState → CondvarState → Prop where
  | notifyOne {s e} :
      CondvarNotify { seq := s, epoch := e } { seq := s + 1, epoch := e + 1 }
  | notifyAll {s e} :
      CondvarNotify { seq := s, epoch := e } { seq := s + 1, epoch := e + 1 }

/-- Any `notify_one` or `notify_all` after a waiter snapshots `(seenSeq, seenEpoch)`
    advances both `seq` and `epoch`. -/
theorem condvar_notify_advances {c c' : CondvarState}
    (hn : CondvarNotify c c') :
    c'.seq > c.seq ∧ c'.epoch > c.epoch := by
  cases hn with
  | notifyOne => exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  | notifyAll => exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩

/-! ## 3. Writer-Preferring `RawRwLock` -/

structure RwLockState where
  writerActive : Bool
  readers : Nat
  writersWaiting : Bool
  readersWaiting : Bool
  deriving DecidableEq, Repr

def RwLockInv (s : RwLockState) : Prop :=
  s.writerActive = true → s.readers = 0

inductive RwLockStep : RwLockState → RwLockState → Prop where
  | acquireRead {r rw} :
      RwLockStep
        { writerActive := false, readers := r, writersWaiting := false, readersWaiting := rw }
        { writerActive := false, readers := r + 1, writersWaiting := false, readersWaiting := rw }
  | unlockRead {r ww rw} :
      RwLockStep
        { writerActive := false, readers := r + 1, writersWaiting := ww, readersWaiting := rw }
        { writerActive := false, readers := r, writersWaiting := ww, readersWaiting := rw }
  -- A writer that has slept takes the lock with `queued := true`, since another
  -- writer may still be parked.
  | acquireWrite {ww rw queued} :
      RwLockStep
        { writerActive := false, readers := 0, writersWaiting := ww, readersWaiting := rw }
        { writerActive := true, readers := 0, writersWaiting := ww || queued, readersWaiting := rw }
  -- The last reader clears a writers mark that no sleeping writer holds up.
  | clearMark {rw} :
      RwLockStep
        { writerActive := false, readers := 0, writersWaiting := true, readersWaiting := rw }
        { writerActive := false, readers := 0, writersWaiting := false, readersWaiting := rw }
  | unlockWrite {ww rw} :
      RwLockStep
        { writerActive := true, readers := 0, writersWaiting := ww, readersWaiting := rw }
        { writerActive := false, readers := 0, writersWaiting := false, readersWaiting := if ww then rw else false }
  | downgrade {ww rw} :
      RwLockStep
        { writerActive := true, readers := 0, writersWaiting := ww, readersWaiting := rw }
        { writerActive := false, readers := 1, writersWaiting := ww, readersWaiting := if ww then rw else false }

theorem rwLock_init_inv :
    RwLockInv { writerActive := false, readers := 0, writersWaiting := false, readersWaiting := false } := by
  intro h
  cases h

theorem rwLock_step_preserves_inv {s s' : RwLockState} (hstep : RwLockStep s s') :
    RwLockInv s' := by
  cases hstep <;> intro h <;> first | rfl | cases h

/-- A lock that no writer and no reader holds is not stuck against readers: a
    reader gets in at once, or after the writers mark is cleared. -/
theorem rwLock_free_lock_admits_reader (ww rw : Bool) :
    ∃ s s' : RwLockState,
      (s = { writerActive := false, readers := 0, writersWaiting := ww, readersWaiting := rw } ∨
        RwLockStep
          { writerActive := false, readers := 0, writersWaiting := ww, readersWaiting := rw } s) ∧
      RwLockStep s s' ∧ s'.readers = 1 := by
  cases ww with
  | false => exact ⟨_, _, Or.inl rfl, RwLockStep.acquireRead, rfl⟩
  | true => exact ⟨_, _, Or.inr RwLockStep.clearMark, RwLockStep.acquireRead, rfl⟩

/-! ## 4. Poison-Free `Once` -/

inductive OncePhase where
  | incomplete
  | running
  | complete
  deriving DecidableEq, Repr

inductive OnceStep : OncePhase → OncePhase → Prop where
  | start : OnceStep .incomplete .running
  | succeed : OnceStep .running .complete
  | failRetry : OnceStep .running .incomplete

/-- Once `Once` reaches `complete`, no transition can leave `complete`. -/
theorem once_complete_is_terminal {p' : OncePhase} (h : OnceStep .complete p') : False := by
  cases h

/-- A failed initializer returns to `incomplete`, permitting a clean retry. -/
theorem once_fail_allows_retry :
    ∃ p, OnceStep .running p ∧ OnceStep p .running :=
  ⟨.incomplete, OnceStep.failRetry, OnceStep.start⟩

end Vesper.Sync
