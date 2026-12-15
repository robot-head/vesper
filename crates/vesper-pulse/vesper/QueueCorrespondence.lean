import QueueExtracted
import FiberLease

namespace Vesper.QueueCorrespondence

def Live (s : SchedulerState) (xs : List ReadyEntry) : Prop :=
  ∃ pre, s.ready.toList = pre ++ xs ∧ s.ready_head.toNat = pre.length ∧ s.ready.size < 2^64

theorem initial : Live scheduler_new [] := by
  exact ⟨[], rfl, rfl, by decide⟩

variable (s : SchedulerState) (xs : List ReadyEntry)

theorem push (h : Live s xs) (room : s.ready.size + 1 < 2^64) (e : ReadyEntry) :
    Live {s with ready := s.ready.push e} (xs ++ [e]) := by
  obtain ⟨pre, eq, hd, _⟩ := h
  exact ⟨pre, by simp [eq], hd, by simpa using room⟩

theorem spawn (h : Live s xs) (room : s.ready.size + 1 < 2^64) (id : UInt64) :
    Live (scheduler_spawn s id).2 (xs ++ [⟨id, .Start⟩]) :=
  push s xs h room _

theorem yielded (h : Live s xs) (room : s.ready.size + 1 < 2^64) (id : UInt64) :
    Live (scheduler_apply_step s (.Yield id)).2 (xs ++ [⟨id, .Yield⟩]) :=
  push s xs h room _

theorem io (h : Live s xs) (room : s.ready.size + 1 < 2^64) (id : UInt64)
    (ok : Bool) (bytes : UInt64) (errno : UInt32) :
    Live (scheduler_enqueue_io s id ok bytes errno).2
      (xs ++ [⟨id, if ok then .IoOk bytes else .IoErr errno⟩]) := by
  simp only [scheduler_enqueue_io, «$block_scheduler_enqueue_io_0», decide_eq_true_eq]
  split <;> cases ok <;> exact push s xs h room _

theorem read (pre : List ReadyEntry) (e : ReadyEntry) (i : UInt64)
    (eq : s.ready.toList = pre ++ e :: xs) (idx : i.toNat = pre.length) :
    ready_at s.ready i = e := by
  have row : s.ready[i.toNat]? = some e := by
    rw [← Array.getElem?_toList, eq, idx]
    simp
  simp only [ready_at, «$block_ready_at_0», row]
  rfl

theorem narrow (n : Nat) (small : n < 2^64) : n.toUInt64.toNat = n :=
  Nat.mod_eq_of_lt small

theorem empty (h : Live s []) : scheduler_pop_ready s = (none,s) := by
  obtain ⟨pre, eq, hd, bound⟩ := h
  have size := congrArg List.length eq
  simp at size
  have done : s.ready_head ≥ s.ready.size.toUInt64 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hd, narrow _ bound, size]
    exact Nat.le_refl _
  simp only [scheduler_pop_ready, «$block_scheduler_pop_ready_0», decide_eq_true_eq, done, ↓reduceIte]
  rfl

theorem pop (e : ReadyEntry) (h : Live s (e :: xs)) :
    (scheduler_pop_ready s).1 = some e ∧ Live (scheduler_pop_ready s).2 xs := by
  obtain ⟨pre, eq, hd, bound⟩ := h
  have size := congrArg List.length eq
  simp at size
  have more : ¬s.ready_head ≥ s.ready.size.toUInt64 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hd, narrow _ bound]
    omega
  have next : (s.ready_head+1).toNat = pre.length+1 := by
    rw [UInt64.toNat_add, hd, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  simp only [scheduler_pop_ready, «$block_scheduler_pop_ready_0», decide_eq_true_eq, more,
    ↓reduceIte, «$block_scheduler_pop_ready_2», «$block_scheduler_pop_ready_3», read s xs pre e _ eq hd]
  split
  · rename_i last
    have finish := congrArg UInt64.toNat (beq_iff_eq.mp last)
    rw [next, narrow _ bound] at finish
    have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨rfl, [], rfl, rfl, by simp [«$block_scheduler_pop_ready_5»]⟩
  · refine ⟨rfl, pre ++ [e], ?_, ?_, bound⟩
    · change s.ready.toList = _
      simp [eq]
    · simpa using next

def cancelled (e : ReadyEntry) : ReadyEntry := {e with event := .Cancelled}

def mark (i : UInt64) (s : SchedulerState) : SchedulerState :=
  {s with ready := s.ready.setIfInBounds i.toNat (cancelled (ready_at s.ready i))}

theorem mark_head (pre : List ReadyEntry) (e : ReadyEntry) (i : UInt64)
    (eq : s.ready.toList = pre ++ e :: xs) (idx : i.toNat = pre.length) :
    (mark i s).ready.toList = (pre ++ [cancelled e]) ++ xs := by
  unfold mark
  rw [read s xs pre e i eq idx]
  simp only [Array.toList_setIfInBounds, eq, idx, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]

noncomputable def loop (fuel : Nat) (n i c : UInt64) (s : SchedulerState) :=
  «$block_scheduler_cancel_all_1$fuel» (m := Option) fuel n i c s

theorem advance (n i c : UInt64) (more : i < n) (fuel : Nat) :
    loop (fuel+3) n i c s = loop fuel n (i+1) (c+1) (mark i s) := by
  simp only [loop, «$block_scheduler_cancel_all_1$fuel», decide_eq_true_eq, more, ↓reduceIte,
    «$block_scheduler_cancel_all_2$fuel», «$block_scheduler_cancel_all_4$fuel»]
  rfl

theorem finish (n c : UInt64) (fuel : Nat) :
    loop (fuel+2) n n c s = some (c,s) := by
  simp only [loop, «$block_scheduler_cancel_all_1$fuel», decide_eq_true_eq, show ¬n < n from Nat.lt_irrefl n.toNat,
    ↓reduceIte, «$block_scheduler_cancel_all_3$fuel»]
  rfl

theorem cancel_suffix (fuel : Nat) (n i c : UInt64) (pre : List ReadyEntry)
    (eq : s.ready.toList = pre ++ xs) (idx : i.toNat = pre.length) (size : n.toNat = s.ready.size) :
    loop (fuel + 3*xs.length + 2) n i c s =
      some (c + xs.length.toUInt64, {s with ready := (pre ++ xs.map cancelled).toArray}) := by
  induction xs generalizing s i c pre with
  | nil =>
    have last : i = n := UInt64.toNat_inj.mp (by
      have len := congrArg List.length eq
      simp at len
      omega)
    subst i
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, finish, List.map_nil, ← eq]
    simp
  | cons e es ih =>
    have len := congrArg List.length eq
    simp at len
    have more : i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next : (i+1).toNat = (pre ++ [cancelled e]).length := by
      have bound := n.toNat_lt
      rw [UInt64.toNat_add, idx, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      simp
    have rest := ih (mark i s) (i+1) (c+1) _ (mark_head s es pre e i eq idx) next
      (by simp [mark, size])
    rw [List.length_cons, show fuel + 3*(es.length+1) + 2 = fuel + 3*es.length + 2 + 3 by omega,
      advance s n i c more, rest]
    simp [mark, UInt64.add_assoc, UInt64.add_comm]

theorem cancel_all (h : Live s xs) (fuel : Nat) :
    ∃ after, «scheduler_cancel_all$fuel» (m := Option) (fuel + 3*xs.length + 4) s =
        some (xs.length.toUInt64, after) ∧ Live after (xs.map cancelled) := by
  obtain ⟨pre, eq, hd, bound⟩ := h
  refine ⟨{s with ready := (pre ++ xs.map cancelled).toArray}, ?_, pre, by simp, hd, ?_⟩
  · have proof := cancel_suffix s xs fuel _ _ 0 pre eq hd (narrow _ bound)
    rw [UInt64.zero_add] at proof
    simp only [«scheduler_cancel_all$fuel», «$block_scheduler_cancel_all_0$fuel»]
    exact proof
  · have len := congrArg List.length eq
    simp at len
    simp [← len, bound]

theorem short_suffix (n i c : UInt64) (pre : List ReadyEntry)
    (eq : s.ready.toList = pre ++ xs) (idx : i.toNat = pre.length) (size : n.toNat = s.ready.size)
    (fuel : Nat) (short : fuel < 3*xs.length + 2) : loop fuel n i c s = none := by
  induction xs generalizing s i c pre fuel with
  | nil =>
    have last : i = n := UInt64.toNat_inj.mp (by
      have len := congrArg List.length eq
      simp at len
      omega)
    subst i
    match fuel with
    | 0 => rfl
    | 1 =>
      simp only [loop, «$block_scheduler_cancel_all_1$fuel», decide_eq_true_eq,
        show ¬n < n from Nat.lt_irrefl n.toNat, ↓reduceIte]
      rfl
    | _+2 => simp at short; omega
  | cons e es ih =>
    have len := congrArg List.length eq
    simp at len
    have more : i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    match fuel with
    | 0 => rfl
    | 1 | 2 =>
      simp only [loop, «$block_scheduler_cancel_all_1$fuel», decide_eq_true_eq, more,
        ↓reduceIte, «$block_scheduler_cancel_all_2$fuel», «$block_scheduler_cancel_all_4$fuel»]
      rfl
    | k+3 =>
      rw [advance s n i c more]
      have next : (i+1).toNat = (pre ++ [cancelled e]).length := by
        have bound := n.toNat_lt
        rw [UInt64.toNat_add, idx, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        simp
      exact ih (mark i s) (i+1) (c+1) _ (mark_head s es pre e i eq idx) next
        (by simp [mark, size]) k (by simp only [List.length_cons] at short; omega)

theorem cancel_short (h : Live s xs) (fuel : Nat) (short : fuel < 3*xs.length + 4) :
    «scheduler_cancel_all$fuel» (m := Option) fuel s = none := by
  obtain ⟨pre, eq, hd, bound⟩ := h
  match fuel with
  | 0 | 1 => rfl
  | k+2 =>
    simp only [«scheduler_cancel_all$fuel», «$block_scheduler_cancel_all_0$fuel»]
    exact short_suffix s xs _ _ 0 pre eq hd (narrow _ bound) k (by omega)

open FiberLease.Worker
inductive Ready (α : Type) where
  | spawn | yielded | io (data : α) (ok : Bool) (bytes : UInt64) (errno : UInt32)

def Ready.entry (id : UInt64) : Ready α → ReadyEntry
  | .spawn => ⟨id, .Start⟩
  | .yielded => ⟨id, .Yield⟩
  | .io _ ok bytes errno => ⟨id, if ok then .IoOk bytes else .IoErr errno⟩

def Ready.enqueue (id : UInt64) (q : SchedulerState) : Ready α → SchedulerState
  | .spawn => (scheduler_spawn q id).2
  | .yielded => (scheduler_apply_step q (.Yield id)).2
  | .io _ ok bytes errno => (scheduler_enqueue_io q id ok bytes errno).2

def Ready.pending (tags : Operation → UInt32) : Ready α → Option UInt32
  | .spawn => none
  | .yielded => some (tags .yieldOp)
  | .io .. => some (tags .readOp)

def Ready.wake : Ready α → Wake α
  | .spawn => .start
  | .yielded => .yielded
  | .io data .. => .io data

def Ready.point : Ready α → CancelPoint
  | .spawn => .beforeStart
  | .yielded => .afterYield
  | .io .. => .duringIo

structure Owner (α : Type) where
  slot : UInt64
  original : Ready α
  wrapped : Bool

def Owner.entry (o : Owner α) : ReadyEntry :=
  if o.wrapped then cancelled (o.original.entry o.slot) else o.original.entry o.slot

def Owner.cancel (o : Owner α) : Owner α := {o with wrapped := true}

def Owner.event (o : Owner α) : Wake α :=
  if o.wrapped then .cancelled o.original.wake else o.original.wake

theorem dispatch_owner (tags : Operation → UInt32) (o : Owner α) (scope : Bool) :
    o.event.inner = o.original.wake ∧
    dispatch.validate tags (o.original.pending tags) o.event scope =
      some ⟨o.wrapped, scope, o.original.point⟩ := by
  rw [validates_exactly]
  obtain ⟨slot, original, wrapped⟩ := o
  cases wrapped <;> cases original <;>
    simp [Owner.event, Ready.wake, Wake.inner, Wake.wrapped, Ready.pending, Ready.point, Expected]

theorem enqueue_owner (os : List (Owner α)) (id : UInt64) (r : Ready α)
    (h : Live s (os.map Owner.entry)) (room : s.ready.size+1 < 2^64) :
    Live (r.enqueue id s) ((os ++ [Owner.mk id r false]).map Owner.entry) := by
  rw [List.map_append]
  cases r with
  | spawn => exact spawn s _ h room id
  | yielded => exact yielded s _ h room id
  | io _ ok bytes errno => exact io s _ h room id ok bytes errno

theorem cancel_owners (os : List (Owner α)) (h : Live s (os.map Owner.entry)) (fuel : Nat) :
    ∃ after, «scheduler_cancel_all$fuel» (m := Option) (fuel + 3*os.length + 4) s =
      some (os.length.toUInt64, after) ∧ Live after ((os.map Owner.cancel).map Owner.entry) := by
  have same : ∀ o : Owner α, cancelled o.entry = o.cancel.entry := by
    intro o
    simp [Owner.entry, Owner.cancel, cancelled]
    split <;> rfl
  simpa only [List.length_map, List.map_map, Function.comp_def, same] using
    cancel_all s _ h fuel

theorem pop_owner (tags : Operation → UInt32) (o : Owner α) (os : List (Owner α)) (scope : Bool)
    (h : Live s ((o::os).map Owner.entry)) :
    ∃ d e, parseDispatch dispatchSource = some d ∧ (scheduler_pop_ready s).1 = some e ∧
      e.fiber_id = o.slot ∧ Live (scheduler_pop_ready s).2 (os.map Owner.entry) ∧
      o.event.inner = o.original.wake ∧
      d.validate tags (o.original.pending tags) o.event scope =
        some ⟨o.wrapped, scope, o.original.point⟩ := by
  obtain ⟨head, tail⟩ := pop s _ o.entry h
  refine ⟨dispatch, o.entry, dispatch_decoded, head, ?_, tail, dispatch_owner tags o scope⟩
  obtain ⟨slot, original, wrapped⟩ := o
  cases wrapped <;> cases original <;> rfl

open TableEquations

abbrev Cursor := UInt64 → UInt64 → UInt64 → SchedulerState → UInt64 × SchedulerState

-- Open only the recursive back edge. The residual function is arbitrary
-- and cannot be reached once every pending entry has been visited.
def roundTrip (rest : Cursor) : Cursor :=
  «open_$block_scheduler_cancel_all_1»
    («open_$block_scheduler_cancel_all_2» («open_$block_scheduler_cancel_all_4» rest))
    «open_$block_scheduler_cancel_all_3»

def rounds (rest : Cursor) : Nat → Cursor
  | 0 => rest
  | k+1 => roundTrip (rounds rest k)

theorem round_more (rest : Cursor) (n i c : UInt64) (more : i < n) :
    roundTrip rest n i c s = rest n (i+1) (c+1) (mark i s) := by
  simp only [roundTrip, «open_$block_scheduler_cancel_all_1», decide_eq_true_eq, more, ↓reduceIte]
  rfl

theorem round_done (rest : Cursor) (n c : UInt64) :
    roundTrip rest n n c s = (c,s) := by
  simp only [roundTrip, «open_$block_scheduler_cancel_all_1», decide_eq_true_eq,
    show ¬n < n from Nat.lt_irrefl n.toNat, ↓reduceIte]
  rfl

theorem executable_suffix (rest : Cursor) (k : Nat) (n i c : UInt64) (pre : List ReadyEntry)
    (eq : s.ready.toList = pre ++ xs) (idx : i.toNat = pre.length) (size : n.toNat = s.ready.size) :
    rounds rest (k + xs.length + 1) n i c s =
      (c + xs.length.toUInt64, {s with ready := (pre ++ xs.map cancelled).toArray}) := by
  induction xs generalizing s i c pre with
  | nil =>
    have last : i = n := UInt64.toNat_inj.mp (by
      have len := congrArg List.length eq
      simp at len
      omega)
    subst i
    simp only [rounds, round_done, List.map_nil, ← eq]
    simp
  | cons e es ih =>
    have len := congrArg List.length eq
    simp at len
    have more : i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next : (i+1).toNat = (pre ++ [cancelled e]).length := by
      have bound := n.toNat_lt
      rw [UInt64.toNat_add, idx, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      simp
    have tail := ih (mark i s) (i+1) (c+1) _ (mark_head s es pre e i eq idx) next
      (by simp [mark, size])
    rw [rounds, round_more s _ n i c more, List.length_cons, ← Nat.add_assoc, tail]
    simp [mark, UInt64.add_assoc, UInt64.add_comm]

def executeCancel (rest : Cursor) (depth : Nat) :=
  «open_scheduler_cancel_all» («open_$block_scheduler_cancel_all_0» (rounds rest depth))

theorem cancel_exact (rest : Cursor) (k fuel : Nat) (h : Live s xs) :
    let out := executeCancel rest (k + xs.length + 1) s
    out.1 = xs.length.toUInt64 ∧ Live out.2 (xs.map cancelled) ∧
      «scheduler_cancel_all$fuel» (m := Option) fuel s =
        if 3*xs.length + 4 ≤ fuel then some out else none := by
  obtain ⟨pre, eq, hd, bound⟩ := h
  have run := executable_suffix s xs rest k _ _ 0 pre eq hd (narrow _ bound)
  rw [UInt64.zero_add] at run
  dsimp only [executeCancel, «open_scheduler_cancel_all», «open_$block_scheduler_cancel_all_0»]
  rw [run]
  refine ⟨rfl, ⟨pre, by simp, hd, ?_⟩, ?_⟩
  · have len := congrArg List.length eq
    simp at len
    simp [← len, bound]
  · split
    · rename_i enough
      obtain ⟨m,rfl⟩ : ∃ m, fuel = m + 3*xs.length + 4 := ⟨fuel-(3*xs.length+4), by omega⟩
      have proof := cancel_suffix s xs m _ _ 0 pre eq hd (narrow _ bound)
      rw [UInt64.zero_add] at proof
      simp only [«scheduler_cancel_all$fuel», «$block_scheduler_cancel_all_0$fuel»]
      exact proof
    · exact cancel_short s xs ⟨pre,eq,hd,bound⟩ fuel (by omega)

end Vesper.QueueCorrespondence
