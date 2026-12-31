/-
The scheduler queue and the native event queue have different stores.
The native proof below uses the bodies from runtime.ves compiled into
QueueExtracted, including their finite-fuel variants. It stops at the
bytes offered to the host copy or the error offered to the resumer.
-/

namespace Vesper.QueueCorrespondence.Batches

set_option autoImplicit false

/-- Pulse event and error numbers from the native runtime. -/
def io : UInt64 := 2
def ioError : UInt64 := 5
def ioCode : UInt32 := UInt32.ofInt (Int.ofNat ioError.toNat)

def denied (c : Completion) : Completion := ⟨c.task, c.generation, ioCode, 0, 0⟩

def shifted (base : UInt64) (c : Completion) : Completion :=
  ⟨c.task, c.generation, 0, base + c.start, c.len⟩

private theorem guard_shape (base size : UInt64) (c : Completion) :
    queued_completion base size c =
      if c.errno != 0 then c
      else if decide (c.start > size) then denied c
      else if decide (c.len > size - c.start) then denied c
      else if decide (base + size < base) then denied c
      else shifted base c := by
  rfl

/-- The unsigned addition test also protects the next file offset. -/
theorem wraps_iff (a b : UInt64) :
    a + b < a ↔ 2^64 ≤ a.toNat + b.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have h₁ := a.toNat_lt
  have h₂ := b.toNat_lt
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A driver error keeps its task and status. No part of its span is read. -/
theorem queue_error (base size : UInt64) (c : Completion) (fail : c.errno ≠ 0) :
    queued_completion base size c = c := by
  rw [guard_shape, ite_eq_left (bne_iff_ne.mpr fail)]

/-- Failure is decided against the providing batch, before any future append. -/
theorem batch_check (base size : UInt64) (c : Completion) (ok : c.errno = 0) :
    queued_completion base size c =
      if c.start.toNat + c.len.toNat ≤ size.toNat ∧ base.toNat + size.toNat < 2^64
      then shifted base c else denied c := by
  rw [guard_shape]
  simp only [ok, bne_iff_ne, ne_eq, not_true_eq_false, ↓reduceIte, decide_eq_true_eq,
    wraps_iff, GT.gt]
  by_cases h : size < c.start
  · rw [ite_eq_left h, ite_eq_right]
    rw [UInt64.lt_iff_toNat_lt] at h
    omega
  rw [ite_eq_right h]
  rw [UInt64.lt_iff_toNat_lt] at h
  have le : c.start ≤ size := UInt64.le_iff_toNat_le.mpr (by omega)
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le size c.start le]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

def eventAt (base size : UInt64) (c : Completion) : Event :=
  let item := queued_completion base size c
  ⟨item.task, io, false, item.errno, item.start, item.len⟩

def publish (rt : NativeRuntime) (events : List Event) : NativeRuntime :=
  {rt with ready := rt.ready ++ events.toArray}

def hold (rt : NativeRuntime) (e : Event) : NativeRuntime :=
  {rt with ready := rt.ready.push e}

theorem push_rest (rt : NativeRuntime) (e : Event) (events : List Event) :
    publish (hold rt e) events = publish rt (e :: events) := by
  simp only [publish, hold, NativeRuntime.mk.injEq, and_self, and_true]
  apply Array.toList_inj.mp
  simp

noncomputable abbrev loop (fuel : Nat) (i n base : UInt64) (d : Completions) (s : NativeRuntime) :=
  «$block_enqueue_1$fuel» (m := Option) fuel i n base d s

theorem loop_stop (n base : UInt64) (d : Completions) (s : NativeRuntime) (k : Nat) :
    loop (k + 2) n n base d s = some ((), s) := by
  simp [loop, «$block_enqueue_1$fuel», «$block_enqueue_3$fuel»]

theorem loop_step (i n base : UInt64) (d : Completions) (s : NativeRuntime) (k : Nat)
    (c : Completion) (more : i < n) (atIndex : d.items[i.toNat]? = some c) :
    loop (k + 5) i n base d s =
      loop k (i + 1) n base d (hold s (eventAt base d.data.size.toUInt64 c)) := by
  unfold loop
  rw [«$block_enqueue_1$fuel»]
  simp only [more, decide_true, ↓reduceIte, «$block_enqueue_2$fuel», atIndex]
  rfl

private theorem one_more (i n : UInt64) (lt : i < n) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  have small := n.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at lt
  change i.toNat + 1 < 2^64
  omega

/-- Five blocks from the loop test to its next test, then the last
test and return. The loop does not consume items past its input. -/
theorem enqueue_suffix (d : Completions) (base n : UInt64) (xs : List Completion)
    (i : UInt64) (rt : NativeRuntime) (k : Nat)
    (rest : d.items.toList.drop i.toNat = xs)
    (size : i.toNat + xs.length = n.toNat) :
    loop (5 * xs.length + 2 + k) i n base d rt =
      some ((), publish rt (xs.map (eventAt base d.data.size.toUInt64))) := by
  induction xs generalizing i rt with
  | nil =>
    have same : i = n := UInt64.toNat_inj.mp (by simpa using size)
    subst i
    rw [show 5 * ([] : List Completion).length + 2 + k = k + 2 from by simp [Nat.add_comm]]
    rw [loop_stop]
    simp [publish]
  | cons c cs ih =>
    rw [List.length_cons] at size
    have more : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have found : d.items[i.toNat]? = some c := by
      have eq := congrArg List.head? rest
      simpa using eq
    have tail : d.items.toList.drop (i + 1).toNat = cs := by
      rw [one_more _ _ more, ← List.drop_drop, rest]
      rfl
    rw [List.length_cons, show 5 * (cs.length + 1) + 2 + k = (5 * cs.length + 2 + k) + 5
        from by omega, loop_step _ _ _ _ _ _ _ more found, ih _ _ tail (by rw [one_more _ _ more]; omega)]
    rw [List.map_cons, push_rest]

def events (rt : NativeRuntime) (d : Completions) :=
  d.items.toList.map (eventAt rt.inbox.size.toUInt64 d.data.size.toUInt64)

def appendBatch (s : NativeRuntime) (d : Completions) : NativeRuntime :=
  publish {s with inbox := s.inbox ++ d.data} (events s d)

def queueFuel (n : Nat) := 5 * n + 4

theorem enqueue_exact (s : NativeRuntime) (d : Completions) (k : Nat)
    (size : d.items.size < 2^64) :
    «enqueue$fuel» (m := Option) (queueFuel d.items.size + k) s d =
      some ((), appendBatch s d) := by
  have bound : d.items.size.toUInt64.toNat = d.items.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt size]
  have suffix := enqueue_suffix d s.inbox.size.toUInt64 d.items.size.toUInt64 d.items.toList
    0 {s with inbox := s.inbox ++ d.data} k (by simp) (by simp [bound])
  rw [Array.length_toList] at suffix
  rw [show queueFuel d.items.size + k = (5 * d.items.size + 2 + k) + 2 from by
        unfold queueFuel; omega]
  exact suffix

noncomputable abbrev copying (fuel : Nat) (i : UInt64) (bytes : Array UInt8)
    (e : Event) (inbox : Array UInt8) :=
  «$block_read_payload_18$fuel» (m := Option) fuel i e.len bytes e inbox

private theorem copy_step (e : Event) (inbox out : Array UInt8) (i : UInt64)
    (k : Nat) (more : i < e.len) (small : e.start.toNat + i.toNat < 2^64)
    (valid : e.start.toNat + i.toNat < inbox.size) :
    copying (k + 3) i out e inbox =
      copying k (i + 1) (out.push inbox[e.start.toNat + i.toNat]) e inbox := by
  unfold copying
  rw [«$block_read_payload_18$fuel»]
  simp only [more, decide_true, ↓reduceIte, «$block_read_payload_19$fuel»,
    UInt64.toNat_add, Nat.mod_eq_of_lt small, Array.getElem?_eq_getElem valid]
  rfl

/-- Every copied prefix is the corresponding range in the inbox. The
default arm of the generated byte lookup is unreachable on these inputs. -/
theorem read_prefix (e : Event) (inbox : Array UInt8) (k : Nat)
    (fits : e.start.toNat + e.len.toNat ≤ inbox.size) (small : inbox.size < 2^64)
    (remaining : Nat) (i : UInt64) (h : i.toNat + remaining = e.len.toNat) :
    copying (3 * remaining + 2 + k) i
        (inbox.extract e.start.toNat (e.start.toNat + i.toNat)) e inbox =
      some (.ok (inbox.extract e.start.toNat (e.start.toNat + e.len.toNat))) := by
  induction remaining generalizing i with
  | zero =>
    have eq : i = e.len := UInt64.toNat_inj.mp (by omega)
    subst i
    rw [show 3 * 0 + 2 + k = k + 2 by omega]
    simp [copying, «$block_read_payload_18$fuel», «$block_read_payload_20$fuel»]
  | succ n ih =>
    have lt : i < e.len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := one_more i e.len lt
    have idx : e.start.toNat + i.toNat < inbox.size := by omega
    rw [show 3 * (n + 1) + 2 + k = (3 * n + 2 + k) + 3 by omega,
      copy_step _ _ _ _ _ lt (by omega) idx,
      ← Array.extract_succ_right (by omega) idx,
      Nat.add_assoc e.start.toNat, ← next]
    exact ih _ (by omega)

def widen (code : UInt32) : UInt64 := UInt64.ofInt (Int.ofNat code.toNat)

private theorem read_shape (e : Event) (inbox : Array UInt8) (want offset : UInt64) (k : Nat) :
    «read_payload$fuel» (m := Option) (k + 12) inbox e want offset =
      if e.errno != 0 then some (.error (widen e.errno))
      else if decide (e.len > want) then some (.error ioError)
      else if decide (e.start > inbox.size.toUInt64) then some (.error ioError)
      else if decide (e.len > inbox.size.toUInt64 - e.start) then some (.error ioError)
      else if decide (offset + e.len < offset) then some (.error ioError)
      else copying k 0 #[] e inbox := rfl

def readFuel (n : Nat) := 3 * n + 14

/-- One successful delivery or a checked error. The arithmetic is over
natural offsets, including the next offset after the delivered span. -/
theorem read_exact (e : Event) (inbox : Array UInt8) (want offset : UInt64) (k : Nat)
    (small : inbox.size < 2^64) :
    «read_payload$fuel» (m := Option) (readFuel e.len.toNat + k) inbox e want offset =
      some (if e.errno ≠ 0 then .error (widen e.errno)
        else if e.len.toNat ≤ want.toNat ∧ e.start.toNat + e.len.toNat ≤ inbox.size ∧
            offset.toNat + e.len.toNat < 2^64
          then .ok (inbox.extract e.start.toNat (e.start.toNat + e.len.toNat))
          else .error ioError) := by
  have n : inbox.size.toUInt64.toNat = inbox.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  rw [show readFuel e.len.toNat + k = (3 * e.len.toNat + 2 + k) + 12 by
    unfold readFuel; omega, read_shape]
  simp only [bne_iff_ne, decide_eq_true_eq, GT.gt, wraps_iff]
  split
  · rfl
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    rw [ite_eq_right (by omega)]
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, n] at h
    rw [ite_eq_right (by omega)]
  rename_i _ fit start
  rw [UInt64.lt_iff_toNat_lt] at fit
  rw [UInt64.lt_iff_toNat_lt, n] at start
  have le : e.start ≤ inbox.size.toUInt64 := UInt64.le_iff_toNat_le.mpr (by omega)
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le, n]
  split
  · rw [ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  have copied := read_prefix e inbox k (by omega) small e.len.toNat 0 (by simp)
  have empty : inbox.extract e.start.toNat e.start.toNat = #[] :=
    Array.extract_eq_empty_iff.mpr (Nat.min_le_left _ _)
  simpa [empty] using copied

theorem stable_slice (prior data later : Array UInt8) (start count : Nat)
    (fits : start + count ≤ data.size) :
    (prior ++ data ++ later).extract (prior.size + start) (prior.size + start + count) =
      data.extract start (start + count) := by
  rw [Array.extract_append]
  have empty : later.extract (prior.size + start - (prior ++ data).size)
      (prior.size + start + count - (prior ++ data).size) = #[] := by
    apply Array.extract_eq_empty_iff.mpr
    rw [Array.size_append]
    omega
  rw [empty, Array.append_empty, Array.extract_append]
  have past : prior.extract (prior.size + start) (prior.size + start + count) = #[] :=
    Array.extract_eq_empty_iff.mpr (by omega)
  rw [past, Array.empty_append, Nat.add_assoc]
  simp

def fromBatch (data : Array UInt8) (c : Completion) (want offset : UInt64) :
    Except UInt64 (Array UInt8) :=
  if c.errno ≠ 0 then .error (widen c.errno)
  else if c.len.toNat ≤ want.toNat ∧ c.start.toNat + c.len.toNat ≤ data.size ∧
      offset.toNat + c.len.toNat < 2^64
    then .ok (data.extract c.start.toNat (c.start.toNat + c.len.toNat))
    else .error ioError

/-- The result of the emitted read is independent of both adjacent batches.
An invalid original span stays invalid even after the inbox has grown. -/
theorem isolated_read (prior data later : Array UInt8) (c : Completion)
    (want offset : UInt64) (k : Nat)
    (small : (prior ++ data ++ later).size < 2^64) :
    let e := eventAt prior.size.toUInt64 data.size.toUInt64 c
    «read_payload$fuel» (m := Option) (readFuel e.len.toNat + k)
        (prior ++ data ++ later) e want offset =
      some (fromBatch data c want offset) := by
  dsimp only
  rw [read_exact _ _ _ _ _ small]
  simp only [Array.size_append] at small
  have p : prior.size.toUInt64.toNat = prior.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show prior.size < 2^64 by omega)]
  have d : data.size.toUInt64.toNat = data.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show data.size < 2^64 by omega)]
  unfold eventAt fromBatch
  by_cases err : c.errno ≠ 0
  · simp only [queue_error _ _ _ err, ite_eq_left err]
  have ok : c.errno = 0 := Classical.byContradiction err
  simp only [batch_check _ _ _ ok, p, d, ok, ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases fits : c.start.toNat + c.len.toNat ≤ data.size
  · have accept : c.start.toNat + c.len.toNat ≤ data.size ∧ prior.size + data.size < 2^64 :=
      ⟨fits, by omega⟩
    have idx : (prior.size.toUInt64 + c.start).toNat = prior.size + c.start.toNat := by
      rw [UInt64.toNat_add, p, Nat.mod_eq_of_lt (by omega)]
    have delivery : prior.size + c.start.toNat + c.len.toNat ≤ (prior ++ data ++ later).size := by
      simp only [Array.size_append]; omega
    rw [ite_eq_left accept]
    simp only [↓reduceIte, shifted, idx, delivery, fits, not_true_eq_false,
      stable_slice _ _ _ _ _ fits]
  · have bad : ioCode ≠ 0 := by decide
    have code : widen ioCode = ioError := by decide
    simp [fits, denied, bad, code]

def cancelled (e : Event) := {e with cancelled := true}

def withRows (s : NativeRuntime) (rows : List Event) :=
  {s with ready := rows.toArray}

noncomputable abbrev sweep (k : Nat) (i n : UInt64) (s : NativeRuntime) :=
  «$block_cancel_ready_1$fuel» (m := Option) k i n s

private theorem sweep_step (k : Nat) (i n : UInt64) (s : NativeRuntime)
    (e : Event) (more : i < n) (read : s.ready[i.toNat]? = some e) :
    sweep (k + 5) i n s = sweep k (i + 1) n
      {s with ready := s.ready.setIfInBounds i.toNat (cancelled e)} := by
  unfold sweep
  rw [«$block_cancel_ready_1$fuel»]
  simp only [more, decide_true, ↓reduceIte, «$block_cancel_ready_2$fuel», read]
  rfl

private theorem head_lookup (front rest : List Event) (e : Event) :
    (front ++ e :: rest).toArray[front.length]? = some e := by
  rw [← Array.getElem?_toList]
  simp

private theorem mark_head (front rest : List Event) (e : Event) :
    (front ++ e :: rest).toArray.setIfInBounds front.length (cancelled e) =
      (front ++ [cancelled e] ++ rest).toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_setIfInBounds]
  simp only
  rw [List.set_append_right _ _ (Nat.le_refl _)]
  simp

/-- Cancellation writes each pending flag once. The consumed prefix, head,
inbox and all metadata of every pending item are unchanged. -/
theorem cancel_suffix (n : UInt64) (s : NativeRuntime) (k : Nat)
    (pending front : List Event) (i : UInt64) (head : i.toNat = front.length)
    (size : n.toNat = front.length + pending.length) :
    sweep (5 * pending.length + 2 + k) i n (withRows s (front ++ pending)) =
      some ((), withRows s (front ++ pending.map cancelled)) := by
  induction pending generalizing front i with
  | nil =>
    simp only [List.length_nil] at size
    have h : i = n := UInt64.toNat_inj.mp (by omega)
    subst i
    rw [show 5 * ([] : List Event).length + 2 + k = k + 2 by simp [Nat.add_comm]]
    simp [sweep, «$block_cancel_ready_1$fuel», «$block_cancel_ready_3$fuel»]
  | cons e rest ih =>
    simp only [List.length_cons] at size ⊢
    have lt : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have read : (withRows s (front ++ e :: rest)).ready[i.toNat]? = some e := by
      rw [head]; exact head_lookup _ _ _
    rw [show 5 * (rest.length + 1) + 2 + k = 5 * rest.length + 2 + k + 5 by omega,
      sweep_step _ _ _ _ _ lt read, head]
    simp only [withRows, mark_head]
    have next := one_more i n lt
    have step := ih (front ++ [cancelled e]) (i + 1)
      (by simp [next, head]) (by simp; omega)
    simpa [withRows] using step

theorem cancel_exact (s : NativeRuntime) (front pending : List Event) (k : Nat)
    (rows : s.ready.toList = front ++ pending)
    (head : s.ready_head.toNat = front.length) (small : s.ready.size < 2^64) :
    «cancel_ready$fuel» (m := Option) (queueFuel pending.length + k) s =
      some ((), withRows s (front ++ pending.map cancelled)) := by
  have size : s.ready.size.toUInt64.toNat = front.length + pending.length := by
    have len := congrArg List.length rows
    simpa [Nat.toUInt64, Nat.mod_eq_of_lt small] using len
  have result := cancel_suffix s.ready.size.toUInt64 s k pending front s.ready_head head size
  have whole : withRows s (front ++ pending) = s := by
    rw [← rows]; simp [withRows]
  rw [whole] at result
  rw [show queueFuel pending.length + k = 5 * pending.length + 2 + k + 2 by
    unfold queueFuel; omega]
  exact result

/-- Pending events form a suffix. Popping leaves the backing array and
the inbox in place. The next tick can move the remaining suffix. -/
def Pending (s : NativeRuntime) (xs : List Event) : Prop :=
  ∃ front, s.ready.toList = front ++ xs ∧ s.ready_head.toNat = front.length ∧
    s.ready.size < 2^64

theorem enqueue_pending (s : NativeRuntime) (d : Completions) (xs : List Event)
    (h : Pending s xs) (space : s.ready.size + d.items.size < 2^64) :
    Pending (appendBatch s d) (xs ++ events s d) ∧
      (appendBatch s d).inbox = s.inbox ++ d.data := by
  obtain ⟨front, rows, head, _⟩ := h
  refine ⟨⟨front, ?_, head, ?_⟩, rfl⟩
  · simp [appendBatch, publish, rows]
  · simpa [appendBatch, publish, events] using space

theorem cancel_pending (s : NativeRuntime) (xs : List Event) (k : Nat) (h : Pending s xs) :
    ∃ next, «cancel_ready$fuel» (m := Option) (queueFuel xs.length + k) s = some ((), next) ∧
      Pending next (xs.map cancelled) ∧ next.inbox = s.inbox := by
  obtain ⟨front, rows, head, small⟩ := h
  refine ⟨_, cancel_exact s front xs k rows head small, ⟨front, ?_, head, ?_⟩, rfl⟩
  · simp [withRows]
  · have n := congrArg List.length rows
    simp at n
    simp [withRows, ← n, small]

private theorem pop_shape (s : NativeRuntime) :
    pop_ready s =
      if decide (s.ready_head < s.ready.size.toUInt64) then
        (s.ready[s.ready_head.toNat]?, {s with ready_head := s.ready_head + 1})
      else (s.ready[s.ready_head.toNat]?, s) := rfl

def cleared : NativeRuntime := ⟨#[], 0, #[]⟩

-- The native compact loop reads from the pending suffix and writes rows
-- from index zero. Its inner loop copies only the selected read interval.
noncomputable abbrev moveRows (fuel : Nat) (i n head : UInt64)
    (bytes inbox : Array UInt8) (ready : Array Event) :=
  «$block_compact_12$fuel» (m := Option) fuel i n head n bytes inbox ready

noncomputable abbrev moveBytes (fuel : Nat) (i n head j : UInt64)
    (bytes : Array UInt8) (e : Event) (start : UInt64)
    (inbox : Array UInt8) (ready : Array Event) :=
  «$block_compact_27$fuel» (m := Option) fuel i n j e.len head n bytes i e start inbox ready

private theorem byte_step (e : Event) (i n head j start : UInt64)
    (bytes inbox : Array UInt8) (ready : Array Event) (k : Nat)
    (more : j < e.len) (small : e.start.toNat + j.toNat < 2^64)
    (valid : e.start.toNat + j.toNat < inbox.size) :
    moveBytes (k + 3) i n head j bytes e start inbox ready =
      moveBytes k i n head (j + 1) (bytes.push inbox[e.start.toNat + j.toNat]) e start inbox ready := by
  unfold moveBytes
  rw [«$block_compact_27$fuel»]
  simp only [more, decide_true, ↓reduceIte, «$block_compact_28$fuel»,
    UInt64.toNat_add, Nat.mod_eq_of_lt small, Array.getElem?_eq_getElem valid]
  rfl

private theorem bytes_exact (e : Event) (i n head : UInt64)
    (bytes inbox : Array UInt8) (ready : Array Event) (k : Nat)
    (fits : e.start.toNat + e.len.toNat ≤ inbox.size) (small : inbox.size < 2^64)
    (remaining : Nat) (j : UInt64) (h : j.toNat + remaining = e.len.toNat) :
    moveBytes (3 * remaining + 6 + k) i n head j
        (bytes ++ inbox.extract e.start.toNat (e.start.toNat + j.toNat))
        e bytes.size.toUInt64 inbox ready =
      moveRows k (i + 1) n head
        (bytes ++ inbox.extract e.start.toNat (e.start.toNat + e.len.toNat)) inbox
        (ready.setIfInBounds i.toNat { e with start := bytes.size.toUInt64 }) := by
  induction remaining generalizing j with
  | zero =>
    have eq : j = e.len := UInt64.toNat_inj.mp (by omega)
    subst j
    rw [show 3 * 0 + 6 + k = k + 6 by omega]
    unfold moveBytes
    rw [«$block_compact_27$fuel»]
    rw [ite_eq_right (by simp)]
    rfl
  | succ m ih =>
    have lt : j < e.len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := one_more j e.len lt
    have idx : e.start.toNat + j.toNat < inbox.size := by omega
    rw [show 3 * (m + 1) + 6 + k = (3 * m + 6 + k) + 3 by omega,
      byte_step _ _ _ _ _ _ _ _ _ _ lt (by omega) idx, ← Array.append_push,
      ← Array.extract_succ_right (by omega) idx, Nat.add_assoc e.start.toNat, ← next]
    exact ih _ (by omega)

def invalidStart : UInt64 := UInt64.ofNat (2^64 - 1)

/-- Each valid I/O record keeps its bytes at the next free offset.
Malformed intervals receive the reserved start value. -/
def relocate (inbox bytes : Array UInt8) (e : Event) : Event × Array UInt8 :=
  if e.kind = io then
    if e.start.toNat + e.len.toNat ≤ inbox.size then
      ({e with start := bytes.size.toUInt64},
        bytes ++ inbox.extract e.start.toNat (e.start.toNat + e.len.toNat))
    else ({e with start := invalidStart}, bytes)
  else (e, bytes)

private theorem move_step (e : Event) (i n head : UInt64)
    (bytes inbox : Array UInt8) (ready : Array Event) (k : Nat)
    (more : i < n) (read : ready[(head + i).toNat]? = some e) (small : inbox.size < 2^64) :
    ∃ spare, moveRows (3 * e.len.toNat + 13 + k) i n head bytes inbox ready =
      moveRows (k + spare) (i + 1) n head (relocate inbox bytes e).2 inbox
        (ready.setIfInBounds i.toNat (relocate inbox bytes e).1) := by
  have size : inbox.size.toUInt64.toNat = inbox.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  rw [show 3 * e.len.toNat + 13 + k = (3 * e.len.toNat + 6 + k) + 7 by omega]
  unfold moveRows
  rw [«$block_compact_12$fuel»]
  simp only [more, decide_true, ↓reduceIte, «$block_compact_13$fuel», read,
    «$block_compact_16$fuel», beq_iff_eq, relocate, io]
  split
  · rename_i kind
    simp only [«$block_compact_18$fuel», decide_eq_true_eq,
      show (e.kind = 2) = True from eq_true kind, ↓reduceIte]
    split
    · rename_i start
      simp only [«$block_compact_21$fuel», «$block_compact_23$fuel», decide_eq_true_eq,
        UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ start, size]
      rw [UInt64.le_iff_toNat_le, size] at start
      split
      · have fits : e.start.toNat + e.len.toNat ≤ inbox.size := by omega
        refine ⟨0, ?_⟩
        rw [ite_eq_left fits]
        have result := bytes_exact e i n head bytes inbox ready k fits small e.len.toNat 0 (by simp)
        have empty : inbox.extract e.start.toNat e.start.toNat = #[] :=
          Array.extract_eq_empty_iff.mpr (Nat.min_le_left _ _)
        simpa [«$block_compact_24$fuel», empty, moveBytes, moveRows] using result
      · rw [ite_eq_right (by omega)]
        refine ⟨3 * e.len.toNat + 2, ?_⟩
        rw [show 3 * e.len.toNat + 6 + k = k + (3 * e.len.toNat + 2) + 4 by omega]
        rfl
    · rename_i start
      rw [UInt64.le_iff_toNat_le, size] at start
      rw [ite_eq_right (by omega)]
      refine ⟨3 * e.len.toNat + 2, ?_⟩
      rw [show 3 * e.len.toNat + 6 + k = k + (3 * e.len.toNat + 2) + 4 by omega]
      rfl
  · rename_i kind
    refine ⟨3 * e.len.toNat + 6, ?_⟩
    simp only [kind, ↓reduceIte]
    rw [Nat.add_comm (3 * e.len.toNat + 6) k]
    rfl

/-- Compact in order, accumulating rows and just the bytes selected by them. -/
def repack (inbox : Array UInt8) : List Event → List Event → Array UInt8 → NativeRuntime
  | [], done, bytes => ⟨done.toArray, 0, bytes⟩
  | e :: tail, done, bytes =>
    let (moved, data) := relocate inbox bytes e
    repack inbox tail (done ++ [moved]) data

/-- A row takes at most thirteen blocks plus three per copied byte.
Two final blocks test the bound and truncate the array. -/
def moveFuel : List Event → Nat
  | [] => 2
  | e :: tail => 3 * e.len.toNat + 13 + moveFuel tail

def image (s : NativeRuntime) := ((), s.ready, s.ready_head, s.inbox)

-- Each write consumes the first spare slot. The old source slot becomes
-- the last spare slot, so later iterations still read the original suffix.
private theorem rows_exact (n head : UInt64) (inbox : Array UInt8)
    (small : inbox.size < 2^64) (positive : 0 < head.toNat) (xs done gap : List Event)
    (bytes : Array UInt8) (ready : Array Event) (i : UInt64) (k : Nat)
    (rows : ready.toList = done ++ gap ++ xs)
    (fits : ready.size < 2^64) (idx : i.toNat = done.length)
    (pad : head.toNat = gap.length) (size : n.toNat = done.length + xs.length) :
    moveRows (moveFuel xs + k) i n head bytes inbox ready =
      some (image (repack inbox xs done bytes)) := by
  induction xs generalizing done gap bytes ready i k with
  | nil =>
    have eq : i = n := UInt64.toNat_inj.mp (by simp at size; omega)
    subst i
    have kept : ready.extract 0 n.toNat = done.toArray := by
      apply Array.toList_inj.mp
      rw [Array.toList_extract, rows, idx]
      simp
    rw [moveFuel, Nat.add_comm]
    simp [moveRows, «$block_compact_12$fuel», «$block_compact_14$fuel», kept, repack, image]
  | cons e rest ih =>
    simp only [List.length_cons] at size
    have lt : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have len := congrArg List.length rows
    simp only [Array.length_toList, List.length_append, List.length_cons] at len
    have offset : (head + i).toNat = (done ++ gap).length := by
      rw [UInt64.toNat_add, idx, pad, List.length_append, Nat.mod_eq_of_lt (by omega)]
      omega
    have read : ready[(head + i).toNat]? = some e := by
      rw [← Array.getElem?_toList, offset, rows]
      simp
    rw [moveFuel, Nat.add_assoc]
    obtain ⟨spare, step⟩ := move_step e i n head bytes inbox ready (moveFuel rest + k) lt read small
    rw [step, Nat.add_assoc]
    cases gap with
    | nil => simp at pad; omega
    | cons x tail =>
      let moved := relocate inbox bytes e
      have update : (ready.setIfInBounds i.toNat moved.1).toList =
          (done ++ [moved.1]) ++ (tail ++ [e]) ++ rest := by
        rw [Array.toList_setIfInBounds, rows, idx, List.append_assoc,
          List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
        simp
      have next := one_more i n lt
      exact ih (done ++ [moved.1]) (tail ++ [e]) moved.2 _ (i + 1) (k + spare) update
        (by simpa using fits) (by simp [next, idx]) (by simpa using pad) (by simp; omega)

/-- Eight entry blocks reach the loop. The two shorter exits either
clear an empty queue or keep a small consumed prefix in place. -/
def compactFuel (xs : List Event) := moveFuel xs + 8
abbrev compactAfter : UInt64 := 64

def compacted (s : NativeRuntime) (xs : List Event) : NativeRuntime :=
  match xs with
  | [] => cleared
  | _ :: _ =>
    if s.ready_head < compactAfter ∨ s.ready_head.toNat < xs.length then s
    else repack s.inbox xs [] #[]

theorem compact_pending (s : NativeRuntime) (xs : List Event) (k : Nat)
    (h : Pending s xs) (small : s.inbox.size < 2^64) :
    «compact$fuel» (m := Option) (compactFuel xs + k) s.ready s.ready_head s.inbox =
      some (image (compacted s xs)) := by
  obtain ⟨front, rows, head, fits⟩ := h
  have size := congrArg List.length rows
  simp only [Array.length_toList, List.length_append] at size
  have length : s.ready.size.toUInt64.toNat = s.ready.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt fits]
  rw [show compactFuel xs + k = (moveFuel xs + k) + 8 by unfold compactFuel; omega]
  simp only [«compact$fuel», «$block_compact_0$fuel», decide_eq_true_eq]
  cases xs with
  | nil =>
    have empty : s.ready_head ≥ s.ready.size.toUInt64 := by
      change s.ready.size.toUInt64 ≤ s.ready_head
      rw [UInt64.le_iff_toNat_le]; simp at size; omega
    rw [ite_eq_left empty]
    rfl
  | cons e tail =>
    have more : ¬s.ready_head ≥ s.ready.size.toUInt64 := by
      change ¬s.ready.size.toUInt64 ≤ s.ready_head
      rw [UInt64.le_iff_toNat_le]; simp at size; omega
    let n := s.ready.size.toUInt64 - s.ready_head
    have count : n.toNat = (e :: tail).length := by
      have le : s.ready_head ≤ s.ready.size.toUInt64 := UInt64.le_iff_toNat_le.mpr (by omega)
      unfold n
      rw [UInt64.toNat_sub_of_le _ _ le]
      omega
    rw [ite_eq_right more]
    simp only [«$block_compact_2$fuel», «$block_compact_3$fuel», decide_eq_true_eq,
      compacted, compactAfter]
    split
    · rename_i short
      rw [ite_eq_left (Or.inl short)]
      rfl
    · rename_i long
      simp only [«$block_compact_6$fuel», «$block_compact_7$fuel», decide_eq_true_eq]
      split
      · rename_i few
        have lt : s.ready_head.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp few
        rw [ite_eq_left (Or.inr (show s.ready_head.toNat < (e :: tail).length by omega))]
        rfl
      · rename_i enough
        have ge : ¬s.ready_head.toNat < n.toNat := fun lt => enough (UInt64.lt_iff_toNat_lt.mpr lt)
        have positive : 0 < s.ready_head.toNat := by simp at count; omega
        rw [ite_eq_right (fun h => Or.elim h long (fun few => ge (by rwa [count])))]
        exact rows_exact n s.ready_head s.inbox small positive (e :: tail) [] front #[] s.ready 0 k
          (by simpa using rows) fits rfl head (by simpa using count)

theorem pop_pending (s : NativeRuntime) (e : Event) (xs : List Event)
    (h : Pending s (e :: xs)) :
    ready_is_empty s = false ∧
      ∃ next, pop_ready s = (some e, next) ∧ Pending next xs ∧ next.inbox = s.inbox := by
  obtain ⟨front, rows, head, small⟩ := h
  have n := congrArg List.length rows
  simp only [Array.length_toList, List.length_append, List.length_cons] at n
  have length : s.ready.size.toUInt64.toNat = s.ready.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  have lt : s.ready_head < s.ready.size.toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have more : ¬s.ready_head ≥ s.ready.size.toUInt64 := by
    change ¬s.ready.size.toUInt64 ≤ s.ready_head
    rw [UInt64.le_iff_toNat_le]; omega
  have read : s.ready[s.ready_head.toNat]? = some e := by
    rw [← Array.getElem?_toList, rows, head]
    simp
  rw [pop_shape]
  simp only [lt, decide_true, ↓reduceIte, read]
  refine ⟨?_, _, rfl, ⟨front ++ [e], ?_, ?_, small⟩, rfl⟩
  · exact decide_eq_false more
  · simp [rows]
  · simp [one_more _ _ lt, head]

theorem compact_empty (s : NativeRuntime) (h : Pending s []) :
    ready_is_empty s = true ∧ pop_ready s = (none, s) ∧
      (∀ k, «compact$fuel» (m := Option) (k + 3) s.ready s.ready_head s.inbox = some (image cleared)) ∧
      Pending cleared [] := by
  obtain ⟨front, rows, head, small⟩ := h
  have n := congrArg List.length rows
  simp at n
  have eq : s.ready_head = s.ready.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [head, ← n]
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  have read : s.ready[s.ready_head.toNat]? = none :=
    Array.getElem?_eq_none (by omega)
  refine ⟨?_, ?_, ?_, ⟨[], rfl, rfl, by decide⟩⟩
  · change decide (s.ready_head ≥ s.ready.size.toUInt64) = true
    simp [eq]
  · rw [pop_shape, read]
    simp [eq]
  · intro k
    simp [«compact$fuel», «$block_compact_0$fuel», «$block_compact_1$fuel», eq, image, cleared]

/-- A proof witness records the bytes present before the poll and the bytes
from that poll. The runtime itself still stores only the shifted event. -/
structure Ticket where
  prior : Array UInt8
  batch : Array UInt8
  item : Completion
  requested : Bool

def Ticket.event (t : Ticket) : Event :=
  {eventAt t.prior.size.toUInt64 t.batch.size.toUInt64 t.item with cancelled := t.requested}

def Ticket.mark (t : Ticket) := {t with requested := true}

def Ticket.stored (t : Ticket) (inbox : Array UInt8) : Prop :=
  ∃ later, inbox = t.prior ++ t.batch ++ later

def Tracked (s : NativeRuntime) (xs : List Ticket) : Prop :=
  Pending s (xs.map Ticket.event) ∧ ∀ t ∈ xs, t.stored s.inbox

def arrived (s : NativeRuntime) (d : Completions) : List Ticket :=
  d.items.toList.map fun item => ⟨s.inbox, d.data, item, false⟩

theorem event_key (t : Ticket) :
    t.event.task = t.item.task ∧ t.event.kind = io ∧ t.event.cancelled = t.requested := by
  refine ⟨?_, rfl, rfl⟩
  simp only [Ticket.event, eventAt, guard_shape]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> rfl

theorem tracked_empty : Tracked cleared [] :=
  ⟨⟨[], rfl, rfl, by decide⟩, by simp⟩

theorem tracked_enqueue (s : NativeRuntime) (d : Completions) (xs : List Ticket) (k : Nat)
    (h : Tracked s xs) (space : s.ready.size + d.items.size < 2^64) :
    «enqueue$fuel» (m := Option) (queueFuel d.items.size + k) s d =
        some ((), appendBatch s d) ∧
      Tracked (appendBatch s d) (xs ++ arrived s d) := by
  refine ⟨enqueue_exact _ _ _ (by omega), ?_, ?_⟩
  · rw [List.map_append]
    have placed : (arrived s d).map Ticket.event = events s d := by
      simp only [arrived, List.map_map, events]
      rfl
    rw [placed]
    exact (enqueue_pending _ _ _ h.1 space).1
  · intro t ht
    rcases List.mem_append.mp ht with old | new
    · obtain ⟨later, eq⟩ := h.2 t old
      exact ⟨later ++ d.data, by simp [appendBatch, publish, eq, Array.append_assoc]⟩
    · obtain ⟨item, _, rfl⟩ := List.mem_map.mp new
      exact ⟨#[], by simp [appendBatch, publish]⟩

theorem tracked_cancel (s : NativeRuntime) (xs : List Ticket) (k : Nat) (h : Tracked s xs) :
    ∃ next, «cancel_ready$fuel» (m := Option) (queueFuel xs.length + k) s = some ((), next) ∧
      Tracked next (xs.map Ticket.mark) := by
  obtain ⟨next, run, rows, same⟩ := cancel_pending _ _ k h.1
  rw [List.length_map] at run
  refine ⟨next, run, ?_, ?_⟩
  · rw [List.map_map] at rows ⊢
    exact rows
  · intro t ht
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp ht
    rw [same]
    exact h.2 old mem

/-- Pop the oldest pending completion. The task and cancellation bit are
available before the resumer chooses between cancellation and delivery. -/
theorem tracked_pop (s : NativeRuntime) (t : Ticket) (xs : List Ticket)
    (h : Tracked s (t :: xs)) :
    ∃ next, pop_ready s = (some t.event, next) ∧
      Tracked next xs ∧ t.stored next.inbox ∧ next.inbox = s.inbox := by
  obtain ⟨_, next, run, pending, same⟩ :=
    pop_pending s t.event (xs.map Ticket.event) h.1
  refine ⟨next, run, ⟨pending, ?_⟩, ?_, same⟩
  · intro u mem
    rw [same]
    exact h.2 u (List.mem_cons_of_mem _ mem)
  · rw [same]
    exact h.2 t (by simp)

/-- A read selected for delivery sees exactly its own data. Marking an
event for cancellation never substitutes another event's data. -/
theorem ticket_payload (t : Ticket) (inbox : Array UInt8)
    (want offset : UInt64) (k : Nat) (stored : t.stored inbox) (small : inbox.size < 2^64) :
    «read_payload$fuel» (m := Option) (readFuel t.event.len.toNat + k)
        inbox t.event want offset =
      some (fromBatch t.batch t.item want offset) := by
  obtain ⟨later, rfl⟩ := stored
  have result := isolated_read t.prior t.batch later t.item want offset k small
  dsimp only at result
  rw [read_exact _ _ _ _ _ small] at result ⊢
  exact result

/-- Keep the driver's errno distinct from the error carried by an item.
The poll may have committed some completions even if the call reports an
error. In that case the tick defers popping them. -/
noncomputable def pollResult (s : NativeRuntime) (d : Completions) (errno : UInt32)
    (budget : Nat) : Option (Option Event × NativeRuntime) := do
  let (_, next) ← «enqueue$fuel» (m := Option) budget s d
  if errno = 0 then return pop_ready next
  return (none, next)

theorem poll_failure (s : NativeRuntime) (d : Completions) (xs : List Ticket)
    (errno : UInt32) (k : Nat) (fail : errno ≠ 0) (h : Tracked s xs)
    (room : s.ready.size + d.items.size < 2^64) :
    ∃ next, pollResult s d errno (queueFuel d.items.size + k) = some (none, next) ∧
      Tracked next (xs ++ arrived s d) ∧ next.inbox = s.inbox ++ d.data := by
  obtain ⟨run, ready⟩ := tracked_enqueue s d xs k h room
  exact ⟨_, by simp [pollResult, run, fail], ready, rfl⟩

theorem poll_success (s : NativeRuntime) (d : Completions) (xs : List Ticket)
    (t : Ticket) (rest : List Ticket) (k : Nat)
    (fifo : xs ++ arrived s d = t :: rest) (h : Tracked s xs)
    (room : s.ready.size + d.items.size < 2^64) :
    ∃ next, pollResult s d 0 (queueFuel d.items.size + k) = some (some t.event, next) ∧
      Tracked next rest ∧ t.stored next.inbox ∧ next.inbox = s.inbox ++ d.data := by
  obtain ⟨run, ready⟩ := tracked_enqueue s d xs k h room
  rw [fifo] at ready
  obtain ⟨next, pop, tail, stored, same⟩ := tracked_pop _ _ _ ready
  exact ⟨next, by simp [pollResult, run, pop], tail, stored, same⟩

theorem poll_empty (s : NativeRuntime) (d : Completions) (xs : List Ticket)
    (k : Nat) (empty : xs ++ arrived s d = []) (h : Tracked s xs)
    (room : s.ready.size + d.items.size < 2^64) :
    ∃ next, pollResult s d 0 (queueFuel d.items.size + k) = some (none, next) ∧
      Tracked next [] ∧ ∀ spare, «compact$fuel» (m := Option) (spare + 3)
        next.ready next.ready_head next.inbox = some (image cleared) := by
  obtain ⟨run, ready⟩ := tracked_enqueue s d xs k h room
  rw [empty] at ready
  obtain ⟨_, pop, reset, _⟩ := compact_empty _ ready.1
  exact ⟨_, by simp [pollResult, run, pop], ready, reset⟩

def report : Except UInt64 (Array UInt8) → Report
  | .ok bs => .bytes bs.size.toUInt64
  | .error errno => .error errno.toUInt32

def result (t : Ticket) (want offset : UInt64) : Report :=
  if t.item.errno ≠ 0 then .error t.item.errno
  else if t.item.len.toNat ≤ want.toNat ∧
      t.item.start.toNat + t.item.len.toNat ≤ t.batch.size ∧
      offset.toNat + t.item.len.toNat < 2^64 then .bytes t.item.len
  else .error ioCode

private theorem narrow (code : UInt32) : (widen code).toUInt32 = code := by
  apply UInt32.toNat_inj.mp
  have lt := code.toNat_lt
  simp [widen, UInt64.ofInt]
  omega

theorem report_exact (t : Ticket) (want offset : UInt64) :
    report (fromBatch t.batch t.item want offset) = result t want offset := by
  unfold fromBatch result
  split
  · simp [report, narrow]
  split
  · rename_i h
    simp only [report, Array.size_extract, Nat.min_eq_left h.2.1]
    simp
  · rfl

open FiberLease.Worker

variable {α σ : Type}

/-- An id in a well-formed table selects the request that carries it. -/
private theorem find_id (r : Request α σ UInt64) (rs : List (Request α σ UInt64))
    (unique : rs.Pairwise (fun a b => a.id ≠ b.id)) (mem : r ∈ rs) :
    rs.find? (fun q => q.id == r.id) = some r := by
  induction rs with
  | nil => simp at mem
  | cons q rs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp mem with eq | later
    · subst q; simp
    · have miss : (q.id == r.id) = false := by simpa using head r later
      simp [List.find?, miss, ih tail later]

theorem matched_request (tags : Operation → UInt32) (table : Table α σ UInt64)
    (w : table.Wf) (reading : Reading tags table) (r : Request α σ UInt64) (mem : r ∈ table.requests)
    (outcome : Report) :
    ∃ rest, issue tags table (.terminal r.id outcome) =
        ([.put r.task (outcome.ready r.resources)], rest) ∧ rest.Wf ∧ Reading tags rest ∧
      (∀ q ∈ table.requests, q.id ≠ r.id → q ∈ rest.requests) ∧
      ∀ repeated, issue tags rest (.terminal r.id repeated) = ([], rest) := by
  let rest := {table with requests := table.requests.eraseP (fun q => q.id == r.id)}
  have take : takeRequest table r.id = some (r, rest) :=
    (take_iff _ _ _ _).mpr ⟨find_id _ _ w.unique mem, rfl⟩
  have checked : checkedTake requestWords table r.id = some (r, rest) := by
    rw [production_take, take]
  obtain ⟨_, _, issued, stale, others, reads, _⟩ :=
    terminal_owner tags table w reading r.id r rest checked outcome
  refine ⟨rest, issued, (take_owned _ w _ _ _ take).2.2.1, reads, others, ?_⟩
  intro repeated
  simp only [issue, stale]

/-- Bridge from a native poll to the request table for a read selected for
delivery. The request id and the task handle are distinct. Their association
and the decision to deliver are caller premises. A scope cancellation
can still change which branch runs. This result concerns the data offered to the host copy. -/
theorem delivered_once (tags : Operation → UInt32) (table : Table α σ UInt64)
    (w : table.Wf) (reading : Reading tags table)
    (r : Request α σ UInt64) (mem : r ∈ table.requests)
    (s : NativeRuntime) (d : Completions) (xs : List Ticket)
    (t : Ticket) (rest : List Ticket) (k j : Nat) (want offset : UInt64)
    (fifo : xs ++ arrived s d = t :: rest) (h : Tracked s xs)
    (owner : t.item.task = r.task.owner) (unmarked : t.requested = false)
    (room : s.ready.size + d.items.size < 2^64)
    (small : s.inbox.size + d.data.size < 2^64) :
    ∃ next out reduced,
      pollResult s d 0 (queueFuel d.items.size + k) = some (some t.event, next) ∧
      Tracked next rest ∧ t.event.task = r.task.owner ∧ t.event.cancelled = false ∧
      r.task.pending = some (tags .readOp) ∧
      «read_payload$fuel» (m := Option) (readFuel t.event.len.toNat + j)
        next.inbox t.event want offset = some out ∧
      out = fromBatch t.batch t.item want offset ∧
      issue tags table (.terminal r.id (report out)) =
        ([.put r.task ((result t want offset).ready r.resources)], reduced) ∧
      reduced.Wf ∧ Reading tags reduced ∧
      (∀ q ∈ table.requests, q.id ≠ r.id → q ∈ reduced.requests) ∧
      ∀ repeatResult, issue tags reduced (.terminal r.id repeatResult) = ([], reduced) := by
  obtain ⟨next, run, waiting, stored, same⟩ := poll_success s d xs t rest k fifo h room
  obtain ⟨key, _, flag⟩ := event_key t
  obtain ⟨reduced, first, valid, reads, others, once⟩ :=
    matched_request tags table w reading r mem (result t want offset)
  have n : next.inbox.size < 2^64 := by simpa [same] using small
  refine ⟨next, _, reduced, run, waiting, key.trans owner, flag.trans unmarked,
    reading r mem, ticket_payload t _ want offset j stored n, rfl, ?_, valid, reads, others, once⟩
  rw [report_exact]
  exact first

end Vesper.QueueCorrespondence.Batches
