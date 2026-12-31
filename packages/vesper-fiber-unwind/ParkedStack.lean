/-! Read both parked stacks. Interpret the scheduler's word transfers,
its byte serialization, and the outcome of the fiber's native copy. -/

namespace VesperProofs.EvidenceUnwind.Reader.Park

set_option autoImplicit false

open Vesper.HandlerEvidence FiberUnwind.Vesper

/-! Address pairs recorded from the word loop in capture_on_park. A disabled
capture makes no writes. These declarations concern an enabled capture. -/

def capacity : UInt64 := 262144

def count (sp top : UInt64) : Nat :=
  min (top.toNat - sp.toNat) capacity.toNat / wordSize

def pairAt (buffer sp : UInt64) (i : Nat) : WordCopy :=
  let off := UInt64.ofNat i * 8
  ⟨buffer + off, sp + off⟩

def schedule (buffer sp : UInt64) : Nat → Array WordCopy
  | 0 => #[]
  | n+1 => (schedule buffer sp n).push (pairAt buffer sp n)

def plan (buffer sp : UInt64) (words : Nat) : Capture :=
  ⟨schedule buffer sp words, sp, UInt64.ofNat (words * wordSize)⟩

theorem schedule_size (buffer sp : UInt64) (n : Nat) :
    (schedule buffer sp n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [schedule, Array.size_push, ih]

theorem schedule_get (buffer sp : UInt64) (n i : Nat) (inside : i < n) :
    (schedule buffer sp n)[i]? = some (pairAt buffer sp i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [schedule]
    by_cases last : i = n
    · subst i
      have before := schedule_size buffer sp n
      rw [Array.getElem?_eq_getElem (by rw [Array.size_push, before]; omega),
        Array.getElem_push]
      simp [before]
    · have ok : i < (schedule buffer sp n).size := by rw [schedule_size]; omega
      rw [Array.getElem?_push_lt ok, ← Array.getElem?_eq_getElem ok]
      exact ih (by omega)

-- Test, record and increment, followed by a final test and return.
def planLoop (n : Nat) : Nat := 3 * n + 2

private theorem addresses (buffer sp length : UInt64)
    (i remaining : Nat) (span : i + remaining = length.toNat / wordSize) (extra : Nat) :
    «$block_capture_plan_7$fuel» (m := Option) (extra + planLoop remaining)
      (UInt64.ofNat i) (length / 8) (schedule buffer sp i) length buffer sp =
        some (plan buffer sp (length.toNat / wordSize)) := by
  have width : (length / 8).toNat = length.toNat / wordSize := by
    rw [UInt64.toNat_div]
    rfl
  induction remaining generalizing i with
  | zero =>
    have eq : i = (length / 8).toNat := by omega
    rw [eq, UInt64.ofNat_toNat]
    simp only [planLoop, Nat.mul_zero, Nat.zero_add, «$block_capture_plan_7$fuel»,
      decide_eq_false (UInt64.lt_irrefl _), Bool.false_eq_true, ite_false,
      «$block_capture_plan_9$fuel»]
    rw [plan, ← width, UInt64.ofNat_mul, UInt64.ofNat_toNat]
    rfl
  | succ n ih =>
    have more : UInt64.ofNat i < length / 8 := by
      have := (length / 8).toNat_lt
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega)]
      omega
    have fuel : extra + planLoop (n+1) = extra + planLoop n + 3 := by
      unfold planLoop
      omega
    rw [fuel]
    simp only [«$block_capture_plan_7$fuel», decide_eq_true more, ite_true,
      «$block_capture_plan_8$fuel», «$block_capture_plan_10$fuel»]
    have next := ih (i+1) (by omega)
    rw [UInt64.ofNat_add, schedule] at next
    exact next

-- The longer entry path compares the extent against the capture limit.
def captureFuel (sp top : UInt64) : Nat := planLoop (count sp top) + 6

theorem capture_addresses (buffer sp top : UInt64) (extra : Nat) :
    «capture_plan$fuel» (m := Option) (extra + captureFuel sp top) buffer sp top =
      some (plan buffer sp (count sp top)) := by
  rw [captureFuel, ← Nat.add_assoc]
  by_cases higher : top > sp
  · have length := UInt64.toNat_sub_of_le top sp (UInt64.le_of_lt higher)
    simp only [«capture_plan$fuel», «$block_capture_plan_0$fuel»,
      decide_eq_true higher, ite_true, «$block_capture_plan_1$fuel»]
    by_cases clipped : top - sp > capacity
    · have n : count sp top = capacity.toNat / wordSize := by
        unfold count
        have h := UInt64.lt_iff_toNat_lt.mp clipped
        rw [Nat.min_eq_right (by omega)]
      rw [n]
      simp only [capacity] at clipped
      simp only [decide_eq_true clipped, ite_true, «$block_capture_plan_4$fuel»,
        «$block_capture_plan_6$fuel», «$block_capture_plan_3$fuel»]
      exact addresses buffer sp capacity 0 _ (Nat.zero_add _) extra
    · have n : count sp top = (top - sp).toNat / wordSize := by
        unfold count
        have h : (top-sp).toNat ≤ capacity.toNat := by
          exact Nat.le_of_not_lt fun e => clipped (UInt64.lt_iff_toNat_lt.mpr e)
        rw [Nat.min_eq_left (by omega), length]
      rw [n]
      simp only [capacity] at clipped
      simp only [decide_eq_false clipped, Bool.false_eq_true, ite_false, «$block_capture_plan_5$fuel»,
        «$block_capture_plan_6$fuel», «$block_capture_plan_3$fuel»]
      exact addresses buffer sp (top - sp) 0 _ (Nat.zero_add _) extra
  · have empty : count sp top = 0 := by
      have h : top.toNat ≤ sp.toNat := by
        exact Nat.le_of_not_lt fun e => higher (UInt64.lt_iff_toNat_lt.mpr e)
      simp [count, Nat.sub_eq_zero_of_le h]
    rw [empty]
    simp only [«capture_plan$fuel», «$block_capture_plan_0$fuel», decide_eq_false higher,
      Bool.false_eq_true, ite_false]
    rfl

/-! A successful word load and store update a word-addressed view of the
bytes. Only disjoint outside words are promised unchanged. The source and the
scheduler's capture buffer are separate live regions. -/

abbrev Memory := Nat → UInt64

def transfer (m : Memory) (w : WordCopy) : Memory :=
  fun p => if p = w.dest.toNat then m w.src.toNat else m p

def applyPlan (p : Capture) (m : Memory) : Memory :=
  p.writes.foldl transfer m

structure Separate (buffer sp : UInt64) (n : Nat) : Prop where
  fresh : buffer ≠ 0
  buffer_end : buffer.toNat + n * wordSize ≤ 2^64
  source_end : sp.toNat + n * wordSize ≤ 2^64
  disjoint : buffer.toNat + n * wordSize ≤ sp.toNat ∨ sp.toNat + n * wordSize ≤ buffer.toNat

private theorem offset (base : UInt64) (i : Nat)
    (room : base.toNat + i * wordSize < 2^64) :
    (base + UInt64.ofNat i * 8).toNat = base.toNat + i * wordSize := by
  have scale : UInt64.ofNat i * 8 = UInt64.ofNat (i * wordSize) := by
    rw [UInt64.ofNat_mul]
    rfl
  rw [scale, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show i * wordSize < 2^64 by omega),
    Nat.mod_eq_of_lt room]

/-- In schedule order, each load still observes the original stack and
each completed destination word retains exactly the corresponding value. -/
theorem copy_exact (buffer sp : UInt64) (mem : Memory) (n : Nat)
    (safe : Separate buffer sp n) :
    (∀ p : Nat, p + wordSize ≤ buffer.toNat ∨ buffer.toNat + n * wordSize ≤ p →
      applyPlan (plan buffer sp n) mem p = mem p) ∧
    (∀ i : Nat, i < n →
      applyPlan (plan buffer sp n) mem (buffer.toNat + i * wordSize) =
        mem (sp.toNat + i * wordSize)) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl, ?_⟩
    intro i h
    omega
  | succ n ih =>
    rcases safe with ⟨fresh, dst, src, apart⟩
    have before : Separate buffer sp n := by
      refine ⟨fresh, ?_, ?_, ?_⟩ <;> unfold wordSize at * <;> omega
    obtain ⟨untouched, copied⟩ := ih before
    have old : applyPlan (plan buffer sp n) mem (sp.toNat + n * wordSize) =
        mem (sp.toNat + n * wordSize) := by
      apply untouched
      unfold wordSize at *
      omega
    have dest := offset buffer n (by unfold wordSize at *; omega)
    have source := offset sp n (by unfold wordSize at *; omega)
    have step (p : Nat) : applyPlan (plan buffer sp (n+1)) mem p =
        if p = buffer.toNat + n * wordSize then mem (sp.toNat + n * wordSize)
        else applyPlan (plan buffer sp n) mem p := by
      unfold applyPlan plan at old ⊢
      simp only [schedule, Array.foldl_push, transfer, pairAt, dest, source]
      rw [old]
    constructor
    · intro p outside
      rw [step, ite_eq_right (by unfold wordSize at *; omega)]
      apply untouched
      unfold wordSize at *
      omega
    · intro i inside
      rw [step]
      by_cases last : i = n
      · subst i
        exact ite_eq_left rfl
      · rw [ite_eq_right (by unfold wordSize at *; omega)]
        exact copied i (by omega)

theorem extent (buffer sp length : UInt64) :
    captured_extent buffer sp length =
      if buffer = 0 ∨ length = 0 then (0, 0) else (sp, length) := by
  by_cases off : buffer = 0 <;> by_cases empty : length = 0 <;>
    simp [captured_extent, off, empty]

/-- The reader rejects a disabled buffer, an offset at or past the end,
or a short last word. A partial final word cannot stand in for a register. -/
theorem address (buffer length off : UInt64) :
    captured_address buffer length off =
      if buffer ≠ 0 ∧ off.toNat + wordSize ≤ length.toNat
      then some (buffer + off) else none := by
  by_cases empty : buffer = 0
  · simp [captured_address, empty]
  by_cases beyond : off ≥ length
  · have bound := UInt64.le_iff_toNat_le.mp beyond
    have missing : ¬ off.toNat + wordSize ≤ length.toNat := by unfold wordSize; omega
    simp [captured_address, empty, beyond, missing]
  · have fits : off.toNat < length.toNat := Nat.lt_of_not_le fun h => beyond (UInt64.le_iff_toNat_le.mpr h)
    have diff := UInt64.toNat_sub_of_le length off
      (UInt64.le_iff_toNat_le.mpr (by omega))
    have short : length - off < 8 ↔ ¬ off.toNat + wordSize ≤ length.toNat := by
      rw [UInt64.lt_iff_toNat_lt, diff]
      change length.toNat - off.toNat < 8 ↔ ¬ off.toNat + 8 ≤ length.toNat
      omega
    by_cases room : off.toNat + wordSize ≤ length.toNat <;>
      simp [captured_address, empty, beyond, short, room]

/-! Each copied word is serialized from its low byte upward. The unwinder's
reader adds the high byte last. Both operations use the same radix. -/

def lowByte (w : UInt64) : UInt8 :=
  UInt8.ofInt (Int.ofNat (w % 256).toNat)

def pack : Nat → Array UInt8 → UInt64 → Array UInt8
  | 0, a, _ => a
  | n+1, a, w => pack n (a.push (lowByte w)) (w / 256)

theorem pack_size (n : Nat) (a : Array UInt8) (w : UInt64) :
    (pack n a w).size = a.size + n := by
  induction n generalizing a w with
  | zero => rfl
  | succ n ih =>
    rw [pack, ih, Array.size_push]
    omega

private theorem prefix_byte (a : Array UInt8) (b : UInt8) (atByte n : Nat)
    (bound : atByte + n ≤ a.size) (long : atByte + n ≤ (a.push b).size) :
    littleEndian (a.push b) atByte n long = littleEndian a atByte n bound := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [littleEndian, littleEndian, ih (by omega), Array.getElem_push_lt (by omega)]

private theorem pack_prefix (a : Array UInt8) (w : UInt64) (m atByte n : Nat)
    (bound : atByte + n ≤ a.size) (long : atByte + n ≤ (pack m a w).size) :
    littleEndian (pack m a w) atByte n long = littleEndian a atByte n bound := by
  induction m generalizing a w with
  | zero => rfl
  | succ m ih =>
    apply Eq.trans (ih (a.push (lowByte w)) (w / 256) (by simp; omega) long)
    exact prefix_byte _ _ _ _ _ _

private theorem first_byte (a : Array UInt8) (start count : Nat)
    (bound : start + (count + 1) ≤ a.size) :
    littleEndian a start (count+1) bound =
      (a[start]'(by omega)).toNat + byteRadix *
        littleEndian a (start + 1) count (by omega) := by
  induction count with
  | zero => simp [littleEndian]
  | succ n ih =>
    rw [littleEndian, ih (by omega), littleEndian, Nat.pow_succ,
      Nat.mul_add]
    have eq : start + (n+1) = start + 1 + n := by omega
    simp only [eq]
    ac_rfl

private theorem low_value (w : UInt64) :
    (lowByte w).toNat = w.toNat % byteRadix := by
  simp [lowByte, UInt8.ofInt, byteRadix, UInt8.size]
  exact Nat.mod_mod _ _

/-- A full encoding recovers the original word, including its highest bit. -/
theorem unpack (a : Array UInt8) (w : UInt64) (n : Nat)
    (fits : w.toNat < byteRadix ^ n) (inside : a.size + n ≤ (pack n a w).size) :
    littleEndian (pack n a w) a.size n inside = w.toNat := by
  induction n generalizing a w with
  | zero =>
    simp only [Nat.pow_zero] at fits
    rw [littleEndian]
    omega
  | succ n ih =>
    have next : (w / 256).toNat < byteRadix ^ n := by
      rw [UInt64.toNat_div, Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at fits
      exact fits
    rw [first_byte]
    have p : a.size + 1 ≤ (a.push (lowByte w)).size := by simp
    have one := pack_prefix (a.push (lowByte w)) (w / 256) n a.size 1 p
      (by rw [pack_size, Array.size_push]; omega)
    simp only [littleEndian, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero,
      Array.getElem_push_eq] at one
    have tail := ih (a.push (lowByte w)) (w / 256) next (by simp only [pack_size, Nat.le_refl])
    simp only [Array.size_push] at tail
    simp only [pack, one, low_value, tail, UInt64.toNat_div]
    exact Nat.mod_add_div w.toNat byteRadix

/-- What the reader can rely on about a prefix of the copy. -/
def Encoded (mem : Nat → UInt64) (sp : Nat) (a : Array UInt8) : Prop :=
  ∀ off : Nat, off % wordSize = 0 → ∀ fit : off + wordSize ≤ a.size,
    littleEndian a off wordSize fit = (mem (sp + off)).toNat

theorem append_word (mem : Nat → UInt64) (sp : Nat) (a : Array UInt8)
    (whole : a.size % wordSize = 0) (before : Encoded mem sp a) :
    Encoded mem sp (pack wordSize a (mem (sp + a.size))) := by
  intro off aligned fit
  have room := fit
  rw [pack_size] at room
  by_cases old : off + wordSize ≤ a.size
  · exact (pack_prefix _ _ _ _ _ old fit).trans (before _ aligned old)
  · have atEnd : off = a.size := by
      unfold wordSize at *
      omega
    subst off
    exact unpack _ _ _ (UInt64.toNat_lt _) fit

/-! The scheduler-stack interface supplies the extent once and one word at
each requested offset. The bytes themselves are built by scheduler_stack. -/

def Words (mem : Nat → UInt64) (f : Fibers) : Prop :=
  ∀ i : Nat, i < f.length.toNat / wordSize →
    f.words[i]? = some (mem (f.sp.toNat + i * wordSize))

private theorem at_index (i : Nat) (f : Fibers) (handle : UInt64)
    (mem : Nat → UInt64) (available : Words mem f)
    (inside : i < f.length.toNat / wordSize) :
    fiber_scheduler_word f handle (UInt64.ofNat i * 8) = mem (f.sp.toNat + i * wordSize) := by
  have cap := f.length.toNat_lt
  have bound := inside
  unfold wordSize at bound
  have index : (UInt64.ofNat i * 8 / 8).toNat = i := by
    rw [UInt64.toNat_div, UInt64.toNat_mul,
      UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega)]
    change (i * 8 % 2^64) / 8 = i
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  change «Option::unwrap_or» f.words[(UInt64.ofNat i * 8 / 8).toNat]? 0 = _
  rw [index, available i inside]
  rfl

-- Three blocks per byte and a final failed bound test.
def byteLoop : Nat := 3 * wordSize + 1

private theorem emit_word (f : Fibers) (handle i bound w : UInt64)
    (a : Array UInt8) (extra : Nat) :
    «$block_scheduler_stack_8$fuel» (m := Option) (extra + byteLoop) i bound 0 8
      a w f.sp f.length f handle =
    «$block_scheduler_stack_10$fuel» (m := Option) extra i bound
      (pack wordSize a w) f.sp f.length f handle := by
  rfl

-- Two blocks to read, two to advance. The last test and return use two.
def saveLoop (n : Nat) : Nat := (byteLoop + 4) * n + 2

private theorem serialize (f : Fibers) (handle : UInt64) (mem : Nat → UInt64)
    (available : Words mem f) (whole : f.length.toNat % wordSize = 0)
    (a : Array UInt8) (i remaining : Nat) (span : i + remaining = f.length.toNat / wordSize)
    (size : a.size = i * wordSize) (stored : Encoded mem f.sp.toNat a) (extra : Nat) :
    ∃ bytes, «$block_scheduler_stack_5$fuel» (m := Option) (extra + saveLoop remaining)
        (UInt64.ofNat i) (f.length / 8) a f.sp f.length f handle =
          some (some (Stack.mk f.sp (f.sp + f.length) bytes)) ∧
      bytes.size = f.length.toNat ∧ Encoded mem f.sp.toNat bytes := by
  have count : (f.length / 8).toNat = f.length.toNat / wordSize := by
    rw [UInt64.toNat_div]
    rfl
  induction remaining generalizing a i with
  | zero =>
    have index : UInt64.ofNat i = f.length / 8 := by
      rw [show i = (f.length / 8).toNat by omega, UInt64.ofNat_toNat]
    refine ⟨a, ?_, by unfold wordSize at *; omega, stored⟩
    simp only [saveLoop, Nat.mul_zero, Nat.zero_add, index, «$block_scheduler_stack_5$fuel»,
      decide_eq_false (UInt64.lt_irrefl _), Bool.false_eq_true, ite_false,
      «$block_scheduler_stack_7$fuel»]
    have done : stack_new f.sp (f.sp + f.length) a = Stack.mk f.sp (f.sp + f.length) a := by
      simp [stack_new]
    rw [done]
    rfl
  | succ n ih =>
    have inside : i < f.length.toNat / wordSize := by omega
    have more : UInt64.ofNat i < f.length / 8 := by
      have := (f.length / 8).toNat_lt
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega)]
      omega
    have fuel : extra + saveLoop (n+1) = extra + saveLoop n + 2 + byteLoop + 2 := by
      unfold saveLoop byteLoop wordSize
      omega
    have got := at_index i f handle mem available inside
    rw [← size] at got
    have extended := append_word mem f.sp.toNat a (by rw [size, Nat.mul_mod_left]) stored
    have sz : (pack wordSize a (mem (f.sp.toNat + a.size))).size = (i+1) * wordSize := by
      rw [pack_size, size, Nat.succ_mul]
    rw [fuel]
    simp only [«$block_scheduler_stack_5$fuel», decide_eq_true more, ite_true,
      «$block_scheduler_stack_6$fuel», got]
    rw [emit_word, «$block_scheduler_stack_10$fuel»]
    simp only [«$block_scheduler_stack_12$fuel»]
    have next := ih _ (i+1) (by omega) sz extended
    rw [UInt64.ofNat_add] at next
    exact next

-- The entry, extent, nonempty branch and construction of the byte array.
def schedulerFuel (length : UInt64) : Nat := saveLoop (length.toNat / wordSize) + 4

theorem empty_stack (f : Fibers) (handle : UInt64) (zero : f.length = 0) (extra : Nat) :
    «scheduler_stack$fuel» (m := Option) (extra + schedulerFuel f.length) f handle =
      some none := by
  cases f
  simp only at zero
  subst_vars
  rfl

theorem scheduler_copy (t : TargetABI) (f : Fibers) (handle : UInt64) (mem : Nat → UInt64)
    (available : Words mem f) (whole : f.length.toNat % wordSize = 0)
    (nonempty : f.length ≠ 0) (range : f.sp.toNat + f.length.toNat < 2^64)
    (aligned : f.sp.toNat % wordSize = 0)
    (space : (switch_frame_bytes (tag t)).toNat ≤ f.length.toNat) (extra : Nat) :
    ∃ s, «scheduler_stack$fuel» (m := Option) (extra + schedulerFuel f.length) f handle =
      some (some s) ∧ s.saved_sp = f.sp ∧ s.top.toNat = f.sp.toNat + f.length.toNat ∧
      Copied t s mem := by
  have empty : Encoded mem f.sp.toNat #[] := by
    intro off _ fit
    simp [wordSize] at fit
  obtain ⟨a, loop, size, stored⟩ := serialize f handle mem available whole #[] 0 _
    (Nat.zero_add _) (by simp) empty extra
  have top : (f.sp + f.length).toNat = f.sp.toNat + f.length.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt range]
  refine ⟨⟨f.sp, f.sp + f.length, a⟩, ?_, rfl, top,
    ⟨?_, aligned, ?_, stored⟩⟩
  · rw [schedulerFuel, ← Nat.add_assoc]
    simp only [«scheduler_stack$fuel», «$block_scheduler_stack_0$fuel»,
      fiber_scheduler_extent, «$block_fiber_scheduler_extent_0», Id.run, pure,
      beq_iff_eq, nonempty, ↓reduceIte, «$block_scheduler_stack_2$fuel»,
      «$block_scheduler_stack_3$fuel»]
    exact loop
  · exact (congrArg (f.sp.toNat + ·) size).trans top.symm
  · exact size.symm ▸ space

/-- The last incomplete word is omitted even when the advertised stack
is smaller than the buffer. A reversed or empty extent has zero words. -/
theorem capture_bound (sp top : UInt64) :
    count sp top * wordSize ≤ capacity.toNat ∧
    count sp top * wordSize ≤ top.toNat - sp.toNat ∧
    min (top.toNat - sp.toNat) capacity.toNat < (count sp top + 1) * wordSize ∧
    sp.toNat + count sp top * wordSize < 2^64 := by
  have : sp.toNat < 2^64 := sp.toNat_lt
  have : top.toNat < 2^64 := top.toNat_lt
  unfold count wordSize
  omega

-- What the accessor returns for each of the complete words, after the
-- handle has resolved to the parked context.
def savedWords (buffer length : UInt64) (mem : Memory) : Array UInt64 :=
  Array.ofFn fun i : Fin (length.toNat / wordSize) =>
    match captured_address buffer length (UInt64.ofNat (i.val * wordSize)) with
    | some addr => mem addr.toNat
    | none => 0

def snapshot (buffer : UInt64) (p : Capture) (mem : Memory) : Fibers :=
  let ext := captured_extent buffer p.sp p.length
  ⟨ext.1, ext.2, savedWords buffer p.length (applyPlan p mem)⟩

theorem no_snapshot (buffer : UInt64) (p : Capture) (mem : Memory) (handle : UInt64)
    (absent : buffer = 0 ∨ p.length = 0) (extra : Nat) :
    let f := snapshot buffer p mem
    «scheduler_stack$fuel» (m := Option) (extra + schedulerFuel f.length) f handle =
      some none := by
  apply empty_stack
  simp [snapshot, extent, absent]

private theorem saved_at (buffer length : UInt64) (mem : Memory)
    (enabled : buffer ≠ 0) (fits : buffer.toNat + length.toNat ≤ 2^64)
    (i : Nat) (inside : i < length.toNat / wordSize) :
    (savedWords buffer length mem)[i]? = some (mem (buffer.toNat + i * wordSize)) := by
  have room : i * wordSize + wordSize ≤ length.toNat := by
    unfold wordSize at *
    omega
  have index : (UInt64.ofNat (i * wordSize)).toNat = i * wordSize :=
    UInt64.toNat_ofNat_of_lt' (show i * wordSize < 2^64 by unfold wordSize at *; omega)
  have addr : (buffer + UInt64.ofNat (i * wordSize)).toNat = buffer.toNat + i * wordSize := by
    rw [UInt64.toNat_add, index, Nat.mod_eq_of_lt (by unfold wordSize at *; omega)]
  unfold savedWords
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact inside), Array.getElem_ofFn]
  simp only [address, enabled, ne_eq, not_false_eq_true, true_and, index, room, ite_true, addr]

theorem observed_words (buffer sp : UInt64) (mem : Memory) (n : Nat)
    (safe : Separate buffer sp n) (nonempty : n ≠ 0) :
    let f := snapshot buffer (plan buffer sp n) mem
    f.sp = sp ∧ f.length.toNat = n * wordSize ∧ Words mem f := by
  let p := plan buffer sp n
  have len : p.length.toNat = n * wordSize := by
    have b := safe.buffer_end
    have nz : buffer.toNat ≠ 0 := fun h => safe.fresh (UInt64.toNat_inj.mp h)
    exact UInt64.toNat_ofNat_of_lt' (show n * wordSize < 2^64 by omega)
  have present : p.length ≠ 0 := by
    intro h
    rw [h] at len
    change 0 = n * 8 at len
    omega
  have accepted : captured_extent buffer p.sp p.length = (sp, p.length) := by
    rw [extent, ite_eq_right (not_or_intro safe.fresh present)]
    rfl
  let f := snapshot buffer p mem
  have base : f.sp = sp := by simp only [f, snapshot, accepted]
  have length : f.length.toNat = n * wordSize := by simp only [f, snapshot, accepted, len]
  refine ⟨base, length, ?_⟩
  intro i hi
  change i < f.length.toNat / wordSize at hi
  rw [length] at hi
  have inside : i < n := by unfold wordSize at *; omega
  change (savedWords buffer p.length (applyPlan p mem))[i]? =
    some (mem (f.sp.toNat + i * wordSize))
  rw [saved_at buffer p.length _ safe.fresh (by rw [len]; exact safe.buffer_end) i
    (by rw [len]; exact hi), base]
  exact congrArg some ((copy_exact buffer sp mem n safe).2 i inside)

/-- The two emitted loops and the stack reader recover the switch view
for the whole-word prefix actually published at park. The admissible
spill range ends at that prefix, even if the real stack continues. -/
theorem captured_view (t : TargetABI) (buffer sp top handle : UInt64)
    (mem : Memory) (cell : Nat) (safe : Separate buffer sp (count sp top))
    (aligned : sp.toNat % wordSize = 0)
    (frame : (switch_frame_bytes (tag t)).toNat ≤ count sp top * wordSize)
    (extra : Nat) :
    ∃ p s, «capture_plan$fuel» (m := Option) (extra + captureFuel sp top) buffer sp top =
      some p ∧
      let f := snapshot buffer p mem
      «scheduler_stack$fuel» (m := Option) (extra + schedulerFuel f.length) f handle =
        some (some s) ∧ s.saved_sp = sp ∧ s.top.toNat = sp.toNat + count sp top * wordSize ∧
        Copied t s mem ∧ fromStack t s cell =
          readback t mem sp.toNat (sp.toNat + count sp top * wordSize) cell := by
  have positive : 0 < (switch_frame_bytes (tag t)).toNat := by cases t <;> decide +kernel
  have nonempty : count sp top ≠ 0 := by
    intro h
    rw [h, Nat.zero_mul] at frame
    omega
  let p := plan buffer sp (count sp top)
  let f := snapshot buffer p mem
  obtain ⟨base, length, words⟩ := observed_words buffer sp mem (count sp top) safe nonempty
  change f.sp = sp at base
  change f.length.toNat = count sp top * wordSize at length
  have live : f.length ≠ 0 := by
    intro h
    rw [h] at length
    change 0 = count sp top * wordSize at length
    omega
  have whole : f.length.toNat % wordSize = 0 := by rw [length, Nat.mul_mod_left]
  have range : f.sp.toNat + f.length.toNat < 2^64 := by
    rw [length, base]
    exact (capture_bound sp top).2.2.2
  obtain ⟨s, saved, start, stop, copy⟩ := scheduler_copy t f handle mem words whole live range
    (by rw [base]; exact aligned) (by rw [length]; exact frame) extra
  rw [base] at start
  rw [base, length] at stop
  refine ⟨p, s, capture_addresses buffer sp top extra, saved, start, stop, copy, ?_⟩
  rw [copied_view _ _ _ _ copy, start, stop]
/-! The fiber's own stack uses a single native byte copy. The phase and
range checks precede allocation. On Windows the status and returned count
are observed independently. -/

def parkedPhase : UInt64 := 2

def ValidRange (base size sp : UInt64) : Prop :=
  sp ≠ 0 ∧ base.toNat ≤ sp.toNat ∧ sp.toNat < base.toNat + size.toNat ∧
    base.toNat + size.toNat < 2^64

local instance (base size sp : UInt64) : Decidable (ValidRange base size sp) := by
  unfold ValidRange
  infer_instance

theorem saved_bounds (base size sp : UInt64) :
    saved_extent base size sp =
      if ValidRange base size sp then (sp, base + size - sp) else (0, 0) := by
  have valid : ValidRange base size sp ↔ sp ≠ 0 ∧ base ≤ sp ∧ sp < base + size := by
    unfold ValidRange
    by_cases z : sp = 0
    · simp [z]
    simp only [z, ne_eq, not_false_eq_true, true_and, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    have := base.toNat_lt
    have := size.toNat_lt
    omega
  simp only [valid]
  by_cases h : sp = 0
  · simp [saved_extent, h]
  by_cases b : sp < base
  · simp [saved_extent, h, b, UInt64.not_le.mpr b]
  have baseLe := UInt64.not_lt.mp b
  by_cases small : base + size ≤ sp
  · simp [saved_extent, h, b, baseLe, small, UInt64.not_lt.mpr small]
  simp [saved_extent, h, b, baseLe, small, UInt64.not_le.mp small]

theorem parked_range (phase base size sp : UInt64) :
    parked_extent phase base size sp =
      if phase = parkedPhase ∧ ValidRange base size sp then
        (sp, base + size - sp)
      else (0, 0) := by
  by_cases p : phase = parkedPhase
  · simp [parked_extent, p, parkedPhase, saved_bounds]
  · simp [parkedPhase] at p
    simp [parked_extent, p, parkedPhase]

theorem read_count (status : Int32) (copied requested : UInt64) :
    read_complete status copied requested = true ↔ status ≠ 0 ∧ copied = requested := by
  by_cases ok : status = 0 <;> simp [read_complete, ok]

theorem copy_status_ok (length capacity : UInt64) (complete : Bool) :
    copy_status length capacity complete = 0 ↔
      length ≠ 0 ∧ capacity = length ∧ complete = true := by
  by_cases empty : length = 0
  · simp [copy_status, empty]
  by_cases eq : capacity = length <;> cases complete <;> simp [copy_status, empty, eq]

theorem saved_length (base size sp : UInt64) (ok : ValidRange base size sp) :
    let length := base + size - sp
    length ≠ 0 ∧ sp.toNat + length.toNat = base.toNat + size.toNat := by
  obtain ⟨_, _, above, fits⟩ := ok
  have top : (base + size).toNat = base.toNat + size.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have ge : sp ≤ base + size := by rw [UInt64.le_iff_toNat_le, top]; omega
  have bytes := UInt64.toNat_sub_of_le (base + size) sp ge
  rw [top] at bytes
  constructor
  · intro empty
    rw [empty] at bytes
    change 0 = _ at bytes
    omega
  · rw [bytes]
    omega

theorem copy_allowed (phase base size sp requested : UInt64) (complete : Bool) :
    copy_status (parked_extent phase base size sp).2 requested complete = 0 ↔
      phase = parkedPhase ∧ ValidRange base size sp ∧
      sp.toNat + requested.toNat = base.toNat + size.toNat ∧ complete = true := by
  rw [copy_status_ok, parked_range]
  by_cases p : phase = parkedPhase
  · by_cases ok : ValidRange base size sp
    · obtain ⟨nonempty, endEq⟩ := saved_length base size sp ok
      have same : requested = base + size - sp ↔
          sp.toNat + requested.toNat = base.toNat + size.toNat := by
        rw [← endEq, Nat.add_right_inj]
        exact UInt64.toNat_inj.symm
      simp [p, ok, nonempty, same]
    simp [p, ok]
  simp [p]

theorem windows_copy (phase base size sp requested copied : UInt64) (status : Int32) :
    copy_status (parked_extent phase base size sp).2 requested
        (read_complete status copied requested) = 0 ↔
      phase = parkedPhase ∧ ValidRange base size sp ∧
      sp.toNat + requested.toNat = base.toNat + size.toNat ∧
      status ≠ 0 ∧ copied = requested := by
  rw [copy_allowed, read_count]

-- Each byte uses a loop test, a push and an increment. At the end we
-- need one last test, a result check and up to two blocks to return.
def fillLoop (n : Nat) : Nat := 3 * n + 4

private theorem allocate (sp length : UInt64) (complete : Bool) (copied : Array UInt8)
    (nonempty : length ≠ 0) (i : Nat) (a : Array UInt8) (n : Nat)
    (remaining : i + n = length.toNat) (used : a.size = i) (extra : Nat) :
    «$block_fiber_stack_5$fuel» (m := Option) (extra + fillLoop n)
      (UInt64.ofNat i) length a complete copied length sp =
      some (if complete then some (stack_new sp (sp + length) copied) else none) := by
  induction n generalizing i a with
  | zero =>
    have last : i = length.toNat := by omega
    have cap : a.size.toUInt64 = length := by
      rw [used, last]
      exact UInt64.ofNat_toNat
    rw [last, UInt64.ofNat_toNat]
    simp only [fillLoop, Nat.mul_zero, Nat.zero_add, «$block_fiber_stack_5$fuel»,
      decide_eq_false (UInt64.lt_irrefl _), Bool.false_eq_true, ite_false,
      «$block_fiber_stack_7$fuel», cap]
    cases complete <;> simp [copy_status, nonempty, «$block_fiber_stack_9$fuel»,
      «$block_fiber_stack_10$fuel», «$block_fiber_stack_11$fuel»]
  | succ n ih =>
    have more : UInt64.ofNat i < length := by
      have := length.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega)]
      omega
    have fuel : extra + fillLoop (n+1) = extra + fillLoop n + 3 := by
      unfold fillLoop
      omega
    rw [fuel]
    simp only [«$block_fiber_stack_5$fuel», decide_eq_true more, ite_true,
      «$block_fiber_stack_6$fuel», «$block_fiber_stack_8$fuel»]
    have next := ih (i+1) (a.push 0) (by omega) (by simp [used])
    rw [UInt64.ofNat_add] at next
    exact next

def fiberFuel (length : UInt64) : Nat := fillLoop length.toNat + 4

theorem fiber_copy (sp length : UInt64) (complete : Bool) (copied : Array UInt8) (extra : Nat) :
    «fiber_stack$fuel» (m := Option) (extra + fiberFuel length) sp length complete copied =
      some (if length ≠ 0 ∧ complete = true then
        some (stack_new sp (sp + length) copied) else none) := by
  by_cases h : length = 0
  · subst length
    rfl
  rw [fiberFuel, ← Nat.add_assoc]
  simp only [«fiber_stack$fuel», «$block_fiber_stack_0$fuel», beq_iff_eq, h,
    ne_eq, not_false_eq_true, true_and, ↓reduceIte, «$block_fiber_stack_2$fuel»,
    «$block_fiber_stack_3$fuel»]
  exact allocate sp length complete copied h 0 #[] _ (Nat.zero_add _) rfl extra

noncomputable def readFiber (phase base size sp : UInt64) (complete : Bool)
    (copied : Array UInt8) (extra : Nat) : Option (Option Stack) :=
  let e := parked_extent phase base size sp
  «fiber_stack$fuel» (m := Option) (extra + fiberFuel e.2) e.1 e.2 complete copied

/-- The bytes from an incomplete transfer cannot become a stack, regardless
of how much of the destination the foreign operation actually changed. -/
theorem fiber_result (phase base size sp : UInt64) (complete : Bool)
    (copied : Array UInt8) (extra : Nat) :
    readFiber phase base size sp complete copied extra =
      some (if phase = parkedPhase ∧ ValidRange base size sp ∧ complete = true then
        some (stack_new sp (base + size) copied) else none) := by
  simp only [readFiber, fiber_copy, parked_range]
  by_cases parked : phase = parkedPhase
  · by_cases ok : ValidRange base size sp
    · have nonempty := (saved_length base size sp ok).1
      have stop : sp + (base + size - sp) = base + size := by
        rw [UInt64.add_comm sp, UInt64.sub_add_cancel]
      simp [parked, ok, nonempty, stop]
    simp [parked, ok]
  simp [parked]

theorem windows_failure (phase base size sp : UInt64) (status : Int32) (n : UInt64)
    (partialBytes : Array UInt8) (extra : Nat)
    (failed : status = 0 ∨ n ≠ (parked_extent phase base size sp).2) :
    readFiber phase base size sp
      (read_complete status n (parked_extent phase base size sp).2) partialBytes extra =
      some none := by
  rw [fiber_result]
  have missing : ¬(status ≠ 0 ∧ n = (parked_extent phase base size sp).2) := by
    rintro ⟨ok, exactCount⟩
    exact failed.elim ok (fun bad => bad exactCount)
  simp [read_count, missing]

/-- Interpret the original byte-addressed memory before a copy. -/
def valueAt (m : Nat → UInt8) (addr : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => valueAt m addr n + (m (addr+n)).toNat * byteRadix ^ n

def wordMemory (m : Nat → UInt8) (addr : Nat) : UInt64 :=
  UInt64.ofNat (valueAt m addr wordSize)

def ByteCopy (m : Nat → UInt8) (start : Nat) (a : Array UInt8) : Prop :=
  ∀ i, ∀ h : i < a.size, a[i]'h = m (start+i)

theorem copy_bytes (m : Nat → UInt8) (start : Nat) (a : Array UInt8)
    (same : ByteCopy m start a) (off n : Nat) (fits : off + n ≤ a.size) :
    littleEndian a off n fits = valueAt m (start + off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [littleEndian, ih (by omega), valueAt, same (off+n) (by omega), Nat.add_assoc]

theorem native_words (m : Nat → UInt8) (start : Nat) (a : Array UInt8)
    (same : ByteCopy m start a) : Encoded (wordMemory m) start a := by
  intro off _ fits
  have equal := copy_bytes m start a same off wordSize fits
  rw [wordMemory, ← equal, UInt64.toNat_ofNat_of_lt']
  exact littleEndian_bound a off wordSize fits

/-- The copy premise needed for a walk, derived from a successful read
of bytes in the precise saved range. No condition on the representation
of whole words in the output buffer is assumed. -/
theorem fiber_view (t : TargetABI) (phase base size sp : UInt64) (complete : Bool)
    (m : Nat → UInt8) (copied : Array UInt8) (cell extra : Nat)
    (ok : copy_status (parked_extent phase base size sp).2 copied.size.toUInt64 complete = 0)
    (small : copied.size < 2^64) (same : ByteCopy m sp.toNat copied)
    (aligned : sp.toNat % wordSize = 0)
    (space : (switch_frame_bytes (tag t)).toNat ≤ copied.size) :
    ∃ s, readFiber phase base size sp complete copied extra = some (some s) ∧
      s.saved_sp = sp ∧ s.top.toNat = base.toNat + size.toNat ∧
      Copied t s (wordMemory m) ∧ fromStack t s cell =
        readback t (wordMemory m) sp.toNat (base.toNat + size.toNat) cell := by
  obtain ⟨parked, valid, length, success⟩ := (copy_allowed _ _ _ _ _ _).mp ok
  have exactLen : copied.size.toUInt64.toNat = copied.size := UInt64.toNat_ofNat_of_lt' small
  rw [exactLen] at length
  have endEq : (base + size).toNat = base.toNat + size.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt valid.2.2.2]
  let s : Stack := ⟨sp, base + size, copied⟩
  have copy : Copied t s (wordMemory m) :=
    ⟨length.trans endEq.symm, aligned, space, native_words m sp.toNat copied same⟩
  refine ⟨s, ?_, rfl, endEq, copy, ?_⟩
  · simp [fiber_result, parked, valid, success, stack_new, s]
  · rw [copied_view _ _ _ _ copy]
    exact congrArg (fun top => readback t (wordMemory m) sp.toNat top cell) endEq


end VesperProofs.EvidenceUnwind.Reader.Park
