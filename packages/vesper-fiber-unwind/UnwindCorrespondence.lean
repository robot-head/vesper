import StateExports
import UnwindExtracted

/-!
The allocator names x86 registers by their encoding. The unwinder uses
DWARF columns and orders its slots by register class. Follow the actual
reader in both directions instead of assuming the two numberings agree.
-/
namespace VesperProofs.EvidenceUnwind.Reader

set_option autoImplicit false

open Vesper.HandlerEvidence
open FiberUnwind.Vesper hiding Row

-- Tags in packages/vesper-fiber-unwind/src/abi.ves.
def tag : TargetABI → UInt64
  | .sysvX64 => 1
  | .arm64 => 2
  | .winX64 => 3

-- The three x86 encodings and their DWARF columns that differ among the
-- callee-saved registers. RBX and R12–R15 have the same number in both.
def x86Rbp : Nat := 5
def x86Rsi : Nat := 6
def x86Rdi : Nat := 7
def dwarfRbp : UInt64 := 6
def dwarfRsi : UInt64 := 4
def dwarfRdi : UInt64 := 5

def column (t : TargetABI) (r : Nat) : UInt64 :=
  if t = .arm64 then UInt64.ofNat r
  else if r = x86Rbp then dwarfRbp
  else if r = x86Rsi then dwarfRsi
  else if r = x86Rdi then dwarfRdi
  else UInt64.ofNat r

-- Five fuelled blocks to reach and return the first match. Each mismatch
-- visits five more blocks before the next comparison.
def blocksPerSlot : Nat := 5

noncomputable def offset (t : TargetABI) (r : Nat) : Option Nat := do
  let abi := tag t
  let number := column t r
  let fuel := blocksPerSlot * (calleeSaved t).length
  let some slot ← «register_index$fuel» (m := Option) fuel abi number | none
  if slot < general_count abi && register_number abi slot == some number &&
      (register_bytes abi slot).toNat == wordSize then
    some (saved_offset abi slot).toNat
  else none

noncomputable def offsets (t : TargetABI) :=
  (calleeSaved t).mapM (offset t)

open FiberSwitchX86 in
theorem sysv_layout :
    offsets .sysvX64 = some [r15Offset, r14Offset, r13Offset, r12Offset, rbxOffset, rbpOffset] := by
  decide +kernel

theorem win_layout :
    offsets .winX64 = some (Win64.layout.map Win64.Transfer.offset) := by
  decide +kernel

theorem arm_layout :
    offsets .arm64 =
      some ((List.range Arm.registerCount).map fun i => i * FiberSwitch.wordBytes) := by
  decide +kernel

/-- On Windows the unwinder restores the caller's stack pointer below
the home area. A live spill starts above that area. -/
def liveFrom (t : TargetABI) : Nat :=
  (switch_frame_bytes (tag t)).toNat + (if t = .winX64 then Win64.homeBytes else 0)

def savedBytes : TargetABI → Nat
  | .arm64 => FiberSwitch.frameBytes
  | .sysvX64 => FiberSwitchX86.frameBytes
  | .winX64 => Win64.frameBytes

def returnAt : TargetABI → Nat
  | .arm64 => FiberSwitch.lrSlot * FiberSwitch.wordBytes
  | .sysvX64 => FiberSwitchX86.retOffset
  | .winX64 => Win64.retOffset

/-- Offsets of the word reads in `switch_cursor`: first the return
address, then the low word of each saved register and the high word
of each full-width vector. Offsets start at the published stack pointer,
so the Windows home area is outside the copy needed by these reads. -/
def frameWords (t : TargetABI) : List Nat :=
  let abi := tag t
  (return_offset abi).toNat ::
    (List.range (register_count abi).toNat).flatMap fun i =>
      let slot := UInt64.ofNat i
      let offset := (saved_offset abi slot).toNat
      if (register_bytes abi slot).toNat = wordSize + wordSize then
        [offset, offset + wordSize]
      else [offset]

def WordLayout (t : TargetABI) : Prop :=
  (∀ i ∈ List.range (register_count (tag t)).toNat,
    let width := (register_bytes (tag t) (UInt64.ofNat i)).toNat
    width = wordSize ∨ width = wordSize + wordSize) ∧
  (∀ offset ∈ frameWords t, offset % wordSize = 0 ∧
    offset + wordSize ≤ (switch_frame_bytes (tag t)).toNat) ∧
  (frameWords t).Pairwise fun x y => x + wordSize ≤ y ∨ y + wordSize ≤ x

private theorem layout (t : TargetABI) : WordLayout t := by
  cases t <;> unfold WordLayout <;> decide +kernel

/-- The nonempty, word-sized access checked by `stack_read`. Both
the address and the index in the copy use wrapping machine arithmetic. -/
def InCopy (saved top length : UInt64) (offset : Nat) : Prop :=
  let address := saved + UInt64.ofNat offset
  let bytes := UInt64.ofNat wordSize
  let start := address - saved
  address.toNat = saved.toNat + offset ∧ saved ≤ address ∧
  address ≤ address + bytes ∧ address + bytes ≤ top ∧
  start.toNat = offset ∧ (start + bytes).toNat = offset + wordSize ∧
  start + bytes ≤ length

private theorem no_wrap (base len : UInt64) (forward : base ≤ base + len) :
    base.toNat + len.toNat < 2^64 := by
  have left := base.toNat_lt
  have right := len.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at forward
  apply Nat.lt_of_not_ge
  intro large
  rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)] at forward
  omega

private theorem inside (saved top length bytes : UInt64)
    (forward : saved ≤ saved + bytes) (fits : saved + bytes ≤ top)
    (copied : bytes ≤ length) (offset : Nat) (bound : offset + wordSize ≤ bytes.toNat) :
    InCopy saved top length offset := by
  have total := no_wrap saved bytes forward
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt total] at fits
  rw [UInt64.le_iff_toNat_le] at copied
  have atOffset : (saved + UInt64.ofNat offset).toNat = saved.toNat + offset := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show offset < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have ge : saved ≤ saved + UInt64.ofNat offset := by
    rw [UInt64.le_iff_toNat_le, atOffset]
    omega
  have start : (saved + UInt64.ofNat offset - saved).toNat = offset := by
    rw [UInt64.toNat_sub_of_le _ _ ge, atOffset, Nat.add_sub_cancel_left]
  have size : (UInt64.ofNat wordSize).toNat = wordSize := by rfl
  have finish : (saved + UInt64.ofNat offset + UInt64.ofNat wordSize).toNat =
      saved.toNat + offset + wordSize := by
    rw [UInt64.toNat_add, atOffset, size, Nat.mod_eq_of_lt (by omega)]
  have stop : (saved + UInt64.ofNat offset - saved + UInt64.ofNat wordSize).toNat =
      offset + wordSize := by
    rw [UInt64.toNat_add, start, size, Nat.mod_eq_of_lt (by omega)]
  refine ⟨atOffset, ge, ?_, ?_, start, stop, ?_⟩
  · rw [UInt64.le_iff_toNat_le, atOffset, finish]
    omega
  · rw [UInt64.le_iff_toNat_le, finish]
    omega
  · rw [UInt64.le_iff_toNat_le, stop]
    omega

/-- These are the three guards at the start of the switch walk. -/
def Covered (t : TargetABI) : Prop :=
  ∀ saved top length : UInt64,
    let bytes := switch_frame_bytes (tag t)
    saved ≤ saved + bytes → bytes ≤ length → saved + bytes ≤ top →
      ∀ offset ∈ frameWords t, InCopy saved top length offset

private theorem covers (t : TargetABI) : Covered t := by
  intro saved top length bytes forward copied fits offset member
  exact inside saved top length bytes forward fits copied offset ((layout t).2.1 offset member).2

theorem header (t : TargetABI) :
    known_abi (tag t) = true ∧
    (general_count (tag t)).toNat = (calleeSaved t).length ∧
    liveFrom t = savedBytes t ∧
    (return_offset (tag t)).toNat = returnAt t ∧ WordLayout t ∧ Covered t := by
  refine ⟨?_, ?_, ?_, ?_, layout t, covers t⟩ <;> cases t <;> decide +kernel

-- The byte scale in stack_read multiplies by BYTE_RADIX at each iteration.
def byteRadix : Nat := UInt8.size

/-- The value of a complete little-endian byte range in the copy.
Membership in the array is a premise even for the last byte. -/
def littleEndian (a : Array UInt8) (start : Nat) :
    (count : Nat) → start + count ≤ a.size → Nat
  | 0, _ => 0
  | n+1, h =>
    littleEndian a start n (by omega) +
      (a[start+n]'(by omega)).toNat * byteRadix ^ n

theorem littleEndian_bound (a : Array UInt8) (start count : Nat)
    (inside : start + count ≤ a.size) :
    littleEndian a start count inside < byteRadix ^ count := by
  induction count with
  | zero => simp [littleEndian]
  | succ n ih =>
    rw [littleEndian, Nat.pow_succ, Nat.mul_comm _ byteRadix]
    have limit : (a[start+n]'(by omega)).toNat + 1 ≤ byteRadix := UInt8.toNat_lt _
    have room := Nat.mul_le_mul_right (byteRadix ^ n) limit
    rw [Nat.succ_mul] at room
    have := ih (by omega)
    omega

private theorem widen_byte (x : UInt8) :
    UInt64.ofInt (Int.ofNat x.toNat) = UInt64.ofNat x.toNat := by
  apply UInt64.toNat_inj.mp
  have bound := x.toNat_lt
  simp [UInt64.ofInt]
  omega

-- One test per iteration. The body and increment each use one block.
-- A final test and a return block finish the loop.
def readLoopFuel (remaining : Nat) : Nat := 3 * remaining + 2

private theorem decode_loop (s : Stack) (start width : UInt64)
    (fits : start.toNat + width.toNat < 2^64)
    (within : start.toNat + width.toNat ≤ s.bytes.size)
    (i remaining : Nat) (span : i + remaining = width.toNat) (extra : Nat) :
    «$block_stack_read_22$fuel» (m := Option) (extra + readLoopFuel remaining)
      (UInt64.ofNat i) width start
      (UInt64.ofNat (littleEndian s.bytes start.toNat i (by omega)))
      (UInt64.ofNat (byteRadix ^ i)) s =
    some (some (UInt64.ofNat (littleEndian s.bytes start.toNat width.toNat within))) := by
  induction remaining generalizing i with
  | zero =>
    have eq : i = width.toNat := by omega
    subst i
    simp only [readLoopFuel, Nat.mul_zero, Nat.zero_add, «$block_stack_read_22$fuel»,
      UInt64.ofNat_toNat, decide_eq_false (UInt64.lt_irrefl width), Bool.false_eq_true, ite_false,
      «$block_stack_read_24$fuel»]
    rfl
  | succ n ih =>
    have index : (UInt64.ofNat i).toNat = i :=
      UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega)
    have more : UInt64.ofNat i < width := by
      rw [UInt64.lt_iff_toNat_lt, index]
      omega
    have atByte : (start + UInt64.ofNat i).toNat = start.toNat + i := by
      rw [UInt64.toNat_add, index, Nat.mod_eq_of_lt (by omega)]
    have member : start.toNat + i < s.bytes.size := by omega
    have fetch : «Option::unwrap_or» s.bytes[start.toNat+i]? 0 =
        s.bytes[start.toNat+i] := by
      rw [Array.getElem?_eq_getElem member]
      rfl
    have fuel : extra + readLoopFuel (n+1) = extra + readLoopFuel n + 3 := by
      unfold readLoopFuel
      omega
    rw [fuel]
    simp only [«$block_stack_read_22$fuel», decide_eq_true more, ite_true,
      «$block_stack_read_23$fuel», «$block_stack_read_25$fuel», atByte, fetch, widen_byte]
    have next := ih (i+1) (by omega)
    rw [littleEndian, Nat.pow_succ, UInt64.ofNat_add, UInt64.ofNat_add,
      UInt64.ofNat_mul, UInt64.ofNat_mul] at next
    exact next

/-- The successful path through the range checks in stack_read. -/
abbrev canRead (s : Stack) (address width : UInt64) : Prop :=
  width ≠ 0 ∧ width ≤ UInt64.ofNat wordSize ∧ s.saved_sp ≤ address ∧
  address ≤ address + width ∧ address + width ≤ s.top ∧
  address - s.saved_sp + width ≤ s.bytes.size.toUInt64

-- Fuel from the entry to the first loop test along a successful path.
def checkFuel : Nat := 14

private theorem enter (s : Stack) (address width : UInt64) (extra : Nat) :
    «stack_read$fuel» (m := Option) (extra + checkFuel) s address width =
      if canRead s address width then
        «$block_stack_read_22$fuel» (m := Option) extra 0 width (address - s.saved_sp) 0 1 s
      else some none := by
  have andIf {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
      (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
    by_cases h : p <;> simp [h]
  have word : UInt64.ofNat wordSize = 8 := rfl
  simp only [checkFuel, «stack_read$fuel»,
    «$block_stack_read_0$fuel», «$block_stack_read_1$fuel», «$block_stack_read_2$fuel»,
    «$block_stack_read_3$fuel», «$block_stack_read_4$fuel», «$block_stack_read_5$fuel»,
    «$block_stack_read_6$fuel», «$block_stack_read_7$fuel», «$block_stack_read_8$fuel»,
    «$block_stack_read_9$fuel», «$block_stack_read_11$fuel», «$block_stack_read_12$fuel»,
    «$block_stack_read_13$fuel», «$block_stack_read_14$fuel», «$block_stack_read_15$fuel»,
    «$block_stack_read_16$fuel», «$block_stack_read_18$fuel», «$block_stack_read_19$fuel»,
    «$block_stack_read_20$fuel»,
    beq_iff_eq, decide_eq_true_eq, ite_true,
    canRead, word, andIf, Ne, ← UInt64.not_lt, ite_not]
  rfl

/-- The machine bounds imply a natural-number bound on every array access. -/
private theorem within_copy (s : Stack) (address width : UInt64) (ok : canRead s address width) :
    let start := address - s.saved_sp
    start.toNat + width.toNat < 2^64 ∧ start.toNat + width.toNat ≤ s.bytes.size := by
  obtain ⟨_, _, after, forward, _, copied⟩ := ok
  have total := no_wrap address width forward
  dsimp
  rw [UInt64.toNat_sub_of_le _ _ after]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ after,
      Nat.mod_eq_of_lt (by omega), Nat.toUInt64] at copied
  exact ⟨by omega, Nat.le_trans copied UInt64.toNat_ofNat_le⟩

-- One fixed budget suffices even when the requested width exceeds one word.
def readFuel : Nat := readLoopFuel wordSize + checkFuel

theorem read_bytes (s : Stack) (address width : UInt64)
    (ok : canRead s address width) (extra : Nat) :
    «stack_read$fuel» (m := Option) (extra + readFuel) s address width =
      some (some (UInt64.ofNat (littleEndian s.bytes (address - s.saved_sp).toNat
        width.toNat (within_copy s address width ok).2))) := by
  rw [readFuel, ← Nat.add_assoc, enter, ite_eq_left ok]
  obtain ⟨fits, inside⟩ := within_copy s address width ok
  have widthBound : width.toNat ≤ wordSize := UInt64.le_iff_toNat_le.mp ok.2.1
  obtain ⟨pad, room⟩ : ∃ pad, extra + readLoopFuel wordSize = pad + readLoopFuel width.toNat := by
    unfold readLoopFuel
    exact ⟨extra + 3 * (wordSize - width.toNat), by omega⟩
  rw [room]
  exact decode_loop s (address - s.saved_sp) width fits inside 0 _ (Nat.zero_add _) pad

theorem read_failure (s : Stack) (address width : UInt64) (extra : Nat) :
    «stack_read$fuel» (m := Option) (extra + readFuel) s address width =
      some none ↔ ¬ canRead s address width := by
  by_cases ok : canRead s address width
  · rw [read_bytes s address width ok]
    simp [ok]
  · rw [readFuel, ← Nat.add_assoc, enter, ite_eq_right ok]
    simp [ok]

/-- Every word needed by the switch walk decodes from exactly eight
bytes. The returned word is equal to the natural-number sum, including
the high byte. Its conversion to UInt64 loses no bits. -/
theorem word_at (s : Stack) (off : Nat)
    (ready : InCopy s.saved_sp s.top s.bytes.size.toUInt64 off) (extra : Nat) :
    ∃ (fits : off + wordSize ≤ s.bytes.size) (w : UInt64),
      «stack_read$fuel» (m := Option) (extra + readFuel) s
        (s.saved_sp + UInt64.ofNat off) (UInt64.ofNat wordSize) = some (some w) ∧
      w.toNat = littleEndian s.bytes off wordSize fits := by
  obtain ⟨_, after, forward, valid, index, _, copied⟩ := ready
  have ok : canRead s (s.saved_sp + UInt64.ofNat off) (UInt64.ofNat wordSize) :=
    ⟨by decide, UInt64.le_refl _, after, forward, valid, copied⟩
  have count : (UInt64.ofNat wordSize).toNat = wordSize := rfl
  have bound := (within_copy _ _ _ ok).2
  rw [index, count] at bound
  have proof := read_bytes _ _ _ ok extra
  simp only [index, count] at proof
  refine ⟨bound, _, proof, UInt64.toNat_ofNat_of_lt' ?_⟩
  exact littleEndian_bound s.bytes off wordSize bound

theorem header_words (t : TargetABI) (s : Stack)
    (forward : s.saved_sp ≤ s.saved_sp + switch_frame_bytes (tag t))
    (copied : switch_frame_bytes (tag t) ≤ s.bytes.size.toUInt64)
    (fits : s.saved_sp + switch_frame_bytes (tag t) ≤ s.top)
    (off : Nat) (member : off ∈ frameWords t) :
    ∃ (inside : off + wordSize ≤ s.bytes.size) (w : UInt64),
      «stack_read$fuel» (m := Option) readFuel s (s.saved_sp + UInt64.ofNat off)
        (UInt64.ofNat wordSize) = some (some w) ∧
      w.toNat = littleEndian s.bytes off wordSize inside :=
  word_at s off ((header t).2.2.2.2.2 _ _ _ forward copied fits off member) 0

noncomputable def readback (t : TargetABI) (mem : Nat → UInt64)
    (base top cell : Nat) : Option View := do
  let positions ← offsets t
  return view (base + liveFrom t) top cell (positions.map fun pos => mem (base + pos)) mem

/-- A complete copy of the stack. The byte premise mentions the machine's
words and the mathematical decoder only. The reader itself is checked below. -/
structure Copied (t : TargetABI) (s : Stack) (mem : Nat → UInt64) : Prop where
  extent : s.saved_sp.toNat + s.bytes.size = s.top.toNat
  aligned : s.saved_sp.toNat % wordSize = 0
  frame : (switch_frame_bytes (tag t)).toNat ≤ s.bytes.size
  bytes : ∀ (off : Nat), off % wordSize = 0 → ∀ (fit : off + wordSize ≤ s.bytes.size),
    littleEndian s.bytes off wordSize fit = (mem (s.saved_sp.toNat + off)).toNat

noncomputable def fetch (s : Stack) (addr : Nat) : Option UInt64 :=
  («stack_read$fuel» (m := Option) readFuel s (UInt64.ofNat addr) (UInt64.ofNat wordSize)).join

private theorem copied_word (t : TargetABI) (s : Stack) (mem : Nat → UInt64)
    (image : Copied t s mem) (off : Nat) (aligned : off % wordSize = 0)
    (fits : off + wordSize ≤ s.bytes.size) :
    fetch s (s.saved_sp.toNat + off) = some (mem (s.saved_sp.toNat + off)) := by
  have endFits : s.saved_sp.toNat + s.bytes.size < 2^64 :=
    image.extent.symm ▸ s.top.toNat_lt
  have width : s.bytes.size.toUInt64.toNat = s.bytes.size :=
    UInt64.toNat_ofNat_of_lt' (show s.bytes.size < 2^64 by omega)
  have reached : s.saved_sp + s.bytes.size.toUInt64 = s.top := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, width, Nat.mod_eq_of_lt endFits, image.extent]
  have after : s.saved_sp ≤ s.saved_sp + s.bytes.size.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, reached, ← image.extent]
    omega
  obtain ⟨h, w, read, decoded⟩ := word_at s off
    (inside _ _ _ _ after (UInt64.le_of_eq reached) (UInt64.le_refl _) off (width.symm ▸ fits)) 0
  have same : w = mem (s.saved_sp.toNat + off) :=
    UInt64.toNat_inj.mp (decoded.trans (image.bytes off aligned h))
  rw [fetch, UInt64.ofNat_add, UInt64.ofNat_toNat, ← same]
  change («stack_read$fuel» (m := Option) (0 + readFuel) s
    (s.saved_sp + UInt64.ofNat off) (UInt64.ofNat wordSize)).join = _
  rw [read]
  rfl

/-- Recover both register values and eligible spills from the bytes.
An unreadable location has no value, including when its address is the
cell where the switch published the stack pointer. -/
noncomputable def fromStack (t : TargetABI) (s : Stack) (cell : Nat) : Option View := do
  let positions ← offsets t
  return fun
    | .reg i => positions[i]?.bind fun off => fetch s (s.saved_sp.toNat + off)
    | .spill a =>
      if EvidenceUnwind.readable (s.saved_sp.toNat + liveFrom t) s.top.toNat cell a then
        fetch s a
      else none

private theorem register_positions (t : TargetABI) :
    ∃ ps, offsets t = some ps ∧ ∀ p ∈ ps, p ∈ frameWords t := by
  cases t <;> first | rw [arm_layout] | rw [sysv_layout] | rw [win_layout]
  all_goals exact ⟨_, rfl, by decide +kernel⟩

theorem copied_view (t : TargetABI) (s : Stack) (mem : Nat → UInt64) (cell : Nat)
    (image : Copied t s mem) :
    fromStack t s cell = readback t mem s.saved_sp.toNat s.top.toNat cell := by
  obtain ⟨ps, layout, included⟩ := register_positions t
  simp only [fromStack, readback, layout, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  funext loc
  cases loc with
  | reg i =>
    simp only [view, List.getElem?_map]
    cases found : ps[i]? with
    | none => rfl
    | some off =>
      obtain ⟨aligned, bound⟩ := (header t).2.2.2.2.1.2.1 off (included off (List.mem_of_getElem? found))
      exact copied_word t s mem image off aligned (Nat.le_trans bound image.frame)
  | spill a =>
    simp only [view]
    split
    · rename_i ok
      simp only [EvidenceUnwind.readable, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ok
      have top := image.extent
      have aligned := image.aligned
      have read := copied_word t s mem image (a - s.saved_sp.toNat)
        (by unfold wordSize at *; omega) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at read
      exact read
    · rfl

/-- The same bank is recovered from the machine and from any faithful copy. -/
def Reads (t : TargetABI) (mem : Nat → UInt64) (base top cell : Nat) (bank : View) : Prop :=
  readback t mem base top cell = some bank ∧
  ∀ s : Stack, s.saved_sp.toNat = base → s.top.toNat = top → Copied t s mem →
    fromStack t s cell = some bank

private theorem reads_copy {t : TargetABI} {mem : Nat → UInt64} {base top cell : Nat} {bank : View}
    (found : readback t mem base top cell = some bank) : Reads t mem base top cell bank := by
  refine ⟨found, ?_⟩
  intro s atBase atTop image
  rw [copied_view _ _ _ _ image, atBase, atTop, found]

open FiberSwitchX86 in
theorem sysv_readback (s out : Machine) (top : Nat) :
    readback .sysvX64 (fun p => (out.mem p).word)
      (out.mem s.rdi).word.toNat top s.rdi = some (SysV.parked s out top) := by
  rw [readback, sysv_layout, (header .sysvX64).2.2.1]
  rfl

theorem win_readback (s : Win64.Entry) (out : Win64.Exit) (top : Nat) :
    readback .winX64 out.mem (out.mem s.rcx).toNat top s.rcx =
      some (Win64.parked s out top) := by
  rw [readback, win_layout, (header .winX64).2.2.1]
  rfl

open FiberSwitch in
theorem arm_readback (s out : CPU) (top : Nat) :
    readback .arm64 (fun p => out.mem (UInt64.ofNat p))
      (out.mem (s.x 0)).toNat top (s.x 0).toNat = some (Arm.parked s out top) := by
  rw [readback, arm_layout, (header .arm64).2.2.1]
  have shift (x : UInt64) (p : Nat) : UInt64.ofNat (x.toNat + p) =
      x + UInt64.ofNat p := by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
  simp only [shift]
  rfl

/-! A single run supplies all entries of the allocation, including the
offset rules reaching spills and the no-alias check. The final three
results use the actual register assignments for both calls of the
generated nested-handler prototype. -/

open FiberSwitch in
theorem arm_table (s : CPU) (valid : Valid s) (top : Nat)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_code s = some out ∧
      Reads .arm64 (fun p => out.mem (UInt64.ofNat p))
        (out.mem (s.x 0)).toNat top (s.x 0).toNat bank ∧
      (Checked.accepts .arm64 env (Arm.running s top) top s.sp.toNat rows entries = true ↔
        Checked.Correct .arm64 env bank top s.sp.toNat rows entries) := by
  obtain ⟨out, ran, correct⟩ := Arm.allocation_table s valid top env rows entries
  exact ⟨out, _, ran, reads_copy (arm_readback s out top), correct⟩

open FiberSwitchX86 in
theorem sysv_table (p : Platform) (s : Machine) (base : Nat)
    (valid : Valid p s base) (top : Nat)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_x86_code s = some out ∧
      Reads .sysvX64 (fun a => (out.mem a).word)
        (out.mem s.rdi).word.toNat top s.rdi bank ∧
      (Checked.accepts .sysvX64 env (SysV.running s top) top (s.rsp + wordBytes) rows entries = true ↔
        Checked.Correct .sysvX64 env bank top (s.rsp + wordBytes) rows entries) := by
  obtain ⟨out, ran, correct⟩ := SysV.allocation_table p s base valid top env rows entries
  exact ⟨out, _, ran, reads_copy (sysv_readback s out top), correct⟩

open Win64 in
theorem win_table (s : Entry) (base top : Nat) (valid : Valid s base)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_win_code s = some out ∧
      Reads .winX64 out.mem (out.mem s.rcx).toNat top s.rcx bank ∧
      (Checked.accepts .winX64 env (running s top) top
        (s.rsp + FiberSwitchX86.wordBytes + homeBytes) rows entries = true ↔
        Checked.Correct .winX64 env bank top (s.rsp + FiberSwitchX86.wordBytes + homeBytes) rows entries) := by
  obtain ⟨out, ran, correct⟩ := allocation_table s base top valid env rows entries
  exact ⟨out, _, ran, reads_copy (win_readback s out top), correct⟩

open NestedAllocation (Inputs Park capture armCode sysvCode windowsCode identity index)

open FiberSwitch in
theorem arm_handler (i : Inputs) (value : UInt64) (p : Park) (s : CPU)
    (valid : Valid s) (top : Nat) :
    ∃ m out bank, capture armCode .arm i value p = some m ∧
      execute switch_code (NestedAllocation.Arm.inject m s) = some out ∧
      Reads .arm64 (fun addr => out.mem (UInt64.ofNat addr))
        (out.mem (s.x 0)).toNat top (s.x 0).toNat bank ∧
      bank (.reg (index .arm p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ := NestedAllocation.Arm.saved_identity i value p s valid top
  exact ⟨m, out, _, cap, ran, reads_copy (arm_readback (NestedAllocation.Arm.inject m s) out top), saved⟩

open FiberSwitchX86 in
theorem sysv_handler (i : Inputs) (value : UInt64) (p : Park) (host : Platform)
    (s : Machine) (base : Nat) (valid : Valid host s base) (top : Nat) :
    ∃ m out bank, capture sysvCode .sysv i value p = some m ∧
      execute switch_x86_code (NestedAllocation.SysV.inject m s) = some out ∧
      Reads .sysvX64 (fun a => (out.mem a).word)
        (out.mem s.rdi).word.toNat top s.rdi bank ∧
      bank (.reg (index .sysv p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ :=
    NestedAllocation.SysV.saved_identity i value p host s base valid top
  exact ⟨m, out, _, cap, ran, reads_copy (sysv_readback (NestedAllocation.SysV.inject m s) out top), saved⟩

open Win64 in
theorem win_handler (i : Inputs) (value : UInt64) (p : Park) (s : Entry) (base : Nat)
    (valid : Valid s base) (top : Nat) :
    ∃ m out bank, capture windowsCode .windows i value p = some m ∧
      execute switch_win_code (NestedAllocation.Win64.inject m s) = some out ∧
      Reads .winX64 out.mem (out.mem s.rcx).toNat top s.rcx bank ∧
      bank (.reg (index .windows p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ :=
    NestedAllocation.Win64.saved_identity i value p s base valid top
  exact ⟨m, out, _, cap, ran, reads_copy (win_readback (NestedAllocation.Win64.inject m s) out top), saved⟩

end VesperProofs.EvidenceUnwind.Reader
