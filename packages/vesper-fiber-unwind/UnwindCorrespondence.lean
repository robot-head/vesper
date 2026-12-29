import StateExports
import UnwindExtracted

/-!
The allocator names x86 registers by their encoding. The unwinder uses
DWARF columns and orders its slots by register class. Follow the actual
reader in both directions instead of assuming the two numberings agree.
-/
namespace VesperProofs.EvidenceUnwind.Reader

set_option autoImplicit false

open Vesper.HandlerEvidence FiberUnwind.Vesper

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

private theorem inside (saved top length bytes : UInt64)
    (forward : saved ≤ saved + bytes) (fits : saved + bytes ≤ top)
    (copied : bytes ≤ length) (offset : Nat) (bound : offset + wordSize ≤ bytes.toNat) :
    InCopy saved top length offset := by
  have bs := bytes.toNat_lt
  have ss := saved.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at forward
  have total : saved.toNat + bytes.toNat < 2^64 := by
    apply Nat.lt_of_not_ge
    intro large
    rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)] at forward
    omega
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

noncomputable def readback (t : TargetABI) (mem : Nat → UInt64)
    (base top cell : Nat) : Option View := do
  let positions ← offsets t
  return view (base + liveFrom t) top cell (positions.map fun pos => mem (base + pos)) mem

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
      readback .arm64 (fun p => out.mem (UInt64.ofNat p))
        (out.mem (s.x 0)).toNat top (s.x 0).toNat = some bank ∧
      (Checked.accepts .arm64 env (Arm.running s top) top s.sp.toNat rows entries = true ↔
        Checked.Correct .arm64 env bank top s.sp.toNat rows entries) := by
  obtain ⟨out, ran, correct⟩ := Arm.allocation_table s valid top env rows entries
  exact ⟨out, _, ran, arm_readback s out top, correct⟩

open FiberSwitchX86 in
theorem sysv_table (p : Platform) (s : Machine) (base : Nat)
    (valid : Valid p s base) (top : Nat)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_x86_code s = some out ∧
      readback .sysvX64 (fun a => (out.mem a).word)
        (out.mem s.rdi).word.toNat top s.rdi = some bank ∧
      (Checked.accepts .sysvX64 env (SysV.running s top) top (s.rsp + wordBytes) rows entries = true ↔
        Checked.Correct .sysvX64 env bank top (s.rsp + wordBytes) rows entries) := by
  obtain ⟨out, ran, correct⟩ := SysV.allocation_table p s base valid top env rows entries
  exact ⟨out, _, ran, sysv_readback s out top, correct⟩

open Win64 in
theorem win_table (s : Entry) (base top : Nat) (valid : Valid s base)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out bank, execute switch_win_code s = some out ∧
      readback .winX64 out.mem (out.mem s.rcx).toNat top s.rcx = some bank ∧
      (Checked.accepts .winX64 env (running s top) top
        (s.rsp + FiberSwitchX86.wordBytes + homeBytes) rows entries = true ↔
        Checked.Correct .winX64 env bank top (s.rsp + FiberSwitchX86.wordBytes + homeBytes) rows entries) := by
  obtain ⟨out, ran, correct⟩ := allocation_table s base top valid env rows entries
  exact ⟨out, _, ran, win_readback s out top, correct⟩

open NestedAllocation (Inputs Park capture armCode sysvCode windowsCode identity index)

open FiberSwitch in
theorem arm_handler (i : Inputs) (value : UInt64) (p : Park) (s : CPU)
    (valid : Valid s) (top : Nat) :
    ∃ m out bank, capture armCode .arm i value p = some m ∧
      execute switch_code (NestedAllocation.Arm.inject m s) = some out ∧
      readback .arm64 (fun addr => out.mem (UInt64.ofNat addr))
        (out.mem (s.x 0)).toNat top (s.x 0).toNat = some bank ∧
      bank (.reg (index .arm p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ := NestedAllocation.Arm.saved_identity i value p s valid top
  exact ⟨m, out, _, cap, ran, arm_readback (NestedAllocation.Arm.inject m s) out top, saved⟩

open FiberSwitchX86 in
theorem sysv_handler (i : Inputs) (value : UInt64) (p : Park) (host : Platform)
    (s : Machine) (base : Nat) (valid : Valid host s base) (top : Nat) :
    ∃ m out bank, capture sysvCode .sysv i value p = some m ∧
      execute switch_x86_code (NestedAllocation.SysV.inject m s) = some out ∧
      readback .sysvX64 (fun a => (out.mem a).word)
        (out.mem s.rdi).word.toNat top s.rdi = some bank ∧
      bank (.reg (index .sysv p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ :=
    NestedAllocation.SysV.saved_identity i value p host s base valid top
  exact ⟨m, out, _, cap, ran, sysv_readback (NestedAllocation.SysV.inject m s) out top, saved⟩

open Win64 in
theorem win_handler (i : Inputs) (value : UInt64) (p : Park) (s : Entry) (base : Nat)
    (valid : Valid s base) (top : Nat) :
    ∃ m out bank, capture windowsCode .windows i value p = some m ∧
      execute switch_win_code (NestedAllocation.Win64.inject m s) = some out ∧
      readback .winX64 out.mem (out.mem s.rcx).toNat top s.rcx = some bank ∧
      bank (.reg (index .windows p)) = some (identity i p) := by
  obtain ⟨m, out, cap, ran, saved⟩ :=
    NestedAllocation.Win64.saved_identity i value p s base valid top
  exact ⟨m, out, _, cap, ran, win_readback (NestedAllocation.Win64.inject m s) out top, saved⟩

end VesperProofs.EvidenceUnwind.Reader
