/-!
Win64 projection of the linked swap_stacks routine. Decode the two
general-register banks independently. Check the exact intervening
instructions and bound the stack bytes they may overwrite. The contents
of FP, XMM and Windows thread state are outside this projection.
-/
namespace VesperProofs.EvidenceUnwind.Win64

open Vesper.HandlerEvidence
open VesperProofs.FiberSwitchX86 (addressLimit stackAlign wordBytes disjoint)

-- WinFrame.ret is the incoming return address. The four home slots
-- above it are reserved for the callee, even when left untouched.
def retOffset : Nat := 0x118
def homeBytes : Nat := 4 * wordBytes
def frameBytes : Nat := retOffset + wordBytes + homeBytes
def savedCount : Nat := (calleeSaved .winX64).length
def vectorBytes : Nat := 16
def alignmentFill : Nat := 6

inductive Direction where
  | save
  | restore
  deriving DecidableEq

-- x86-64 displacement and ModR/M fields for RSP-relative accesses.
private def byteRadix : Nat := 256
private def signedLimit : Nat := 128
private def rexW : UInt8 := 0x48
private def rexWR : UInt8 := 0x4c
private def sibRsp : UInt8 := 0x24
private def stackDisp8 : Nat := 0x44
private def stackDisp32 : Nat := 0x84
private def regField : Nat := 8
private def extendedBank : Nat := 8
private def dispBytes : Nat := 4
private def le32 (n : Nat) : List UInt8 :=
  (List.range dispBytes).map fun i => UInt8.ofNat (n / byteRadix ^ i)

private def adjust (n : Nat) : List UInt8 := [rexW, 0x8d, 0xa4, sibRsp] ++ le32 n
private def reserve := adjust (byteRadix ^ dispBytes - retOffset)
private def publish : List UInt8 := [rexW, 0x89, 0x21, rexW, 0x89, 0xd4]
private def argument : List UInt8 := [rexWR, 0x89, 0xc0]
private def ret : UInt8 := 0xc3
private def tailBytes := argument ++ adjust retOffset ++ [ret] ++ List.replicate alignmentFill 0

-- Mov through GS uses a 32-bit read/write for GuaranteedStackBytes
-- and a pointer-width read/write for the other three fields.
private def guaranteedOffset : Nat := 0x1748
private def deallocationOffset : Nat := 0x1478
private def limitOffset : Nat := 0x10
private def baseOffset : Nat := 0x08
private def threadSlots : List (Nat × Nat) :=
  [(guaranteedOffset, 8), (deallocationOffset, 16), (limitOffset, 24), (baseOffset, 32)]

private def moveOpcode : Direction → UInt8
  | .save => 0x89
  | .restore => 0x8b

private def threadCode (dir : Direction) (row : Nat × Nat) : List UInt8 :=
  let gs := [0x65] ++ (if row.1 = guaranteedOffset then [] else [rexW])
  let addr := [0x04, 0x25] ++ le32 row.1
  let stack := [rexW, moveOpcode dir, UInt8.ofNat stackDisp8, sibRsp, UInt8.ofNat row.2]
  match dir with
  | .save => gs ++ [moveOpcode .restore] ++ addr ++ stack
  | .restore => stack ++ gs ++ [moveOpcode .save] ++ addr

private def firstVector : Nat := 6
private def vectorCount : Nat := 10
private def vectorStart : Nat := 0x30
private def vectorSlots : List (Nat × Nat) :=
  (List.range vectorCount).map fun i => (firstVector + i, vectorStart + vectorBytes * i)

private def vectorCode (dir : Direction) (row : Nat × Nat) : List UInt8 :=
  let rex := if row.1 < extendedBank then [] else [0x44]
  let op := if dir = .save then 0x29 else 0x28
  let small := row.2 < signedLimit
  let mode := if small then stackDisp8 else stackDisp32
  let field := row.1 % extendedBank * regField
  let disp := if small then [UInt8.ofNat row.2] else le32 row.2
  rex ++ [0x0f, op, UInt8.ofNat (mode + field), sibRsp] ++ disp

private def controlCode : Direction → List UInt8
  | .save => [0x0f, 0xae, 0x1c, sibRsp, 0xd9, 0x7c, sibRsp, 0x04]
  | .restore => [0x0f, 0xae, 0x14, sibRsp, 0xd9, 0x6c, sibRsp, 0x04]

private def auxiliary (dir : Direction) : List UInt8 :=
  controlCode dir ++ threadSlots.flatMap (threadCode dir) ++ vectorSlots.flatMap (vectorCode dir)

-- The first word holds MXCSR and the x87 control word. Overapproximate
-- changes to that word by allowing both padding bytes to change as well.
private def auxiliaryWords : List Nat :=
  [0] ++ threadSlots.map Prod.snd ++ vectorSlots.flatMap (fun row => [row.2, row.2 + wordBytes])

structure Transfer where
  reg : Nat
  offset : Nat
  deriving DecidableEq

structure Plan where
  stores : List Transfer
  loads : List Transfer
  deriving DecidableEq

private def displacement (a b c d : UInt8) :=
  a.toNat + byteRadix * (b.toNat + byteRadix * (c.toNat + byteRadix * d.toNat))

-- Only positive disp32 forms are needed. Reject every other addressing
-- mode, an incorrect REX prefix, or a move in the wrong direction.
private def bank (dir : Direction) : Nat → List UInt8 → Option (List Transfer × List UInt8)
  | 0, code => some ([], code)
  | n + 1, rex :: op :: modrm :: sib :: a :: b :: c :: d :: code => do
      guard (rex = rexW ∨ rex = rexWR)
      guard (op = moveOpcode dir ∧ sib = sibRsp ∧ d.toNat < signedLimit)
      guard (stackDisp32 ≤ modrm.toNat ∧ modrm.toNat < stackDisp32 + extendedBank * regField ∧
        modrm.toNat % regField = stackDisp32 % regField)
      let hi := if rex = rexWR then extendedBank else 0
      let reg := (modrm.toNat - stackDisp32) / regField + hi
      let (rows, rest) ← bank dir n code
      return (⟨reg, displacement a b c d⟩ :: rows, rest)
  | _ + 1, _ => none

private def consume (part code : List UInt8) : Option (List UInt8) := do
  guard (code.take part.length = part)
  return code.drop part.length

def decode (code : List UInt8) : Option Plan := do
  let code ← consume (reserve ++ auxiliary .save) code
  let (stores, code) ← bank .save savedCount code
  let code ← consume (publish ++ auxiliary .restore) code
  let (loads, code) ← bank .restore savedCount code
  guard (code = tailBytes)
  return ⟨stores, loads⟩

private def r15Index : Nat := 15
private def r14Index : Nat := 14
private def firstSpill : Nat := 0xd8

def layout : List Transfer :=
  [⟨r15Index, firstSpill⟩, ⟨r14Index, 0xe0⟩, ⟨13, 0xe8⟩, ⟨12, 0xf0⟩,
   ⟨6, 0xf8⟩, ⟨7, 0x100⟩, ⟨3, 0x108⟩, ⟨5, 0x110⟩]

theorem decoded : decode switch_win_code = some ⟨layout, layout⟩ := by
  decide +kernel

theorem separated :
    layout.map Transfer.reg = calleeSaved .winX64 ∧
    (auxiliaryWords ++ layout.map Transfer.offset).Nodup ∧
    (∀ off ∈ auxiliaryWords ++ layout.map Transfer.offset,
       off % wordBytes = 0 ∧ off + wordBytes ≤ retOffset) ∧
    (∀ p ∈ vectorSlots, p.2 % vectorBytes = 0) := by
  decide +kernel

-- Memory is the aligned word projection, indexed by byte address.
-- The caller supplies arbitrary final contents for the auxiliary words.
-- GS addresses form a separate thread state. This model assumes valid
-- mappings, executable return targets and nontrapping control restores.
abbrev Words := Nat → UInt64

structure Entry where
  rsp : Nat
  rcx : Nat
  rdx : Nat
  r8 : UInt64
  regs : Nat → UInt64
  mem : Words
  auxiliaryResult : Words

structure Exit where
  rsp : Nat
  rax : UInt64
  rip : UInt64
  regs : Nat → UInt64
  mem : Words

structure Valid (s : Entry) (base : Nat) : Prop where
  entry : s.rsp = base + retOffset
  saveAligned : base % stackAlign = 0
  loadAligned : s.rdx % stackAlign = 0
  cellAligned : s.rcx % wordBytes = 0
  saveBound : base + frameBytes < addressLimit
  loadBound : s.rdx + frameBytes < addressLimit
  cellBound : s.rcx + wordBytes < addressLimit
  apart : disjoint base frameBytes s.rdx frameBytes
  publishSave : disjoint s.rcx wordBytes base frameBytes
  publishLoad : disjoint s.rcx wordBytes s.rdx frameBytes

/-- The two word halves of every vector are also in the word list.
The return address and the four home slots stay within the frame. -/
def FrameBounds (base : Nat) : Prop :=
  (base + retOffset) % wordBytes = 0 ∧ base + retOffset + wordBytes + homeBytes < addressLimit ∧
  (∀ off ∈ auxiliaryWords ++ layout.map Transfer.offset,
    (base + off) % wordBytes = 0 ∧ base + off + wordBytes ≤ base + retOffset ∧
    base + off + wordBytes < addressLimit) ∧
  (∀ row ∈ vectorSlots, (base + row.2) % vectorBytes = 0 ∧
    base + row.2 + vectorBytes ≤ base + retOffset)

private theorem bounded (base : Nat) (alignment : base % stackAlign = 0)
    (size : base + frameBytes < addressLimit) : FrameBounds base := by
  unfold frameBytes at size
  unfold stackAlign at alignment
  refine ⟨?_, by omega, ?_, ?_⟩
  · unfold wordBytes retOffset
    omega
  · intro off member
    obtain ⟨aligned, bound⟩ := separated.2.2.1 off member
    unfold wordBytes at *
    exact ⟨by omega, by omega, by omega⟩
  · intro row member
    have aligned := separated.2.2.2 row member
    have high : row.2 + wordBytes ∈ auxiliaryWords := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨row, member, by simp⟩
    have bound := (separated.2.2.1 _ (List.mem_append_left _ high)).2
    unfold vectorBytes at aligned ⊢
    unfold wordBytes at bound
    exact ⟨by omega, by omega⟩

theorem access_bounds (s : Entry) (base : Nat) (valid : Valid s base) :
    FrameBounds base ∧ FrameBounds s.rdx ∧ s.rcx % wordBytes = 0 ∧
    s.rcx + wordBytes < addressLimit ∧ disjoint s.rcx wordBytes base frameBytes ∧
    disjoint s.rcx wordBytes s.rdx frameBytes :=
  ⟨bounded base valid.saveAligned valid.saveBound,
    bounded s.rdx valid.loadAligned valid.loadBound, valid.cellAligned, valid.cellBound,
    valid.publishSave, valid.publishLoad⟩

-- Last writer wins. General-register stores follow the auxiliary stores.
def written (rows : List Transfer) (s : Entry) (off : Nat) : Option UInt64 :=
  match rows.reverse.find? (fun r => r.offset == off) with
  | some row => some (s.regs row.reg)
  | none => if off ∈ auxiliaryWords then some (s.auxiliaryResult off) else none

def saved (rows : List Transfer) (s : Entry) (base a : Nat) : UInt64 :=
  if a = s.rcx then UInt64.ofNat base
  else if base ≤ a then (written rows s (a - base)).getD (s.mem a)
  else s.mem a

def restore (rows : List Transfer) (s : Entry) (mem : Words) (reg : Nat) : UInt64 :=
  match rows.reverse.find? (fun r => r.reg == reg) with
  | some row => mem (s.rdx + row.offset)
  | none => s.regs reg

-- The store through RCX publishes the saved RSP. The move from RDX
-- then changes stacks. RET consumes one word, leaving the home area.
def run (s : Entry) (base : Nat) (plan : Plan) : Exit :=
  let mem := saved plan.stores s base
  ⟨s.rdx + retOffset + wordBytes, s.r8, mem (s.rdx + retOffset), restore plan.loads s mem, mem⟩

def execute (code : List UInt8) (s : Entry) : Option Exit :=
  (decode code).map (run s (s.rsp - retOffset))

private theorem range (row : Transfer) (member : row ∈ layout) :
    row.offset + wordBytes ≤ retOffset :=
  (separated.2.2.1 row.offset
    (List.mem_append_right _ (List.mem_map_of_mem member))).2

private theorem cell (s : Entry) (row : Transfer) (member : row ∈ layout) :
    written layout s row.offset = some (s.regs row.reg) ∧
      layout.reverse.find? (fun r => r.reg == row.reg) = some row := by
  simp only [layout, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem outside (s : Entry) (base a : Nat)
    (apart : a < base ∨ base + retOffset ≤ a) (other : a ≠ s.rcx) :
    saved layout s base a = s.mem a := by
  rw [saved, ite_eq_right other]
  split
  · have beyond : retOffset ≤ a - base := by omega
    have noRow : layout.reverse.find? (fun r => r.offset == a - base) = none := by
      rw [List.find?_eq_none]
      intro row h eq
      have bound := range row (List.mem_reverse.mp h)
      have same := eq_of_beq eq
      unfold wordBytes at bound
      omega
    have noAux : a - base ∉ auxiliaryWords := by
      intro h
      have bound := (separated.2.2.1 _ (List.mem_append_left _ h)).2
      unfold wordBytes at bound
      omega
    simp [written, noRow, noAux]
  · rfl

theorem store (s : Entry) (base : Nat) (valid : Valid s base)
    (row : Transfer) (member : row ∈ layout) :
    saved layout s base (base + row.offset) = s.regs row.reg := by
  have far := valid.publishSave
  have bound := range row member
  unfold disjoint frameBytes homeBytes wordBytes at far
  unfold wordBytes at bound
  rw [saved, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, (cell s row member).1]
  rfl

theorem target (s : Entry) (base : Nat) (valid : Valid s base)
    (off : Nat) (bound : off ≤ retOffset) :
    saved layout s base (s.rdx + off) = s.mem (s.rdx + off) := by
  have frames := valid.apart
  have far := valid.publishLoad
  unfold disjoint frameBytes homeBytes wordBytes at frames far
  apply outside <;> omega

def general (regs : Nat → UInt64) : List UInt64 := (calleeSaved .winX64).map regs

def readFrame (mem : Words) (base : Nat) : List UInt64 :=
  layout.map fun row => mem (base + row.offset)

theorem registers (s : Entry) (base : Nat) (valid : Valid s base) :
    readFrame (saved layout s base) base = general s.regs ∧
      general (restore layout s (saved layout s base)) = readFrame s.mem s.rdx := by
  simp only [general, readFrame, ← separated.1, List.map_map, Function.comp_def]
  constructor
  · apply List.map_congr_left
    intro row member
    exact store s base valid row member
  · apply List.map_congr_left
    intro row member
    have bound := range row member
    rw [restore, (cell s row member).2]
    exact target s base valid row.offset (by omega)

theorem switch_correct (s : Entry) (base : Nat) (valid : Valid s base) :
    ∃ out, execute switch_win_code s = some out ∧
      out.rax = s.r8 ∧ out.rsp = s.rdx + retOffset + wordBytes ∧
      out.rip = s.mem (s.rdx + retOffset) ∧
      (out.mem s.rcx).toNat = base ∧
      readFrame out.mem base = general s.regs ∧
      general out.regs = readFrame s.mem s.rdx ∧
      ∀ a, (a < base ∨ base + retOffset ≤ a) → a ≠ s.rcx → out.mem a = s.mem a := by
  have bound := valid.saveBound
  unfold addressLimit frameBytes at bound
  have ptr : saved layout s base s.rcx = UInt64.ofNat base := by simp [saved]
  refine ⟨run s base ⟨layout, layout⟩, ?_, rfl, rfl, target s base valid retOffset (Nat.le_refl _),
    ?_, (registers s base valid).1, (registers s base valid).2, outside s base⟩
  · simp only [execute, decoded, valid.entry, Nat.add_sub_cancel, Option.map_some]
  · change (saved layout s base s.rcx).toNat = _
    rw [ptr, UInt64.toNat_ofNat_of_lt' (by change base < 2 ^ 64; omega)]

def running (s : Entry) (top : Nat) : View :=
  view (s.rsp + wordBytes + homeBytes) top s.rcx (general s.regs) s.mem

def parked (s : Entry) (out : Exit) (top : Nat) : View :=
  let base := (out.mem s.rcx).toNat
  view (base + frameBytes) top s.rcx (readFrame out.mem base) out.mem

theorem image (s : Entry) (base top : Nat) (valid : Valid s base) :
    ∃ out, execute switch_win_code s = some out ∧ parked s out top = running s top := by
  obtain ⟨out, ran, _, _, _, ptr, regs, _, unchanged⟩ := switch_correct s base valid
  refine ⟨out, ran, ?_⟩
  simp only [parked, running, ptr, regs, valid.entry, frameBytes, Nat.add_assoc]
  funext l
  cases l with
  | reg => rfl
  | spill a =>
    simp only [view]
    split
    · rename_i h
      simp only [readable, Bool.and_eq_true, wordSize, wordBytes] at h
      have bounds := of_decide_eq_true h.1
      rw [unchanged a (Or.inr (by omega)) (by omega)]
    · rfl

theorem lexical_park (s : Entry) (base top : Nat) (valid : Valid s base)
    (env : List Slot) (q : Query) (rows : List Row) (dst : Location)
    (a : Allocation env q (running s top) top (s.rsp + wordBytes + homeBytes) rows dst) :
    ∃ out, execute switch_win_code s = some out ∧
      selected env q (unwind top (s.rsp + wordBytes + homeBytes) (parked s out top) rows dst) := by
  obtain ⟨out, ran, eq⟩ := image s base top valid
  exact ⟨out, ran, eq.symm ▸ lexical_unwind a⟩

theorem allocation_table (s : Entry) (base top : Nat) (valid : Valid s base)
    (env : List Slot) (rows : List Row) (entries : List AllocationEntry) :
    ∃ out, execute switch_win_code s = some out ∧
      (Checked.accepts .winX64 env (running s top) top (s.rsp + wordBytes + homeBytes) rows entries = true ↔
        Checked.Correct .winX64 env (parked s out top) top (s.rsp + wordBytes + homeBytes) rows entries) := by
  obtain ⟨out, ran, eq⟩ := image s base top valid
  refine ⟨out, ran, ?_⟩
  rw [eq]
  exact Checked.accepts_exact .winX64 env top (s.rsp + wordBytes + homeBytes) s.rcx
    (general s.regs) s.mem rfl rows entries

-- A NOP cannot replace the return. A different, well-formed MOV can
-- pass the decoder while saving the wrong logical owner.
private def nop : UInt8 := 0x90
private def returnByte := switch_win_code.length - (alignmentFill + 1)

theorem missing_return : decode (switch_win_code.set returnByte nop) = none := by
  decide +kernel

private def modRMOffset : Nat := 2
private def firstStoreModRM := reserve.length + (auxiliary .save).length + modRMOffset
private def r14ModRM : UInt8 := 0xb4
private def redirected := switch_win_code.set firstStoreModRM r14ModRM
private def corruptStores : List Transfer := ⟨r14Index, firstSpill⟩ :: layout.tail

theorem wrong_store (s : Entry) (base : Nat) (valid : Valid s base)
    (different : s.regs r14Index ≠ s.regs r15Index) :
    ∃ out, execute redirected s = some out ∧ readFrame out.mem base ≠ general s.regs := by
  have changed : decode redirected = some ⟨corruptStores, layout⟩ := by decide +kernel
  refine ⟨run s base ⟨corruptStores, layout⟩, ?_, ?_⟩
  · simp only [execute, changed, valid.entry, Nat.add_sub_cancel, Option.map_some]
  · intro eq
    have first := congrArg List.head? eq
    change some (saved corruptStores s base (base + firstSpill)) = some (s.regs r15Index) at first
    have far := valid.publishSave
    unfold disjoint frameBytes homeBytes wordBytes retOffset at far
    unfold firstSpill at first
    rw [saved, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left] at first
    exact different (Option.some.inj first)

end VesperProofs.EvidenceUnwind.Win64
