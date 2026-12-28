import CodegenCallEncoding

/-!
# From a checked word allocation to the RV64 heap-row simulation

The allocator uses a cursor measured in doublewords. A view may start in the
middle of a live allocation. Its extent, the pointer in the source slot and
the field offset are checked separately. A proof about an unbounded abstract
store alone cannot justify a physical address. The caller supplies the live
allocation, the frame layout and the slot-machine correspondence.
-/

namespace Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds

structure Block where
  start : Nat
  words : Nat
  deriving DecidableEq

/-- The subtraction is meaningful only after checking the cursor. -/
def reserve (capacity cursor count : Nat) : Option (Block × Nat) :=
  if cursor ≤ capacity ∧ count ≤ capacity - cursor then
    some (⟨cursor,count⟩, cursor + count)
  else none

theorem reserved {capacity cursor count next : Nat} {b : Block}
    (ok : reserve capacity cursor count = some (b,next)) :
    b.start = cursor ∧ b.words = count ∧ b.start + b.words = next ∧ next ≤ capacity := by
  unfold reserve at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl,rfl,by omega⟩
  · contradiction

theorem successive_disjoint {capacity cursor count next more last : Nat} {a b : Block}
    (x : reserve capacity cursor count = some (a,next))
    (y : reserve capacity next more = some (b,last)) :
    a.start + a.words ≤ b.start :=
  Nat.le_of_eq ((reserved x).2.2.1.trans (reserved y).1.symm)

structure View where
  skip : Nat
  words : Nat

/-- The source pointer is a word index. The last check also covers the
32-bit word offset admitted by the encoder, even on a larger heap. -/
def admits (block : Block) (view : View) (ptr off : Nat) : Bool :=
  decide (view.skip + view.words ≤ block.words ∧
    ptr = block.start + view.skip ∧ off < view.words ∧ off < 2^32)

theorem index_bound {fr : Frame} {cursor count next ptr off : Nat} {b : Block} {v : View}
    (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : admits b v ptr off = true) :
    b.start ≤ ptr + off ∧ ptr + off < next ∧ ptr + off < fr.heapWords ∧
    (off * 8) % 2^64 = off * 8 := by
  have bounds := reserved alloc
  simp only [admits, decide_eq_true_eq] at ok
  exact ⟨by omega, by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩

theorem physical_word {fr : Frame} {cursor count next ptr off : Nat} {b : Block} {v : View}
    (layout : fr.Ok) (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : admits b v ptr off = true) :
    let addr := fr.addr (.heap (ptr + off))
    addr % 8 = 0 ∧ 0 ≤ addr ∧ addr + 8 ≤ W ∧
    (addr + 8 ≤ fr.sp ∨ fr.sp + 8 * fr.words + 16 + 8 * fr.inWords ≤ addr) := by
  have bound := (index_bound alloc ok).2.2.1
  have fits := layout.heap_fits
  have apart := layout.apart
  simp only [Frame.addr]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The word layout of the ELF heap in the verified backend. The first
seven words are the global allocator state. -/
def heapWords : Nat := 67108864
def globals : Nat := 7

/-- The success branch of `lower.ves`'s `heap_alloc`. Checked additions
compute `GLOBALS + top` and `after = top + count`. The region guard compares
`after` with `HEAP_WORDS - GLOBALS`. For a live view the grade check entails
both the word-index and byte-displacement bounds. -/
theorem heap_alloc {fr : Frame} (size : fr.heapWords = heapWords) (top count : Nat)
    (limit : top + count ≤ heapWords - globals)
    (skip words off : Nat) (within : skip + words ≤ count) (field : off < words) :
    let b : Block := ⟨globals + top, count⟩
    let ptr := globals + top + skip
    reserve fr.heapWords (globals + top) count = some (b, globals + top + count) ∧
    admits b ⟨skip, words⟩ ptr off = true ∧ ptr + off < fr.heapWords ∧
    (off * 8) % 2^32 = off * 8 := by
  simp only [reserve, admits, size, heapWords, globals, decide_eq_true_eq] at *
  rw [ite_eq_left (by omega)]
  exact ⟨rfl, ⟨within,trivial,field,by omega⟩, by omega, Nat.mod_eq_of_lt (by omega)⟩

/-- The slot access and the machine register refer to the same checked view. -/
theorem heap_index {fr : Frame} {cursor count next off : Nat} {b : Block} {v : View}
    {m : Mach} (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : admits b v (m.reg .r1).toNat off = true) :
    HeapIdx fr (.ldh off) m ∧ HeapIdx fr (.sth off) m := by
  have bound := (index_bound alloc ok).2.2.1
  exact ⟨bound,bound⟩

def accepted (b : Block) (v : View) (st : Store) : Lir → Bool
  | .loadPtr _ p off _ | .storePtr p off _ => admits b v (enc (st (.slot p))).toNat off
  | _ => true

theorem row_bound {fr : Frame} {cursor count next : Nat} {b : Block} {v : View}
    {st : Store} {r : Lir}
    (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : accepted b v st r = true) : RowHeap fr r st := by
  cases r with
  | loadPtr _ p off _ | storePtr p off _ =>
    exact (index_bound (ptr := (enc (st (.slot p))).toNat) (off := off)
      (v := v) alloc ok).2.2.1
  | _ => trivial

theorem checked_heap_sequence {fr : Frame} {cursor count next : Nat} {b : Block} {v : View}
    {st : Store} {r : Lir} {m : Mach}
    (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : accepted b v st r = true) (related : Rel st m) :
    HeapOk fr (select r) m :=
  select_heapOk fr r st m related (row_bound alloc ok)

/-- Neither the selected instruction sequence nor the source row needs
an additional heap-index hypothesis after the two checks succeed. -/
theorem allocated_row_sim {cursor count next : Nat} {b : Block} {v : View}
    (r : Lir) (st : Store) (m : Mach) (s : St) (fr : Frame) (base : Int)
    (lab : Nat → Int) (hok : fr.Ok) (hn : FNegFlips) (hR : Rel st m) (hd : DataRow r)
    (ht : Typed r st) (hfit : ∀ i ∈ select r, Fits fr i)
    (alloc : reserve fr.heapWords cursor count = some (b,next))
    (ok : accepted b v st r = true) (hc : Corr fr false m s) (hp : s.pc = 0) :
    Sim (lirStep r st) (run (select r) m) ∧
      RSim fr base lab (flagL (select r) false) (code lab ((select r).flatMap emit)) s
        (run (select r) m) :=
  row_sim r st m s fr base lab hok hn hR hd ht hfit (row_bound alloc ok) hc hp

/-- Value flow of the two checked unsigned additions and the region
branch in `heap_alloc`. The inputs are word counts. The addition can trap
before the region comparison. -/
def checkedAllocation (top count : Nat) : Res (Int × Int) :=
  (checkedArith .add .u64 top globals).bind fun first =>
  (checkedArith .add .u64 top count).bind fun after =>
  if cond .gt after (heapWords - globals : Nat) then .abort .region else .ok (first, after)

theorem allocation_success {top count : Nat} {first after : Int}
    (ok : checkedAllocation top count = .ok (first, after)) :
    first = (top : Int) + globals ∧ after = (top : Int) + count ∧
    top + count ≤ heapWords - globals := by
  simp only [checkedAllocation, checkedArith, Res.bind_ite, Res.bind_ok,
    Res.bind_abort, cond, decide_eq_true_eq] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · cases ok
        exact ⟨rfl, rfl, by omega⟩
    · cases ok
  · cases ok

/-- Every heap access either addresses the reserved globals directly
or comes from a successful allocation. The pointer equality and the
live view are source properties. No target heap index occurs here. -/
inductive Origin (ptr : Int) (off : Nat) : Prop where
  | global (base : ptr = 0) (field : off < globals)
  | block (top count skip words : Nat) (first after : Int)
      (ok : checkedAllocation top count = .ok (first, after))
      (base : ptr = first + skip) (within : skip + words ≤ count) (field : off < words)

theorem Origin.bounded {ptr : Int} {off : Nat} (origin : Origin ptr off) :
    (enc ptr).toNat + off < heapWords ∧ off * 8 < 2^32 := by
  have bound : 0 ≤ ptr ∧ ptr + off < heapWords := by
    cases origin with
    | global base field => simp only [heapWords, globals] at *; omega
    | block top count skip words first after ok base within field =>
      have result := allocation_success ok
      simp only [heapWords, globals] at *
      omega
  have encoded : enc ptr = ptr := by
    apply Int.emod_eq_of_lt bound.1
    simp only [heapWords, W] at *
    omega
  rw [encoded]
  simp only [heapWords] at *
  omega

def access (st : Store) : Lir → Prop
  | .loadPtr _ p off _ | .storePtr p off _ => Origin (st (.slot p)) off
  | _ => True

theorem access_row {fr : Frame} (size : fr.heapWords = heapWords) {st : Store} {r : Lir}
    (ok : access st r) : RowHeap fr r st := by
  cases r with
  | loadPtr _ p off _ | storePtr p off _ =>
    change Origin (st (.slot p)) off at ok
    simp only [RowHeap, size]
    exact ok.bounded.1
  | _ => trivial

open Vesper.CodegenCallEncoding Vesper.CodegenFlowValidation.CallSummaries
open Vesper.CodegenFailScope.ScopedVariants (validateFrames)

/-- Successive rows may refer to different allocations and views. The
premise for a heap row is the origin of the pointer at that program point. -/
inductive Prefix (rows : List Lir) (fr : Frame) :
    Nat → Store → List Lir → Store → Prop where
  | nil : Prefix rows fr pc state [] state
  | cons : rows[pc]? = some row → DataRow row → lirStep row state = .ok nextStore →
      (∀ i ∈ select row, Fits fr i) → access state row →
      Prefix rows fr (pc + 1) nextStore suffix final →
      Prefix rows fr pc state (row :: suffix) final

theorem Prefix.checked {fr : Frame} (size : fr.heapWords = heapWords)
    (trace : Prefix rows fr pc source segment updated) :
    Rv64DataPrefix rows fr pc source segment updated := by
  induction trace with
  | nil => exact .nil
  | cons h data step fits origin _ ih => exact .cons h data step fits (access_row size origin) ih

/-- Discharge all heap-index premises for the compacted, scoped RV64
text. The fallthrough program counter and live frame header are preserved. -/
theorem checked_compacted_prefix
    (valid : validateFrames rows labels entries owner post certificate = true)
    (trace : Prefix rows fr pc source segment updated)
    (owned : owner pc = some active) (before : certificate.holds pc source)
    (stack : CheckedGuardedFrames rows labels owner certificate active frames)
    (size : fr.heapWords = heapWords) (frameOk : fr.Ok) (negFlips : FNegFlips)
    (state : St) (base : Int) (fallback : Nat → Int) (memory : Mach)
    (registers : Corr fr false memory state) (related : Rel source memory)
    (ready : PreviousSlotStoreAgrees (rv64CompactedPrior rows pc) memory)
    (atRow : state.pc = rv64ChunkOffset (compactSelectedRows rows) pc) :
    let stop := pc + segment.length
    ScopedFramePath rows labels scratch frames pc source stop updated ∧
    owner stop = some active ∧ certificate.holds stop updated ∧
    ∃ after final, Rel updated after ∧
      PreviousSlotStoreAgrees (rv64CompactedPrior rows stop) after ∧
      Steps base (rv64CompactedScopedText rows labels fallback) state final ∧
      final.pc = rv64ChunkOffset (compactSelectedRows rows) stop ∧
      Corr fr false after final ∧ FramePreserved fr state final :=
  checked_rv64_compacted_data_prefix valid (trace.checked size) owned before stack
    frameOk negFlips state base fallback memory registers related ready atRow

example : checkedAllocation (heapWords - globals) 1 = .abort .region := rfl
example : checkedAllocation (heapWords - globals - 1) 1 =
    .ok (heapWords - 1, heapWords - globals) := rfl
example : checkedAllocation 1 (2^64 - 1) = .abort .overflow := rfl

example : reserve 8 6 3 = none := by decide
example : admits ⟨3,5⟩ ⟨2,3⟩ 5 2 = true := by decide
example : admits ⟨3,5⟩ ⟨2,3⟩ 5 3 = false := by decide
example : admits ⟨3,5⟩ ⟨2,3⟩ 4 0 = false := by decide
example : admits ⟨0,2^30⟩ ⟨0,2^30⟩ 0 (2^29) = true := by decide
example : admits ⟨0,2^33⟩ ⟨0,2^33⟩ 0 (2^32) = false := by decide

end Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds

#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.successive_disjoint
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.physical_word
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.heap_alloc
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.heap_index
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.checked_heap_sequence
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.allocated_row_sim
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.allocation_success
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.Origin.bounded
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.access_row
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.Prefix.checked
#print axioms Vesper.VerifiedCodegen.Rv64.Sem.HeapBounds.checked_compacted_prefix
