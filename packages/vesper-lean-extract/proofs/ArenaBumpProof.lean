import ArenaBumpExtract
open Vesper
namespace ArenaBumpProof
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

def blocked (b : Book) (size align : UInt64) : Prop :=
  b.nchunks ≤ b.current ∨ b.pending.size.toUInt64 ≠ 0 ∨
  size > (9223372036854775807 : UInt64) ∨ b.cfg.max_allocations ≤ b.nslots ∨
  b.next_serial = (18446744073709551615 : UInt64) ∨ is_pow2 align = false ∨
  align > b.cfg.max_align

def activeChunk (b : Book) : Chunk :=
  ⟨«Option::unwrap_or» (b.chunks[(b.current * 4 + 0).toNat]?) 0,
    «Option::unwrap_or» (b.chunks[(b.current * 4 + 1).toNat]?) 0, 0,
    «Option::unwrap_or» (b.chunks[(b.current * 4 + 3).toNat]?) 0⟩

theorem no_current (b : Book) (size align kind : UInt64)
    (h : b.nchunks ≤ b.current) :
    book_try_alloc b size align kind = (none, b) := by
  change (if decide (b.nchunks ≤ b.current) then «$block_book_try_alloc_1» align b kind size
    else «$block_book_try_alloc_2» align b kind size) = _
  simp only [h, decide_true, ite_true]

  rfl

theorem guard0 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (decide (b.nchunks ≤ b.current)) = test) : book_try_alloc b size align kind =
      if test then (none, b) else «$block_book_try_alloc_2» align b kind size := by
  change (if decide (b.nchunks ≤ b.current) then «$block_book_try_alloc_1» align b kind size else «$block_book_try_alloc_2» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem guard1 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (!(b.pending.size.toUInt64 == 0)) = test) : «$block_book_try_alloc_2» align b kind size =
      if test then (none, b) else «$block_book_try_alloc_5» align b kind size := by
  change (if !(b.pending.size.toUInt64 == 0) then «$block_book_try_alloc_4» align b kind size else «$block_book_try_alloc_5» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem guard2 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (decide (size > (9223372036854775807 : UInt64))) = test) : «$block_book_try_alloc_5» align b kind size =
      if test then (none, b) else «$block_book_try_alloc_8» align b kind size := by
  change (if decide (size > (9223372036854775807 : UInt64)) then «$block_book_try_alloc_7» align b kind size else «$block_book_try_alloc_8» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem guard3 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (decide (b.cfg.max_allocations ≤ b.nslots)) = test) : «$block_book_try_alloc_8» align b kind size =
      if test then (none, b) else «$block_book_try_alloc_11» align b kind size := by
  change (if decide (b.cfg.max_allocations ≤ b.nslots) then «$block_book_try_alloc_10» align b kind size else «$block_book_try_alloc_11» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem guard4 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (b.next_serial == (18446744073709551615 : UInt64)) = test) : «$block_book_try_alloc_11» align b kind size =
      if test then (none, b) else «$block_book_try_alloc_14» align b kind size := by
  change (if b.next_serial == (18446744073709551615 : UInt64) then «$block_book_try_alloc_13» align b kind size else «$block_book_try_alloc_14» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem guard6 (b : Book) (size align kind : UInt64) (test : Bool)
    (h : (decide (align > b.cfg.max_align)) = test) : «$block_book_try_alloc_17» align b kind size =
      if test then (none, b) else «$block_book_try_alloc_20» align b kind size := by
  change (if decide (align > b.cfg.max_align) then «$block_book_try_alloc_19» b else «$block_book_try_alloc_20» align b kind size) = _
  calc
    _ = (if test then _ else _) := congrArg (fun c : Bool => if c then _ else _) h
    _ = _ := by cases test <;> rfl

theorem fit_dispatch (b : Book) (size align kind : UInt64) :
    «$block_book_try_alloc_21» align b kind size =
      if fit (activeChunk b) size align == (18446744073709551615 : UInt64)
      then (none, b)
      else «$block_book_try_alloc_25» b.current (b.current * 4) (activeChunk b).base
        (activeChunk b).cursor (fit (activeChunk b) size align) align b kind size := by
  change (if fit (activeChunk b) size align == (18446744073709551615 : UInt64)
    then «$block_book_try_alloc_23» b
    else «$block_book_try_alloc_24» b.current (b.current * 4) (activeChunk b).base
      (activeChunk b).cursor (fit (activeChunk b) size align) align b kind size) = _
  cases h : (fit (activeChunk b) size align == (18446744073709551615 : UInt64)) <;> rfl

theorem fit_overflow_at (c : Chunk) (size align : UInt64)
    (h : add_overflows c.base c.cursor = true) :
    fit c size align = 18446744073709551615 := by
  change (if add_overflows c.base c.cursor then _ else _) = _
  simp only [h, ite_true]
  rfl
theorem push_metadata (b : Book) (chunk chunk_base prior start len align flags : UInt64) :
    let r := push_slot_at b chunk chunk_base prior start len align flags 0
    r.1 = (b.nslots, b.next_serial, chunk_base + start) ∧
    r.2.next_serial = b.next_serial + 1 ∧ r.2.nslots = b.nslots + 1 ∧
    r.2.finalize_end = b.finalize_end ∧ r.2.chunks = b.chunks ∧
    r.2.pending = b.pending ∧ r.2.reserved = b.reserved ∧ r.2.epoch = b.epoch := by
  simp only [push_slot_at, «$block_push_slot_at_0», «$block_push_slot_at_1», «$block_push_slot_at_2», «$block_push_slot_at_3», «$block_push_slot_at_4», «$block_push_slot_at_5», «$block_push_slot_at_6», «$block_push_slot_at_7», «$block_push_slot_at_8», «$block_push_slot_at_9», «$block_push_slot_at_10», «$block_push_slot_at_11», «$block_push_slot_at_12», Id.run, pure, inc, «$block_inc_0»]
  have hf : ((0 : UInt64) != 0) = false := by decide
  simp only [hf, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> (try split) <;> (repeat' constructor)

theorem fast_commit_metadata (b : Book) (size align kind start : UInt64) :
    let r := «$block_book_try_alloc_25» b.current (b.current * 4) (activeChunk b).base
      (activeChunk b).cursor start align b kind size
    r.1 = some ⟨(activeChunk b).base + start, b.nslots, b.next_serial⟩ ∧
    r.2.next_serial = b.next_serial + 1 ∧ r.2.nslots = b.nslots + 1 ∧
    r.2.finalize_end = b.finalize_end ∧
    r.2.chunks = b.chunks.setIfInBounds (b.current * 4 + 3).toNat (start + size) ∧
    r.2.pending = b.pending ∧ r.2.reserved = b.reserved ∧ r.2.epoch = b.epoch := by
  let b' := { b with chunks := b.chunks.setIfInBounds (b.current * 4 + 3).toNat (start + size) }
  have h := push_metadata b' b.current (activeChunk b).base (activeChunk b).cursor start size align
    (pack kind 0 false false false)
  unfold «$block_book_try_alloc_25»
  change _ at h
  simp only [Id.run, pure]
  generalize hr : push_slot_at b' b.current (activeChunk b).base (activeChunk b).cursor start size align
    (pack kind 0 false false false) 0 = r at h
  rcases r with ⟨⟨a, s, d⟩, q⟩
  rcases h with ⟨hkey, hs, hn, hf, hc, hp, hr', he⟩
  change (a, s, d) = (b.nslots, b.next_serial, (activeChunk b).base + start) at hkey
  simp only [Prod.mk.injEq] at hkey
  rcases hkey with ⟨ha, hs', hd⟩
  simp only [ha, hs', hd, hs, hn, hf, and_self]
  exact ⟨trivial, hs, hn, hf, trivial⟩

def cfg : Cfg := ⟨64,64,128,8,8,4,0⟩
def baseBook : Book := (push_chunk (book_new cfg) ⟨4096,64,8,3⟩).2
def words (b : Book) : Array UInt64 :=
  #[b.nslots,b.next_serial,b.finalize_end,b.live_linear,b.pending.size.toUInt64,
    b.reserved,b.epoch,cursor_of b 0]
def resultWords (r : Option Bump × Book) : Array UInt64 :=
  match r.1 with
  | none => #[0] ++ words r.2
  | some x => #[1,x.slot,x.serial,x.addr] ++ words r.2 ++ r.2.slots

def freshObs := resultWords (book_try_alloc baseBook 8 8 0)
def reuseBook : Book :=
  { baseBook with slots := #[99,0,0,0,8,8,2,0,4096,5,8,1,9], next_serial := 100 }
def reuseObs := resultWords (book_try_alloc reuseBook 8 8 1)
def failObs (b : Book) (size align : UInt64) := resultWords (book_try_alloc b size align 0)
def fullBook : Book := {baseBook with cfg := {cfg with max_allocations := 0}}
def pendingBook : Book := {baseBook with pending := #[Action.Release 7 8 8]}
def serialBook : Book := {baseBook with next_serial := 18446744073709551615}

theorem fresh_control : freshObs =
    #[1,0,0,4104,1,1,0,0,0,0,0,16,0,0,3,8,8,8,0,0,4104,0,0,0,0] := by decide +kernel
theorem reuse_control : reuseObs =
    #[1,0,100,4104,1,101,0,0,0,0,0,16,100,0,3,8,8,8,1,0,4104,0,0,0,0] := by decide +kernel
theorem pending_control : failObs pendingBook 8 8 = #[0] ++ words pendingBook := by decide +kernel
theorem full_control : failObs fullBook 8 8 = #[0] ++ words fullBook := by decide +kernel
theorem serial_control : failObs serialBook 8 8 = #[0] ++ words serialBook := by decide +kernel
theorem align_control : failObs baseBook 8 3 = #[0] ++ words baseBook := by decide +kernel
theorem large_align_control : failObs baseBook 8 16 = #[0] ++ words baseBook := by decide +kernel
theorem size_control : failObs baseBook 9223372036854775808 8 = #[0] ++ words baseBook := by decide +kernel
theorem fit_control : failObs baseBook 57 8 = #[0] ++ words baseBook := by decide +kernel
theorem absent_control : failObs (book_new cfg) 8 8 = #[0] ++ words (book_new cfg) := by decide +kernel

def pendingAccepted : Bool := (book_try_alloc pendingBook 8 8 0).1.isSome
def serialAccepted : Bool := (book_try_alloc serialBook 8 8 0).1.isSome
def freshCursor : UInt64 := cursor_of (book_try_alloc baseBook 8 8 0).2 0
def reusedElen : UInt64 := sget (book_try_alloc reuseBook 8 8 1).2 0 9
def freshSerialNext : UInt64 := (book_try_alloc baseBook 8 8 0).2.next_serial
def exactFitAccepted : Bool := (book_try_alloc baseBook 56 8 0).1.isSome

theorem pending_rejected : pendingAccepted = false := by decide +kernel
theorem serial_rejected : serialAccepted = false := by decide +kernel
theorem cursor_updated : freshCursor = 16 := by decide +kernel
theorem recycled_elem_zero : reusedElen = 0 := by decide +kernel
theorem fresh_serial_increment : freshSerialNext = 1 := by decide +kernel
theorem exact_fit_accepted : exactFitAccepted = true := by decide +kernel

#print axioms no_current
#print axioms guard0
#print axioms guard1
#print axioms guard2
#print axioms guard3
#print axioms guard4
#print axioms guard6
#print axioms fit_dispatch
#print axioms fit_overflow_at
#print axioms push_metadata
#print axioms fast_commit_metadata
#print axioms fresh_control
#print axioms reuse_control
#print axioms pending_control
#print axioms full_control
#print axioms serial_control
#print axioms align_control
#print axioms large_align_control
#print axioms size_control
#print axioms fit_control
#print axioms absent_control
#print axioms pending_rejected
#print axioms serial_rejected
#print axioms cursor_updated
#print axioms recycled_elem_zero
#print axioms fresh_serial_increment
#print axioms exact_fit_accepted
end ArenaBumpProof
