import ArenaLifetimeExtract
namespace Vesper.ArenaLifetimeProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def resolvedModel (b : Book) (slot serial kind : UInt64) : Except Fault UInt64 :=
  if slot ≥ b.nslots ∨ sget b slot 0 ≠ serial then .error .Stale
  else if kind_of (sget b slot 6) ≠ kind then .error .Stale
  else if state_of (sget b slot 6) = 0 then .ok slot
  else if state_of (sget b slot 6) = 1 then .error .Moved
  else .error .Stale

theorem resolve_exact (b : Book) (slot serial kind : UInt64) :
    resolve b slot serial kind = resolvedModel b slot serial kind := by
  simp [resolve,resolvedModel,Id.run,pure]
  grind

theorem no_stale_handle (b : Book) (slot serial kind : UInt64)
    (h : slot ≥ b.nslots ∨ sget b slot 0 ≠ serial) :
    resolve b slot serial kind = .error .Stale := by
  rw [resolve_exact]
  simp [resolvedModel,h]

def markModel (b : Book) (serial i found : UInt64) : Nat → UInt64
  | 0 => found
  | n+1 => let found' := match b.marks[i.toNat]? with
               | some m => if m.serial = serial then i else found
               | none => found
           markModel b serial (i+1) found' n

theorem mark_scan (b : Book) (serial i bound found : UInt64) (n extra : Nat)
    (h : i.toNat+n = bound.toNat) :
    «$block_find_mark_1$fuel» (m := Option) (extra+3+7*n) i bound found b serial =
      some (markModel b serial i found n) := by
  induction n generalizing i found extra with
  | zero =>
    have hn : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_find_mark_1$fuel»,hn,markModel,pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hnext : (i+1).toNat+n = bound.toNat := by rw [hadd]; omega
    rw [show extra+3+7*(n+1) = (extra+3+7*n)+7 by omega, «$block_find_mark_1$fuel»]
    simp only [hlt,decide_true,ite_true, «$block_find_mark_2$fuel»,markModel]
    cases hm : b.marks[i.toNat]? with
    | none =>
      simp only [hm,«$block_find_mark_6$fuel»,«$block_find_mark_4$fuel»,«$block_find_mark_10$fuel»]
      rw [show extra+3+7*n+2 = extra+2+3+7*n by omega]
      exact ih (i+1) found (extra+2) hnext
    | some m =>
      simp only [hm,«$block_find_mark_5$fuel»,beq_iff_eq]
      by_cases he : m.serial = serial
      · simp only [he,ite_true,«$block_find_mark_7$fuel»,«$block_find_mark_9$fuel»,«$block_find_mark_4$fuel»,«$block_find_mark_10$fuel»]
        exact ih (i+1) i extra hnext
      · simp only [he,ite_false,«$block_find_mark_8$fuel»,«$block_find_mark_9$fuel»,«$block_find_mark_4$fuel»,«$block_find_mark_10$fuel»]
        exact ih (i+1) found extra hnext

theorem mark_entry (b : Book) (serial : UInt64) (extra : Nat)
    (hs : b.marks.size < 18446744073709551616) :
    «find_mark$fuel» (m := Option) (extra+5+7*b.marks.size) b serial =
      some (markModel b serial 0 18446744073709551615 b.marks.size) := by
  have hcast : (Nat.toUInt64 b.marks.size).toNat = b.marks.size := by simp [Nat.toUInt64,Nat.mod_eq_of_lt hs]
  rw [show extra+5+7*b.marks.size = (extra+3+7*b.marks.size)+2 by omega]
  simp only [«find_mark$fuel»,«$block_find_mark_0$fuel»]
  exact mark_scan b serial 0 (Nat.toUInt64 b.marks.size) 18446744073709551615 b.marks.size extra (by simp [hcast])

#print axioms resolve_exact
#print axioms no_stale_handle
#print axioms mark_scan
#print axioms mark_entry
def finalizeOne (b : Book) (i : UInt64) : Book :=
  let flags := sget b i 6
  if state_of flags = 0 then
    let addr := sget b i 8
    let fin := sget b i 7
    let edrop := sget b i 12
    let elen := sget b i 9
    let b' := if flag flags 16 then {b with live_linear := dec b.live_linear} else b
    let b' := if fin ≠ 0 then {b' with pending := b'.pending.push (.Finalize fin addr)} else b'
    if flag flags 32 && (edrop != 0) && decide (elen > 0) then
      {b' with pending := b'.pending.push (.DropElems edrop addr elen)}
    else b'
  else b

def finalizeScan (b : Book) (i floor : UInt64) : Nat → Book
  | 0 => (truncate_slots b floor).2
  | n+1 => finalizeScan (finalizeOne b (dec i)) (dec i) floor n

@[simp] theorem sget_debt (b : Book) (d i f : UInt64) :
    sget {b with live_linear := d} i f = sget b i f := rfl
@[simp] theorem sget_pending (b : Book) (p : Array Action) (i f : UInt64) :
    sget {b with pending := p} i f = sget b i f := rfl

theorem finalize_scan (b : Book) (i floor : UInt64) (n extra : Nat)
    (h : floor.toNat+n = i.toNat) :
    «$block_finalize_from_8$fuel» (m := Option) (extra+4+15*n) i b floor =
      some ((),finalizeScan b i floor n) := by
  induction n generalizing b i extra with
  | zero =>
    have hl : i ≤ floor := by rw [UInt64.le_iff_toNat_le]; omega
    simp [«$block_finalize_from_8$fuel»,hl,finalizeScan,truncate_slots,pure,Id.run]
  | succ n ih =>
    have hn : ¬i ≤ floor := by rw [UInt64.le_iff_toNat_le]; omega
    have hd : (dec i).toNat = i.toNat-1 := by
      simp [dec,Id.run,pure,UInt64.toNat_sub]
      have hb := i.toNat_lt
      omega
    have hnext : floor.toNat+n = (dec i).toNat := by rw [hd]; omega
    rw [show extra+4+15*(n+1) = (extra+4+15*n)+15 by omega,«$block_finalize_from_8$fuel»]
    simp only [hn,decide_false,ite_false,«$block_finalize_from_11$fuel»,«$block_finalize_from_12$fuel»,
      finalizeScan,finalizeOne,beq_iff_eq]
    by_cases hl : state_of (sget b (dec i) 6) = 0
    · rw [ite_eq_left hl, ite_eq_left hl]
      simp only [«$block_finalize_from_14$fuel»]
      by_cases hlin : flag (sget b (dec i) 6) 16 = true
      <;> simp only [hlin,ite_true,ite_false,«$block_finalize_from_17$fuel»,«$block_finalize_from_18$fuel»,
        «$block_finalize_from_19$fuel»,sget_debt,bne_iff_ne]
      all_goals
        by_cases hf : sget b (dec i) 7 ≠ 0
        <;> simp only [hf,ite_true,ite_false,«$block_finalize_from_20$fuel»,«$block_finalize_from_21$fuel»,
          «$block_finalize_from_22$fuel»,sget_pending,sget_debt]
        <;> by_cases he : flag (sget b (dec i) 6) 32 = true
        <;> simp only [he,ite_true,ite_false,«$block_finalize_from_23$fuel»,«$block_finalize_from_24$fuel»,
          «$block_finalize_from_25$fuel»,«$block_finalize_from_16$fuel»,sget_pending,sget_debt,bne_iff_ne]
      all_goals try (
        have he0 : flag (sget b (dec i) 6) 32 = false := by simpa using he
        simp only [he0,Bool.false_eq_true,ite_false,Bool.false_and,«$block_finalize_from_24$fuel»,«$block_finalize_from_25$fuel»,«$block_finalize_from_16$fuel»])
      all_goals try (
        have hl0 : flag (sget b (dec i) 6) 16 = false := by simpa using hlin
        simp only [hl0,Bool.false_eq_true,ite_false,«$block_finalize_from_18$fuel»,«$block_finalize_from_19$fuel»,sget_pending,sget_debt,bne_iff_ne,hf,ite_true,ite_false,
          «$block_finalize_from_20$fuel»,«$block_finalize_from_21$fuel»,«$block_finalize_from_22$fuel»,he,ite_true,ite_false,
          «$block_finalize_from_23$fuel»,«$block_finalize_from_24$fuel»,«$block_finalize_from_25$fuel»,«$block_finalize_from_16$fuel»])
      all_goals try (rw [show extra+4+15*n+4 = extra+4+4+15*n by omega]; exact ih _ _ (extra+4) hnext)
      all_goals
        by_cases hed : sget b (dec i) 12 ≠ 0
        <;> by_cases hlen : sget b (dec i) 9 > 0
        <;> simp [hed,hlen,he,hlin,hf,«$block_finalize_from_26$fuel»,«$block_finalize_from_27$fuel»,
          «$block_finalize_from_28$fuel»,«$block_finalize_from_29$fuel»,«$block_finalize_from_30$fuel»,
          «$block_finalize_from_31$fuel»,«$block_finalize_from_25$fuel»,«$block_finalize_from_16$fuel»,bne_iff_ne]
        <;> simp_all [sget,Id.run,pure]
        <;> first | exact ih _ _ extra (by omega) | (rw [show extra+4+15*n+4 = extra+4+4+15*n by omega]; exact ih _ _ (extra+4) (by omega))
    · simp only [hl,ite_false,«$block_finalize_from_15$fuel»,«$block_finalize_from_16$fuel»]
      rw [show extra+4+15*n+10 = extra+10+4+15*n by omega]
      exact ih b (dec i) (extra+10) hnext

#print axioms finalize_scan

def finalizeStart (b : Book) := if b.live_linear = 0 then b.finalize_end else b.nslots

def finalizeModel (b : Book) (floor : UInt64) : Book :=
  if b.nslots ≤ floor then b
  else finalizeScan b (finalizeStart b) floor ((finalizeStart b).toNat-floor.toNat)

theorem finalize_entry (b : Book) (floor : UInt64) (extra : Nat) :
    «finalize_from$fuel» (m := Option) (extra+10+15*((finalizeStart b).toNat-floor.toNat)) b floor =
      some ((),finalizeModel b floor) := by
  let n := (finalizeStart b).toNat-floor.toNat
  change «finalize_from$fuel» (m := Option) (extra+10+15*n) b floor = _
  rw [show extra+10+15*n = (extra+4+15*n)+6 by omega]
  simp only [«finalize_from$fuel»,«$block_finalize_from_0$fuel»,finalizeModel]
  by_cases hstop : b.nslots ≤ floor
  · simp [hstop,pure]
  · simp only [hstop,decide_false,ite_false,«$block_finalize_from_2$fuel»,«$block_finalize_from_3$fuel»,beq_iff_eq]
    by_cases hlin : b.live_linear = 0
    · simp only [hlin,ite_true,«$block_finalize_from_5$fuel»,«$block_finalize_from_7$fuel»,finalizeStart]
      by_cases hfloor : b.finalize_end ≤ floor
      · have hz : n = 0 := by
          dsimp [n,finalizeStart]
          simp [hlin,Nat.sub_eq_zero_of_le (UInt64.le_iff_toNat_le.mp hfloor)]
        simp [hz,hfloor,Nat.sub_eq_zero_of_le (UInt64.le_iff_toNat_le.mp hfloor),«$block_finalize_from_8$fuel»,finalizeScan,truncate_slots,Id.run,pure]
      · have hn : floor.toNat+n = b.finalize_end.toNat := by
          dsimp [n,finalizeStart]
          simp only [hlin,ite_true]
          have hlt : floor.toNat < b.finalize_end.toNat := by
            rw [UInt64.le_iff_toNat_le] at hfloor
            omega
          omega
        have he : n = b.finalize_end.toNat-floor.toNat := by simp [n,finalizeStart,hlin]
        rw [← he]
        exact finalize_scan b b.finalize_end floor n extra hn
    · simp only [hlin,ite_false,«$block_finalize_from_6$fuel»,«$block_finalize_from_7$fuel»,finalizeStart]
      have hn : floor.toNat+n = b.nslots.toNat := by
        dsimp [n,finalizeStart]
        simp only [hlin,ite_false]
        have hlt : floor.toNat < b.nslots.toNat := by
          rw [UInt64.le_iff_toNat_le] at hstop
          omega
        omega
      have he : n = b.nslots.toNat-floor.toNat := by simp [n,finalizeStart,hlin]
      rw [← he]
      exact finalize_scan b b.nslots floor n extra hn

#print axioms finalize_entry

def debtCount (b : Book) (i count : UInt64) : Nat → UInt64
  | 0 => count
  | n+1 =>
    let flags := sget b i 6
    debtCount b (i+1) (if state_of flags = 0 ∧ flag flags 16 = true then inc count else count) n

theorem debt_refusal_scan (b : Book) (record : Mark) (pos i bound floor count : UInt64)
    (n extra : Nat) (h : i.toNat+n = bound.toNat)
    (owed : debtCount b i count n > 0) :
    «$block_rewind_at_12$fuel» (m := Option) (extra+5+7*n) i bound record floor count b pos =
      some (.error (.Linear (debtCount b i count n)),b) := by
  induction n generalizing i count with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp only [debtCount] at owed
    simp [«$block_rewind_at_12$fuel»,hnot,debtCount,pure,owed]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      simp only [UInt64.toNat_one]
      have hb := bound.toNat_lt
      omega
    have hnext : (i+1).toNat+n = bound.toNat := by rw [hadd]; omega
    rw [show extra+5+7*(n+1) = (extra+5+7*n)+7 by omega,«$block_rewind_at_12$fuel»]
    simp only [hlt,decide_true,ite_true,«$block_rewind_at_13$fuel»,«$block_rewind_at_15$fuel»,
      «$block_rewind_at_16$fuel»,«$block_rewind_at_17$fuel»,«$block_rewind_at_18$fuel»,
      «$block_rewind_at_19$fuel»,«$block_rewind_at_20$fuel»,«$block_rewind_at_21$fuel»,beq_iff_eq,debtCount] at *
    by_cases hl : state_of (sget b i 6) = 0
    · simp only [hl,ite_true,true_and] at *
      by_cases hf : flag (sget b i 6) 16 = true
      · simp only [hf,ite_true] at *
        exact ih (i+1) (inc count) hnext owed
      · have hf0 : flag (sget b i 6) 16 = false := by simpa using hf
        simp only [hf0,Bool.false_eq_true,ite_false] at *
        exact ih (i+1) count hnext owed
    · simp only [hl,ite_false,false_and,Bool.false_eq_true] at *
      exact ih (i+1) count hnext owed

theorem rewind_debt_refusal (b : Book) (record : Mark) (pos serial : UInt64) (extra : Nat)
    (present : b.marks[pos.toNat]? = some record) (same : record.serial = serial)
    (live : b.live_linear ≠ 0) (hf : record.slot_len ≤ b.nslots)
    (owed : debtCount b record.slot_len 0 (b.nslots.toNat-record.slot_len.toNat) > 0) :
    «rewind_at$fuel» (m := Option) (extra+12+7*(b.nslots.toNat-record.slot_len.toNat)) b pos serial =
      some (.error (.Linear (debtCount b record.slot_len 0 (b.nslots.toNat-record.slot_len.toNat))),b) := by
  rw [show extra+12+7*(b.nslots.toNat-record.slot_len.toNat) =
      (extra+5+7*(b.nslots.toNat-record.slot_len.toNat))+7 by omega]
  simp only [«rewind_at$fuel»,«$block_rewind_at_0$fuel»,present,«$block_rewind_at_2$fuel»,
    «$block_rewind_at_1$fuel»,same,bne_iff_ne,ne_eq,eq_self,not_true_eq_false,ite_false,
    «$block_rewind_at_6$fuel»,«$block_rewind_at_7$fuel»,live,ite_true,«$block_rewind_at_9$fuel»]
  exact debt_refusal_scan b record pos record.slot_len b.nslots record.slot_len 0
    (b.nslots.toNat-record.slot_len.toNat) extra (by rw [UInt64.le_iff_toNat_le] at hf; omega) owed

#print axioms debt_refusal_scan
#print axioms rewind_debt_refusal

theorem finalize_one_storage (b : Book) (i : UInt64) :
    (finalizeOne b i).slots = b.slots ∧
    (finalizeOne b i).chunks = b.chunks ∧
    (finalizeOne b i).marks = b.marks ∧
    (finalizeOne b i).next_serial = b.next_serial ∧
    (finalizeOne b i).epoch = b.epoch := by
  simp only [finalizeOne]
  split <;> simp
  split <;> split <;> split <;> simp

theorem finalize_scan_storage (b : Book) (i floor : UInt64) (n : Nat) :
    (finalizeScan b i floor n).nslots = floor ∧
    (finalizeScan b i floor n).slots = b.slots ∧
    (finalizeScan b i floor n).chunks = b.chunks ∧
    (finalizeScan b i floor n).marks = b.marks ∧
    (finalizeScan b i floor n).next_serial = b.next_serial ∧
    (finalizeScan b i floor n).epoch = b.epoch := by
  induction n generalizing b i with
  | zero => simp [finalizeScan,truncate_slots,Id.run,pure]
  | succ n ih =>
    simp only [finalizeScan]
    obtain ⟨hn,hs,hc,hm,hserial,he⟩ := ih (finalizeOne b (dec i)) (dec i)
    obtain ⟨ss,sc,sm,sserial,se⟩ := finalize_one_storage b (dec i)
    exact ⟨hn,hs.trans ss,hc.trans sc,hm.trans sm,hserial.trans sserial,he.trans se⟩

theorem finalized_suffix_stale (b : Book) (i floor slot serial kind : UInt64) (n extra : Nat)
    (h : floor.toNat+n = i.toNat) (hslot : slot ≥ floor) :
    ∃ b', «$block_finalize_from_8$fuel» (m := Option) (extra+4+15*n) i b floor = some ((),b') ∧
      resolve b' slot serial kind = .error .Stale := by
  refine ⟨finalizeScan b i floor n, finalize_scan b i floor n extra h, ?_⟩
  apply no_stale_handle
  exact Or.inl (by rw [(finalize_scan_storage b i floor n).1]; exact hslot)

#print axioms finalize_one_storage
#print axioms finalize_scan_storage
#print axioms finalized_suffix_stale

def cfg : Cfg := ⟨64,64,128,8,8,4,0⟩
def empty : Book := book_new cfg
def marked : Book := (book_checkpoint empty).2
def alloc (b : Book) (kind fin : UInt64) (lin : Bool) (base cap : UInt64 := 0) :=
  let b := if cap = 0 then b else (push_chunk {b with reserved := b.reserved+cap} ⟨base,cap,16,0⟩).2
  let cursor := cursor_of b b.current
  let b := (set_cursor b b.current (cursor+8)).2
  let ((slot,serial,addr), b) := push_slot b b.current cursor cursor 8 8 (pack kind 0 lin false false) fin
  let b := if lin then {b with live_linear := b.live_linear+1} else b
  (Placed.Done slot serial addr (Nat.toUInt64 b.pending.size),b)
def first : Book := (alloc marked 1 11 false 4096 64).2
def twoMarks : Book := (book_checkpoint first).2
def debt : Book := (alloc twoMarks 1 22 true).2
def afterTake : Book := ((«book_take$fuel» (m := Option) 1500 debt 1 3).getD (.error .Stale,debt)).2
def reused : Book := (alloc afterTake 1 33 false).2
def committed : Book := ((«book_commit$fuel» (m := Option) 1500 reused 2).getD (.error .Stale,reused)).2
def afterRewind : Book := ((«region_rewind$fuel» (m := Option) 3000 committed 0).getD (.error .Stale,committed)).2
def emptyPending : Book := ((«book_take_pending$fuel» (m := Option) 1000 afterRewind).getD (#[],afterRewind)).2
def latest : Book := (alloc emptyPending 0 0 false).2
def resultView (r : Except Fault UInt64) : Array UInt64 :=
  match r with
  | .ok n => #[0,n]
  | .error .Stale => #[1]
  | .error (.Linear n) => #[2,n]
  | .error .Moved => #[3]
  | .error _ => #[4]
def actionView (a : Action) : Array UInt64 :=
  match a with
  | .Finalize fin addr => #[0,fin,addr]
  | .DropElems fin addr len => #[1,fin,addr,len]
  | .Release base cap align => #[2,base,cap,align]
def bookView (b : Book) :=
  (#[b.nslots,b.live_linear,b.epoch,b.finalize_end,b.current,b.reserved,b.next_serial],
   b.marks.map (fun (m : Mark) => #[m.serial,m.slot_len,m.chunk,m.cursor]), b.chunks,
   b.pending.map actionView)
def reg (b : Book) (serial : UInt64) :=
  («region_rewind$fuel» (m := Option) 3000 b serial).map (fun (r,b) => (resultView r,bookView b))
def storageRewind (b : Book) (serial : UInt64) :=
  («book_rewind$fuel» (m := Option) 3000 b serial).map (fun (r,b) => (resultView r,bookView b))
def taken (b : Book) (slot serial : UInt64) :=
  («book_take$fuel» (m := Option) 1500 b slot serial).map (fun (r,b) => (resultView r,bookView b))
def released (b : Book) (slot serial : UInt64) :=
  («book_release$fuel» (m := Option) 1500 b slot serial).map (fun (r,b) => (resultView r,bookView b))
def allocated (b : Book) (kind fin : UInt64) (lin : Bool) (base cap : UInt64 := 0) :=
  match (alloc b kind fin lin base cap).1 with
  | .Done slot serial addr pending => #[slot,serial,addr,pending]
  | _ => #[]

theorem initial_allocation : allocated marked 1 11 false 4096 64 = #[0,1,4096,0] := by decide +kernel
theorem debt_allocation : allocated twoMarks 1 22 true = #[1,3,4104,0] := by decide +kernel
theorem rewind_top_guard : reg debt 0 = some (#[1],bookView debt) := by decide +kernel
theorem live_debt_refused : reg debt 2 = some (#[2,1],bookView debt) := by decide +kernel
theorem storage_live_refused : storageRewind debt 0 = some (#[2,1],bookView debt) := by decide +kernel
theorem take_debt : (taken debt 1 3).map (fun (r,v) => (r,v.1)) =
    some (#[0,4104],#[1,0,0,1,0,64,4]) := by decide +kernel
theorem reused_serial : allocated afterTake 1 33 false = #[1,4,4104,0] := by decide +kernel
theorem old_handle_stale : resultView (resolve reused 1 3 1) = #[1] := by decide +kernel
theorem wrong_kind_stale : resultView (resolve reused 1 4 0) = #[1] := by decide +kernel
theorem new_handle_live : resultView (resolve reused 1 4 1) = #[0,1] := by decide +kernel
theorem full_reverse_rewind : reg committed 0 =
    some (#[0,2],(#[0,0,1,0,0,64,5],#[],#[4096,64,16,0],#[#[0,33,4104],#[0,11,4096]])) := by decide +kernel
theorem storage_discards_marks : storageRewind reused 0 =
    some (#[0,2],(#[0,0,1,0,0,64,5],#[],#[4096,64,16,0],#[#[0,33,4104],#[0,11,4096]])) := by decide +kernel
theorem rewind_removes_old_range : (book_try_range afterRewind 0 1 1).isNone = true := by decide +kernel
theorem new_after_rewind : allocated emptyPending 0 0 false = #[0,5,4096,0] := by decide +kernel
theorem new_serial_not_old : resultView (resolve latest 0 1 0) = #[1] := by decide +kernel
theorem release_reclaims : (released latest 0 5).map (fun (r,v) => (r,v.1,v.2.2.1)) =
    some (#[0,0],#[0,0,1,0,0,64,6],#[4096,64,16,0]) := by decide +kernel
theorem repeated_release_refused :
    (let b := ((«book_release$fuel» (m := Option) 1500 latest 0 5).getD (.error .Stale,latest)).2
    released b 0 5) = some (#[1],(#[0,0,1,0,0,64,6],#[],#[4096,64,16,0],#[])) := by decide +kernel
theorem mark_reuse_stale : reg latest 0 = some (#[1],bookView latest) := by decide +kernel
theorem reset_debt_refused :
    («book_reset$fuel» (m := Option) 3000 debt).map (fun (r,b) => (resultView r,bookView b)) =
    some (#[2,1],bookView debt) := by decide +kernel
theorem finish_abandons :
    («book_finish$fuel» (m := Option) 3000 debt).map (fun (r,b) => (r,bookView b)) =
    some (1,(#[0,0,0,0,0,0,4],#[],#[],#[#[0,22,4104],#[0,11,4096],#[2,4096,64,16]])) := by decide +kernel

#print axioms initial_allocation
#print axioms debt_allocation
#print axioms rewind_top_guard
#print axioms live_debt_refused
#print axioms storage_live_refused
#print axioms take_debt
#print axioms reused_serial
#print axioms old_handle_stale
#print axioms wrong_kind_stale
#print axioms new_handle_live
#print axioms full_reverse_rewind
#print axioms storage_discards_marks
#print axioms rewind_removes_old_range
#print axioms new_after_rewind
#print axioms new_serial_not_old
#print axioms release_reclaims
#print axioms repeated_release_refused
#print axioms mark_reuse_stale
#print axioms reset_debt_refused
#print axioms finish_abandons
end Vesper.ArenaLifetimeProof
