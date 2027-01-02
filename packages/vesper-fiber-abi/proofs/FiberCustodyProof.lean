import FiberCustodyExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem serial_step (f : Fibers) :
    next_serial f = (f.serial + 1, {f with serial := f.serial + 1}) := by
  rfl

theorem scan_empty (n : Nat) (f : Fibers) (len : UInt64) :
    «$block_claim_idle_1$fuel» (m:=Option) (n+3) 0 f len = some (none,f) := by
  rfl

theorem scan_skip (n : Nat) (i len : UInt64) (f : Fibers) (row : Stack)
    (hne : i ≠ 0) (hread : f.idle[(i-1).toNat]? = some row) (hwrong : row.len ≠ len) :
    «$block_claim_idle_1$fuel» (m:=Option) (n+7) i f len =
      «$block_claim_idle_1$fuel» (m:=Option) n (i-1) f len := by
  simp only [«$block_claim_idle_1$fuel», bne_iff_ne,
    «$block_claim_idle_3$fuel», hread, «$block_claim_idle_7$fuel», hwrong, beq_iff_eq, ite_false,
    «$block_claim_idle_10$fuel», «$block_claim_idle_11$fuel», «$block_claim_idle_6$fuel», «$block_claim_idle_5$fuel»]
  rw [ite_eq_left hne]

theorem claim_middle (n : Nat) (i len : UInt64) (f : Fibers) (row last : Stack)
    (hne : i ≠ 0) (hread : f.idle[(i-1).toNat]? = some row) (hmatch : row.len = len)
    (hback : f.idle.back? = some last) (hslot : i-1 < f.idle.pop.size.toUInt64) :
    «$block_claim_idle_1$fuel» (m:=Option) (n+8) i f len =
      some (some row,{f with idle := f.idle.pop.setIfInBounds (i-1).toNat last}) := by
  simp only [«$block_claim_idle_1$fuel», bne_iff_ne, ite_true, «$block_claim_idle_3$fuel», hread,
    «$block_claim_idle_7$fuel», hmatch, BEq.rfl, «$block_claim_idle_9$fuel», hback,
    «$block_claim_idle_13$fuel», «$block_claim_idle_12$fuel», hslot, decide_true, «$block_claim_idle_16$fuel», «$block_claim_idle_18$fuel»]
  rw [ite_eq_left hne]
  rfl

theorem claim_last (n : Nat) (i len : UInt64) (f : Fibers) (row last : Stack)
    (hne : i ≠ 0) (hread : f.idle[(i-1).toNat]? = some row) (hmatch : row.len = len)
    (hback : f.idle.back? = some last) (hslot : ¬ i-1 < f.idle.pop.size.toUInt64) :
    «$block_claim_idle_1$fuel» (m:=Option) (n+8) i f len =
      some (some row,{f with idle := f.idle.pop}) := by
  simp only [«$block_claim_idle_1$fuel», bne_iff_ne, ite_true, «$block_claim_idle_3$fuel», hread,
    «$block_claim_idle_7$fuel», hmatch, BEq.rfl, «$block_claim_idle_9$fuel», hback,
    «$block_claim_idle_13$fuel», «$block_claim_idle_12$fuel», hslot, decide_false, «$block_claim_idle_17$fuel», «$block_claim_idle_18$fuel»]
  rw [ite_eq_left hne]
  rfl

def NoMatchChain (f : Fibers) (len : UInt64) : Nat → UInt64 → UInt64 → Prop
  | 0, i, j => i=j
  | n+1, i, j => i ≠ 0 ∧ ∃ row : Stack, f.idle[(i-1).toNat]? = some row ∧ row.len ≠ len ∧ NoMatchChain f len n (i-1) j

theorem skip_chain (f : Fibers) (len : UInt64) (n : Nat) (i j : UInt64) (fuel : Nat)
    (h : NoMatchChain f len n i j) :
    «$block_claim_idle_1$fuel» (m:=Option) (fuel + 7*n) i f len =
      «$block_claim_idle_1$fuel» (m:=Option) fuel j f len := by
  induction n generalizing i with
  | zero =>
    have he : i=j := h
    subst i
    simp
  | succ n ih =>
    rcases h with ⟨hne,row,hread,hwrong,htail⟩
    rw [show fuel + 7*(n+1) = (fuel + 7*n)+7 by omega, scan_skip _ _ _ _ row hne hread hwrong]
    exact ih (i-1) htail

theorem claim_no_match (f : Fibers) (len : UInt64) (n fuel : Nat)
    (h : NoMatchChain f len n f.idle.size.toUInt64 0) :
    «claim_idle$fuel» (m:=Option) ((fuel+3)+7*n+2) f len = some (none,f) := by
  simp only [«claim_idle$fuel», «$block_claim_idle_0$fuel»]
  rw [skip_chain f len n _ 0 (fuel+3) h]
  exact scan_empty fuel f len

theorem claim_first_hit_middle_after_suffix (f : Fibers) (len i : UInt64) (n fuel : Nat)
    (row last : Stack) (h : NoMatchChain f len n f.idle.size.toUInt64 i)
    (hne : i ≠ 0) (hread : f.idle[(i-1).toNat]? = some row) (hmatch : row.len = len)
    (hback : f.idle.back? = some last) (hslot : i-1 < f.idle.pop.size.toUInt64) :
    «claim_idle$fuel» (m:=Option) ((fuel+8)+7*n+2) f len =
      some (some row,{f with idle := f.idle.pop.setIfInBounds (i-1).toNat last}) := by
  simp only [«claim_idle$fuel», «$block_claim_idle_0$fuel»]
  rw [skip_chain f len n _ i (fuel+8) h]
  exact claim_middle fuel i len f row last hne hread hmatch hback hslot

theorem claim_first_hit_last_after_suffix (f : Fibers) (len i : UInt64) (n fuel : Nat)
    (row last : Stack) (h : NoMatchChain f len n f.idle.size.toUInt64 i)
    (hne : i ≠ 0) (hread : f.idle[(i-1).toNat]? = some row) (hmatch : row.len = len)
    (hback : f.idle.back? = some last) (hslot : ¬ i-1 < f.idle.pop.size.toUInt64) :
    «claim_idle$fuel» (m:=Option) ((fuel+8)+7*n+2) f len =
      some (some row,{f with idle := f.idle.pop}) := by
  simp only [«claim_idle$fuel», «$block_claim_idle_0$fuel»]
  rw [skip_chain f len n _ i (fuel+8) h]
  exact claim_last fuel i len f row last hne hread hmatch hback hslot

theorem record_hit (f : Fibers) (h : UInt64) (row : Record)
    (hrad : f.records[(index_of h).toNat]? = some row) (heq : row.handle = h) (hnz : h ≠ 0) :
    record_of f h = row := by
  simp [record_of, hrad, heq, hnz]

theorem record_stale (f : Fibers) (h : UInt64) (row : Record)
    (hrad : f.records[(index_of h).toNat]? = some row) (hne : row.handle ≠ h) :
    record_of f h = free_record := by
  simp [record_of, hrad, hne]

theorem record_miss (f : Fibers) (h : UInt64) (hrad : f.records[(index_of h).toNat]? = none) :
    record_of f h = free_record := by
  simp [record_of, hrad]

theorem record_zero (f : Fibers) : record_of f 0 = free_record := by
  cases hv : f.records[(index_of 0).toNat]? <;> simp [record_of,hv]

theorem evidence_read_hit (f : Fibers) (i : UInt64) (row : Evidence)
    (h : f.evidence[i.toNat]? = some row) :
    evidence_at f i = row := by
  simp [evidence_at,h]

theorem evidence_read_miss (f : Fibers) (i : UInt64)
    (h : f.evidence[i.toNat]? = none) :
    evidence_at f i = {handle:=0,header:=0,len:=0,shares:=0,freed:=true} := by
  simp [evidence_at,h]
theorem evidence_scan_done (n : Nat) (i count handle : UInt64) (f : Fibers) (h : ¬ i < count) :
    «$block_evidence_slot_of_1$fuel» (m:=Option) (n+2) i count f handle = some none := by
  simp [«$block_evidence_slot_of_1$fuel», «$block_evidence_slot_of_3$fuel»,h]

theorem evidence_scan_hit (n : Nat) (i count handle : UInt64) (f : Fibers) (row : Evidence)
    (h : i < count) (hread : f.evidence[i.toNat]? = some row) (heq : row.handle = handle)
    (hlive : row.freed = false) (hnz : handle ≠ 0) :
    «$block_evidence_slot_of_1$fuel» (m:=Option) (n+8) i count f handle = some (some i) := by
  simp only [«$block_evidence_slot_of_1$fuel», h, decide_true, ite_true, «$block_evidence_slot_of_2$fuel», hread,
    «$block_evidence_slot_of_5$fuel», heq, BEq.rfl, «$block_evidence_slot_of_7$fuel», hlive, Bool.not_false,
    «$block_evidence_slot_of_9$fuel», «$block_evidence_slot_of_10$fuel», «$block_evidence_slot_of_12$fuel»,
    bne_iff_ne, «$block_evidence_slot_of_13$fuel»]
  rw [ite_eq_left hnz]
  rfl

theorem evidence_scan_skip_freed (n : Nat) (i count handle : UInt64) (f : Fibers) (row : Evidence)
    (h : i < count) (hread : f.evidence[i.toNat]? = some row) (heq : row.handle = handle)
    (hfreed : row.freed = true) :
    «$block_evidence_slot_of_1$fuel» (m:=Option) (n+11) i count f handle =
      «$block_evidence_slot_of_1$fuel» (m:=Option) n (i+1) count f handle := by
  simp only [«$block_evidence_slot_of_1$fuel», h, decide_true, ite_true, «$block_evidence_slot_of_2$fuel», hread,
    «$block_evidence_slot_of_5$fuel», heq, BEq.rfl, «$block_evidence_slot_of_7$fuel», hfreed, Bool.not_true,
    «$block_evidence_slot_of_9$fuel», Bool.false_eq_true, ite_false, «$block_evidence_slot_of_11$fuel»,
    «$block_evidence_slot_of_12$fuel», «$block_evidence_slot_of_14$fuel», «$block_evidence_slot_of_15$fuel»,
    «$block_evidence_slot_of_4$fuel», «$block_evidence_slot_of_17$fuel»]

theorem evidence_scan_skip_wrong (n : Nat) (i count handle : UInt64) (f : Fibers) (row : Evidence)
    (h : i < count) (hread : f.evidence[i.toNat]? = some row) (hne : row.handle ≠ handle) :
    «$block_evidence_slot_of_1$fuel» (m:=Option) (n+11) i count f handle =
      «$block_evidence_slot_of_1$fuel» (m:=Option) n (i+1) count f handle := by
  simp only [«$block_evidence_slot_of_1$fuel», h, decide_true, ite_true, «$block_evidence_slot_of_2$fuel», hread,
    «$block_evidence_slot_of_5$fuel», beq_iff_eq, hne, ite_false, «$block_evidence_slot_of_8$fuel»,
    «$block_evidence_slot_of_9$fuel», Bool.false_eq_true, «$block_evidence_slot_of_11$fuel»,
    «$block_evidence_slot_of_12$fuel», «$block_evidence_slot_of_14$fuel», «$block_evidence_slot_of_15$fuel»,
    «$block_evidence_slot_of_4$fuel», «$block_evidence_slot_of_17$fuel»]

#print axioms serial_step
#print axioms scan_empty
#print axioms scan_skip
#print axioms claim_middle
#print axioms claim_last
#print axioms skip_chain
#print axioms claim_no_match
#print axioms claim_first_hit_middle_after_suffix
#print axioms claim_first_hit_last_after_suffix
#print axioms record_hit
#print axioms record_stale
#print axioms record_miss
#print axioms record_zero
#print axioms evidence_read_hit
#print axioms evidence_read_miss

#print axioms evidence_scan_done
#print axioms evidence_scan_hit
#print axioms evidence_scan_skip_freed
#print axioms evidence_scan_skip_wrong
