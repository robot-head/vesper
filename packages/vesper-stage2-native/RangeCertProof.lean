import RangeCertExtract
open Vesper
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace RangeCert

def replayFuel : Nat := 4096
def maxWord : UInt64 := 18446744073709551615

theorem integer_u64 : is_integer 1 = true := by decide +kernel
theorem width_u64 : abi_width 1 = 64 := by decide +kernel
theorem unsigned_u64 : is_signed 1 = false := by decide +kernel
theorem mask_u64 : low_bits_mask 64 = maxWord := by decide +kernel

theorem literal_u64 (l : L) (pos : UInt64) :
    literal_bits l pos 1 =
      if «Program::op» l.program pos = 0 ∧ «Program::op» l.program (pos+2) = 0
      then some («Program::op» l.program (pos+1)) else none := by
  simp [literal_bits, integer_u64, width_u64, unsigned_u64, mask_u64, maxWord, Vesper.add, «$block_add_0»]
  split <;> simp_all
  split <;> simp_all
  all_goals try grind

abbrev outer (f : Nat) (l : L) (b : BlockRow) (lim value : UInt64) (facts : Array KnownLength) :=
  «$block_endpoint_1$fuel» (m := Option) f value lim b facts l
abbrev backward (f : Nat) (l : L) (b : BlockRow) (pos lim value : UInt64) (facts : Array KnownLength) :=
  «$block_endpoint_6$fuel» (m := Option) f pos false value lim b facts l
abbrev matched (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (inst : InstRow) (facts : Array KnownLength) :=
  «$block_endpoint_12$fuel» (m := Option) f pos inst b facts l

theorem outer_done (f : Nat) (l : L) (b : BlockRow) (lim value : UInt64) (facts : Array KnownLength)
    (h : ¬ b.i0 < lim) : outer (f+3) l b lim value facts = some none := by
  simp [outer, «$block_endpoint_1$fuel», h]

theorem outer_start (f : Nat) (l : L) (b : BlockRow) (lim value : UInt64) (facts : Array KnownLength)
    (h : b.i0 < lim) : outer (f+2) l b lim value facts = backward f l b lim lim value facts := by
  simp [outer, backward, «$block_endpoint_1$fuel», «$block_endpoint_3$fuel», h]

theorem backward_done (f : Nat) (l : L) (b : BlockRow) (pos lim value : UInt64) (facts : Array KnownLength)
    (h : ¬ b.i0 < pos) : backward (f+4) l b pos lim value facts = some none := by
  simp [backward, «$block_endpoint_6$fuel», «$block_endpoint_9$fuel», «$block_endpoint_7$fuel», h]

theorem backward_skip (f : Nat) (l : L) (b : BlockRow) (pos lim value : UInt64) (facts : Array KnownLength)
    (h : b.i0 < pos) (miss : w («Program::inst» l.program (pos-1)).dest ≠ value) :
    backward (f+3) l b pos lim value facts = backward f l b (pos-1) lim value facts := by
  simp [backward, «$block_endpoint_6$fuel», «$block_endpoint_8$fuel», «$block_endpoint_11$fuel», h, miss]

theorem backward_hit (f : Nat) (l : L) (b : BlockRow) (pos lim value : UInt64) (facts : Array KnownLength)
    (h : b.i0 < pos) (hit : w («Program::inst» l.program (pos-1)).dest = value) :
    backward (f+2) l b pos lim value facts =
      matched f l b (pos-1) («Program::inst» l.program (pos-1)) facts := by
  simp [backward, matched, «$block_endpoint_6$fuel», «$block_endpoint_8$fuel», h, hit]

theorem matched_wrong_kind (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : scalar_kind l i.ty ≠ 1) :
    matched (f+5) l b pos i facts = some none := by
  simp [matched, «$block_endpoint_12$fuel», «$block_endpoint_13$fuel», «$block_endpoint_15$fuel», «$block_endpoint_17$fuel», h]

theorem matched_fallible (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : scalar_kind l i.ty = 1) (hf : i.fallible ≠ 0) :
    matched (f+5) l b pos i facts = some none := by
  simp [matched, «$block_endpoint_12$fuel», «$block_endpoint_13$fuel», «$block_endpoint_16$fuel», «$block_endpoint_17$fuel», h, hf]

theorem matched_literal (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : scalar_kind l i.ty = 1) (hf : i.fallible = 0) (ho : i.op = 0) (hn : i.n = 3) :
    matched (f+9) l b pos i facts = some (literal_bits l i.a 1) := by
  simp [matched, «$block_endpoint_12$fuel», «$block_endpoint_13$fuel», «$block_endpoint_16$fuel», «$block_endpoint_17$fuel», «$block_endpoint_19$fuel», «$block_endpoint_20$fuel», «$block_endpoint_22$fuel», «$block_endpoint_24$fuel», h, hf, ho, hn]

theorem alias_resume (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength) (value : UInt64)
    (h : «immutable_source$fuel» (m := Option) (f+6) l b pos (n32 («Program::op» l.program i.a)) = some value)
    (nz : value ≠ maxWord) :
    «$block_endpoint_47$fuel» (m := Option) (f+7) pos i b facts l = outer f l b pos value facts := by
  have nz' : value ≠ (18446744073709551615 : UInt64) := nz
  simp [outer, «$block_endpoint_47$fuel», «$block_endpoint_51$fuel», «$block_endpoint_52$fuel», «$block_endpoint_7$fuel», «$block_endpoint_58$fuel», «$block_endpoint_59$fuel», «$block_endpoint_5$fuel», h, nz']

theorem alias_refuse (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : «immutable_source$fuel» (m := Option) (f+1) l b pos (n32 («Program::op» l.program i.a)) = some maxWord) :
    «$block_endpoint_47$fuel» (m := Option) (f+2) pos i b facts l = some none := by
  simp [«$block_endpoint_47$fuel», h, maxWord]

theorem alias_decreases (b : BlockRow) (pos : UInt64) (h : b.i0 < pos) : (pos-1).toNat < pos.toNat := by
  rw [UInt64.toNat_sub_of_le]
  · change pos.toNat - 1 < pos.toNat
    have h' := UInt64.lt_iff_toNat_lt.mp h; omega
  · rw [UInt64.le_iff_toNat_le]
    change 1 ≤ pos.toNat
    have h' := UInt64.lt_iff_toNat_lt.mp h; omega

theorem range_entry (f : Nat) (l : L) (b : BlockRow) (before : UInt64) (inst : InstRow) (facts : Array KnownLength)
    (a c : SequenceArgument) (lo hi : Option UInt64)
    (ha : sequence_argument l inst 1 = some a) (hc : sequence_argument l inst 2 = some c)
    (hl : «endpoint$fuel» (m := Option) (f+9) l b before a.value facts = some lo)
    (hh : «endpoint$fuel» (m := Option) (f+7) l b before c.value facts = some hi) :
    «proven_range$fuel» (m := Option) (f+12) l b before inst facts =
      some (match lo, hi with | some s, some e => if s ≤ e then some (StaticRange.mk s e) else none | _,_ => none) := by
  cases lo <;> cases hi <;> simp [«proven_range$fuel», ha, hc, hl, hh] <;> split <;> rfl

/-- A finite descending prefix ends at the latest matching definition,
or at the start of the block. No newer matching row can be skipped. -/
inductive DefinitionTrace (l : L) (b : BlockRow) (lim value : UInt64)
    (facts : Array KnownLength) : UInt64 → Option UInt64 → Nat → Prop
  | absent {pos} (h : ¬ b.i0 < pos) : DefinitionTrace l b lim value facts pos none 4
  | hit {pos result cost} (h : b.i0 < pos)
      (hm : w («Program::inst» l.program (pos-1)).dest = value)
      (he : matched cost l b (pos-1) («Program::inst» l.program (pos-1)) facts = some result) :
      DefinitionTrace l b lim value facts pos result (cost+2)
  | skip {pos result cost} (h : b.i0 < pos)
      (hm : w («Program::inst» l.program (pos-1)).dest ≠ value)
      (t : DefinitionTrace l b lim value facts (pos-1) result cost) :
      DefinitionTrace l b lim value facts pos result (cost+3)

theorem definition_trace {l b lim value facts pos result cost} (trace : DefinitionTrace l b lim value facts pos result cost) :
    backward cost l b pos lim value facts = some result := by
  induction trace with
  | absent h => exact backward_done 0 _ _ _ _ _ _ h
  | hit h hm he => rw [backward_hit _ _ _ _ _ _ _ h hm, he]
  | skip h hm t ih => rw [backward_skip _ _ _ _ _ _ _ h hm, ih]

theorem definition_entry {l b lim value facts result cost} (trace : DefinitionTrace l b lim value facts lim result cost)
    (h : b.i0 < lim) :
    «endpoint$fuel» (m := Option) ((cost+2)+2) l b lim value facts = some result := by
  change outer (cost+2) l b lim value facts = _
  rw [outer_start _ _ _ _ _ _ h, definition_trace trace]

abbrev lengthLoop (f : Nat) (l : L) (i : InstRow) (facts : Array KnownLength) (j bound : UInt64) :=
  «$block_endpoint_32$fuel» (m := Option) f j bound i facts l

theorem length_done (f : Nat) (l : L) (i : InstRow) (facts : Array KnownLength) (j bound : UInt64)
    (h : ¬ j < bound) : lengthLoop (f+2) l i facts j bound = some none := by
  simp [lengthLoop, «$block_endpoint_32$fuel», h]

theorem length_hit (f : Nat) (l : L) (i : InstRow) (facts : Array KnownLength) (j bound : UInt64) (fact : KnownLength)
    (h : j < bound) (hf : facts[j.toNat]? = some fact) (hd : fact.dest = i.dest) :
    lengthLoop (f+4) l i facts j bound = some (some fact.value) := by
  simp [lengthLoop, «$block_endpoint_32$fuel», «$block_endpoint_33$fuel», «$block_endpoint_36$fuel», h, hf, hd]

theorem length_skip (f : Nat) (l : L) (i : InstRow) (facts : Array KnownLength) (j bound : UInt64) (fact : KnownLength)
    (h : j < bound) (hf : facts[j.toNat]? = some fact) (hd : fact.dest ≠ i.dest) :
    lengthLoop (f+7) l i facts j bound = lengthLoop f l i facts (j+1) bound := by
  simp [lengthLoop, «$block_endpoint_32$fuel», «$block_endpoint_33$fuel», «$block_endpoint_36$fuel», «$block_endpoint_39$fuel», «$block_endpoint_40$fuel», «$block_endpoint_35$fuel», «$block_endpoint_42$fuel», h, hf, hd]

def lookupLength (i : InstRow) (facts : Array KnownLength) (j : UInt64) : Nat → Option UInt64
  | 0 => none
  | k+1 => match facts[j.toNat]? with
    | some fact => if fact.dest = i.dest then some fact.value else lookupLength i facts (j+1) k
    | none => lookupLength i facts (j+1) k

theorem length_scan (l : L) (i : InstRow) (facts : Array KnownLength) (j bound : UInt64) (k f : Nat)
    (hbound : j.toNat+k = bound.toNat)
    (present : ∀ v : UInt64, v < bound → ∃ fact, facts[v.toNat]? = some fact) :
    lengthLoop (f+4+7*k) l i facts j bound = some (lookupLength i facts j k) := by
  induction k generalizing j with
  | zero =>
    have h : ¬ j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simpa [lookupLength, Nat.add_assoc] using length_done (f+2) l i facts j bound h
  | succ k ih =>
    have h : j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨fact,hf⟩ := present j h
    by_cases hd : fact.dest = i.dest
    · rw [show f+4+7*(k+1) = (f+7*(k+1))+4 by omega, length_hit _ _ _ _ _ _ _ h hf hd]
      simp [lookupLength,hf,hd]
    · rw [show f+4+7*(k+1) = (f+4+7*k)+7 by omega, length_skip _ _ _ _ _ _ _ h hf hd]
      have hn : (j+1).toNat = j.toNat+1 := by
        rw [UInt64.toNat_add]
        have hb := bound.toNat_lt
        simp only [UInt64.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hb : (j+1).toNat+k = bound.toNat := by omega
      rw [ih (j+1) hb]
      simp [lookupLength,hf,hd]

theorem length_entry (l : L) (i : InstRow) (facts : Array KnownLength) (f : Nat) (h : facts.size < 2^64) :
    «$block_endpoint_29$fuel» (m := Option) ((f+4+7*facts.size)+1) i facts l =
      some (lookupLength i facts 0 facts.size) := by
  change lengthLoop (f+4+7*facts.size) l i facts 0 facts.size.toUInt64 = _
  apply length_scan
  · simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt h]
  · intro v hv
    rw [UInt64.lt_iff_toNat_lt] at hv
    simp [Nat.toUInt64, Nat.mod_eq_of_lt h] at hv
    exact ⟨facts[v.toNat], Array.getElem?_eq_getElem hv⟩

theorem duplicate_bind_refusal (f : Nat) (i bound source : UInt64) (inst : InstRow) (l : L) (name : UInt32)
    (h : source ≠ maxWord) :
    «$block_immutable_source_13$fuel» (m := Option) (f+2) i bound inst source l name = some maxWord := by
  have hn : source ≠ (18446744073709551615 : UInt64) := h
  simp [«$block_immutable_source_13$fuel», hn, maxWord]

theorem first_bind_recorded (f : Nat) (i bound : UInt64) (inst : InstRow) (l : L) (name : UInt32) :
    «$block_immutable_source_13$fuel» (m := Option) (f+5) i bound inst maxWord l name =
      «$block_immutable_source_1$fuel» (m := Option) f (i+1) bound («Program::op» l.program inst.a) l name := by
  simp [«$block_immutable_source_13$fuel», «$block_immutable_source_17$fuel», «$block_immutable_source_18$fuel», «$block_immutable_source_51$fuel», «$block_immutable_source_52$fuel», maxWord]

theorem alias_mutable_read_refused (f : Nat) (i bound pos endPos source : UInt64) (inst : InstRow) (l : L) (name : UInt32)
    (tag : «Program::tag» l.program pos = 1) (word : «Program::op» l.program pos = w name)
    (hpos : pos = inst.a) (hr : plain_read l inst = true) (hp : «Program::op» l.program (Vesper.add inst.a 2) = 1) :
    «$block_immutable_source_22$fuel» (m := Option) (f+10) i bound pos endPos inst source l name = some maxWord := by
  subst pos
  simp [«$block_immutable_source_22$fuel», «$block_immutable_source_24$fuel», «$block_immutable_source_26$fuel», «$block_immutable_source_27$fuel», «$block_immutable_source_30$fuel», «$block_immutable_source_32$fuel», «$block_immutable_source_33$fuel», «$block_immutable_source_35$fuel», «$block_immutable_source_29$fuel», tag, word, hr, hp, maxWord]

theorem alias_unshared_root_refused (f : Nat) (i bound pos endPos source : UInt64) (inst : InstRow) (l : L) (name : UInt32)
    (h : «shared_root$fuel» (m := Option) (f+2) l inst name pos = some false) :
    «$block_immutable_source_43$fuel» (m := Option) (f+3) i bound pos endPos inst source pos l name = some maxWord := by
  simp [«$block_immutable_source_43$fuel», «$block_immutable_source_45$fuel», h, maxWord]

theorem matched_length (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : scalar_kind l i.ty = 1) (hf : i.fallible = 0) (ho : i.op ≠ 0)
    (hs : sequence_op l i = some 3) :
    matched (f+10) l b pos i facts = «$block_endpoint_29$fuel» (m := Option) f i facts l := by
  simp [matched, «$block_endpoint_12$fuel», «$block_endpoint_13$fuel», «$block_endpoint_16$fuel», «$block_endpoint_17$fuel», «$block_endpoint_19$fuel», «$block_endpoint_20$fuel», «$block_endpoint_23$fuel», «$block_endpoint_24$fuel», «$block_endpoint_26$fuel», «$block_endpoint_27$fuel», h, hf, ho, hs]

theorem matched_alias_branch (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : scalar_kind l i.ty = 1) (hf : i.fallible = 0) (ho : i.op ≠ 0)
    (hs : sequence_op l i ≠ some 3) (hr : plain_read l i = true) (hp : «Program::op» l.program (Vesper.add i.a 2) ≠ 1) :
    matched (f+14) l b pos i facts = «$block_endpoint_47$fuel» (m := Option) f pos i b facts l := by
  simp [matched, «$block_endpoint_12$fuel», «$block_endpoint_13$fuel», «$block_endpoint_16$fuel», «$block_endpoint_17$fuel», «$block_endpoint_19$fuel», «$block_endpoint_20$fuel», «$block_endpoint_23$fuel», «$block_endpoint_24$fuel», «$block_endpoint_26$fuel», «$block_endpoint_27$fuel», «$block_endpoint_30$fuel», «$block_endpoint_31$fuel», «$block_endpoint_44$fuel», «$block_endpoint_46$fuel», h, hf, ho, hs, hr, hp]

theorem matched_alias_follow (f : Nat) (l : L) (b : BlockRow) (pos : UInt64) (i : InstRow) (facts : Array KnownLength) (value : UInt64)
    (h : scalar_kind l i.ty = 1) (hf : i.fallible = 0) (ho : i.op ≠ 0)
    (hs : sequence_op l i ≠ some 3) (hr : plain_read l i = true) (hp : «Program::op» l.program (Vesper.add i.a 2) ≠ 1)
    (bind : «immutable_source$fuel» (m := Option) (f+6) l b pos (n32 («Program::op» l.program i.a)) = some value)
    (nz : value ≠ maxWord) :
    matched ((f+7)+14) l b pos i facts = outer f l b pos value facts := by
  rw [matched_alias_branch _ _ _ _ _ _ h hf ho hs hr hp, alias_resume _ _ _ _ _ _ _ bind nz]

theorem range_missing_low (f : Nat) (l : L) (b : BlockRow) (before : UInt64) (i : InstRow) (facts : Array KnownLength)
    (h : sequence_argument l i 1 = none) :
    «proven_range$fuel» (m := Option) (f+3) l b before i facts = some none := by
  simp [«proven_range$fuel», h]

theorem range_missing_high (f : Nat) (l : L) (b : BlockRow) (before : UInt64) (i : InstRow) (facts : Array KnownLength)
    (a : SequenceArgument) (lo : Option UInt64)
    (ha : sequence_argument l i 1 = some a) (hh : sequence_argument l i 2 = none)
    (hl : «endpoint$fuel» (m := Option) (f+2) l b before a.value facts = some lo) :
    «proven_range$fuel» (m := Option) (f+5) l b before i facts = some none := by
  simp [«proven_range$fuel», ha, hh, hl]

theorem caller_bound_consequence (s e minimum length : UInt64)
    (order : s ≤ e) (caller : e ≤ minimum) (lengthFact : minimum ≤ length) :
    s ≤ length ∧ e ≤ length ∧ ∀ x : UInt64, s ≤ x → x < e → x < length := by
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
  constructor
  · omega
  constructor
  · omega
  · intro x hx he; omega

theorem observed_literal_pair : «case_observe$fuel» (m := Option) replayFuel 0 = some true := by decide +kernel
theorem observed_reverse : «case_observe$fuel» (m := Option) replayFuel 1 = some true := by decide +kernel
theorem observed_high_limb : «case_observe$fuel» (m := Option) replayFuel 2 = some true := by decide +kernel
theorem observed_wrong_kind : «case_observe$fuel» (m := Option) replayFuel 3 = some true := by decide +kernel
theorem observed_fallible : «case_observe$fuel» (m := Option) replayFuel 4 = some true := by decide +kernel
theorem observed_wrong_literal : «case_observe$fuel» (m := Option) replayFuel 5 = some true := by decide +kernel
theorem observed_future_definition : «case_observe$fuel» (m := Option) replayFuel 6 = some true := by decide +kernel
theorem observed_alias_chain : «case_observe$fuel» (m := Option) replayFuel 7 = some true := by decide +kernel
theorem observed_duplicate_binding : «case_observe$fuel» (m := Option) replayFuel 8 = some true := by decide +kernel
theorem observed_mutable_read : «case_observe$fuel» (m := Option) replayFuel 9 = some true := by decide +kernel
theorem observed_direct_write : «case_observe$fuel» (m := Option) replayFuel 10 = some true := by decide +kernel
theorem observed_shared_call : «case_observe$fuel» (m := Option) replayFuel 11 = some true := by decide +kernel
theorem observed_mutable_call : «case_observe$fuel» (m := Option) replayFuel 12 = some true := by decide +kernel
theorem observed_shared_sequence : «case_observe$fuel» (m := Option) replayFuel 13 = some true := by decide +kernel
theorem observed_tagged_other_name : «case_observe$fuel» (m := Option) replayFuel 14 = some true := by decide +kernel
theorem observed_mutable_alias : «case_observe$fuel» (m := Option) replayFuel 15 = some true := by decide +kernel
theorem observed_projected_alias : «case_observe$fuel» (m := Option) replayFuel 16 = some true := by decide +kernel
theorem observed_length_fact : «case_observe$fuel» (m := Option) replayFuel 17 = some true := by decide +kernel
theorem observed_length_missing : «case_observe$fuel» (m := Option) replayFuel 18 = some true := by decide +kernel
theorem observed_length_first_match : «case_observe$fuel» (m := Option) replayFuel 19 = some true := by decide +kernel
theorem observed_length_conflicting_first : «case_observe$fuel» (m := Option) replayFuel 20 = some true := by decide +kernel
theorem observed_low_tag : «case_observe$fuel» (m := Option) replayFuel 21 = some true := by decide +kernel
theorem observed_high_tag : «case_observe$fuel» (m := Option) replayFuel 22 = some true := by decide +kernel
theorem observed_short_arguments : «case_observe$fuel» (m := Option) replayFuel 23 = some true := by decide +kernel
theorem observed_max_empty : «case_observe$fuel» (m := Option) replayFuel 24 = some true := by decide +kernel
theorem observed_block_floor : «case_observe$fuel» (m := Option) replayFuel 25 = some true := by decide +kernel
theorem observed_latest_definition : «case_observe$fuel» (m := Option) replayFuel 26 = some true := by decide +kernel
theorem observed_source_offset_raw : «case_observe$fuel» (m := Option) replayFuel 27 = some true := by decide +kernel
theorem observed_no_binding : «case_observe$fuel» (m := Option) replayFuel 28 = some true := by decide +kernel
theorem observed_shared_read : «case_observe$fuel» (m := Option) replayFuel 29 = some true := by decide +kernel

end RangeCert

#print axioms RangeCert.integer_u64
#print axioms RangeCert.width_u64
#print axioms RangeCert.unsigned_u64
#print axioms RangeCert.mask_u64
#print axioms RangeCert.literal_u64
#print axioms RangeCert.outer_done
#print axioms RangeCert.outer_start
#print axioms RangeCert.backward_done
#print axioms RangeCert.backward_skip
#print axioms RangeCert.backward_hit
#print axioms RangeCert.matched_wrong_kind
#print axioms RangeCert.matched_fallible
#print axioms RangeCert.matched_literal
#print axioms RangeCert.alias_resume
#print axioms RangeCert.alias_refuse
#print axioms RangeCert.alias_decreases
#print axioms RangeCert.range_entry
#print axioms RangeCert.definition_trace
#print axioms RangeCert.definition_entry
#print axioms RangeCert.length_done
#print axioms RangeCert.length_hit
#print axioms RangeCert.length_skip
#print axioms RangeCert.length_scan
#print axioms RangeCert.length_entry
#print axioms RangeCert.duplicate_bind_refusal
#print axioms RangeCert.first_bind_recorded
#print axioms RangeCert.alias_mutable_read_refused
#print axioms RangeCert.alias_unshared_root_refused
#print axioms RangeCert.matched_length
#print axioms RangeCert.matched_alias_branch
#print axioms RangeCert.matched_alias_follow
#print axioms RangeCert.range_missing_low
#print axioms RangeCert.range_missing_high
#print axioms RangeCert.caller_bound_consequence
#print axioms RangeCert.observed_literal_pair
#print axioms RangeCert.observed_reverse
#print axioms RangeCert.observed_high_limb
#print axioms RangeCert.observed_wrong_kind
#print axioms RangeCert.observed_fallible
#print axioms RangeCert.observed_wrong_literal
#print axioms RangeCert.observed_future_definition
#print axioms RangeCert.observed_alias_chain
#print axioms RangeCert.observed_duplicate_binding
#print axioms RangeCert.observed_mutable_read
#print axioms RangeCert.observed_direct_write
#print axioms RangeCert.observed_shared_call
#print axioms RangeCert.observed_mutable_call
#print axioms RangeCert.observed_shared_sequence
#print axioms RangeCert.observed_tagged_other_name
#print axioms RangeCert.observed_mutable_alias
#print axioms RangeCert.observed_projected_alias
#print axioms RangeCert.observed_length_fact
#print axioms RangeCert.observed_length_missing
#print axioms RangeCert.observed_length_first_match
#print axioms RangeCert.observed_length_conflicting_first
#print axioms RangeCert.observed_low_tag
#print axioms RangeCert.observed_high_tag
#print axioms RangeCert.observed_short_arguments
#print axioms RangeCert.observed_max_empty
#print axioms RangeCert.observed_block_floor
#print axioms RangeCert.observed_latest_definition
#print axioms RangeCert.observed_source_offset_raw
#print axioms RangeCert.observed_no_binding
#print axioms RangeCert.observed_shared_read
