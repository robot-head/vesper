import HandlerPartExtract
namespace Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def compareFields (table : Replaced) (path : Array UInt32) (part : Part) : Nat → UInt64 → Bool
  | 0, _ => true
  | n+1, i => (u32_at table.fields (part.start+i) == u32_at path i) &&
      compareFields table path part n (i+1)

theorem compare_loop (n extra budget : Nat) (i bound count : UInt64) (param : UInt32)
    (path : Array UInt32) (table : Replaced) (part : Part) (holds : Bool)
    (tail : Bool × Replaced) (hr : i.toNat+n = bound.toNat)
    (hc : ∀ f, budget ≤ f →
      «$block_add_part_4$fuel» (m := Option) f part.next count param path table = some tail) :
    «$block_add_part_9$fuel» (m := Option) (extra+5+5*n+budget) i bound part holds count param path table =
      some (if holds && compareFields table path part n i then (false,table) else tail) := by
  induction n generalizing i holds with
  | zero =>
    have h : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show extra+5+5*0+budget = (extra+budget)+5 by omega]
    cases holds <;> simp [«$block_add_part_9$fuel», h, «$block_add_part_11$fuel», «$block_add_part_16$fuel»,
      «$block_add_part_17$fuel», «$block_add_part_18$fuel», «$block_add_part_8$fuel», compareFields,
      hc (extra+budget) (by omega)]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show extra+5+5*(n+1)+budget = (extra+5+5*n+budget)+5 by omega]
    cases holds <;> simp [«$block_add_part_9$fuel», h, «$block_add_part_10$fuel», «$block_add_part_12$fuel»,
      «$block_add_part_13$fuel», «$block_add_part_14$fuel», «$block_add_part_15$fuel», ih (i+1) _ hi, compareFields]

def appendFields (path : Array UInt32) : Nat → UInt64 → Array UInt32 → Array UInt32
  | 0, _, a => a
  | n+1, i, a => appendFields path n (i+1) (a.push (u32_at path i))

def appendResult (table : Replaced) (param : UInt32) (start count : UInt64) : Bool × Replaced :=
  let parts := table.parts.push ⟨start,start+count,first_part table param⟩
  let idx := (UInt64.ofInt (Int.ofNat param.toNat)).toNat
  (decide (idx < table.first.size), {table with parts := parts, first := table.first.setIfInBounds idx parts.size.toUInt64})

theorem append_loop (n extra : Nat) (i bound start count : UInt64) (param : UInt32)
    (path : Array UInt32) (table : Replaced) (hr : i.toNat+n=bound.toNat) :
    «$block_add_part_21$fuel» (m := Option) (extra+2+3*n) i bound start count param path table =
      some (appendResult {table with fields := appendFields path n i table.fields} param start count) := by
  induction n generalizing i table with
  | zero =>
    have h : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [«$block_add_part_21$fuel», h, «$block_add_part_23$fuel», appendFields, appendResult]
  | succ n ih =>
    have h : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hi : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show extra+2+3*(n+1) = (extra+2+3*n)+3 by omega]
    simp [«$block_add_part_21$fuel», h, «$block_add_part_22$fuel», «$block_add_part_24$fuel», ih (i+1) _ hi, appendFields]

#print axioms compare_loop
#print axioms append_loop
def cappedCount (path : Array UInt32) : UInt64 :=
  if path.size.toUInt64 < 16 then path.size.toUInt64 else 16

def newPart (table : Replaced) (param : UInt32) (path : Array UInt32) (count : UInt64) :
    Bool × Replaced :=
  appendResult {table with fields := appendFields path count.toNat 0 table.fields}
    param table.fields.size.toUInt64 count

def prefixMatch (table : Replaced) (path : Array UInt32) (count : UInt64) (part : Part) : Bool :=
  decide (part.end-part.start ≤ count) &&
    compareFields table path part (part.end-part.start).toNat 0

def scanParts (table : Replaced) (param : UInt32) (path : Array UInt32) (count : UInt64) :
    Nat → UInt64 → Bool × Replaced
  | 0, _ => newPart table param path count
  | n+1, entry =>
    let p := part_at table entry
    if prefixMatch table path count p then (false,table)
    else scanParts table param path count n p.next

def validChain (table : Replaced) : Nat → UInt64 → Prop
  | 0, entry => entry=0
  | n+1, entry =>
    entry ≠ 0 ∧ entry.toNat ≤ table.parts.size ∧
      (part_at table entry).start ≤ (part_at table entry).end ∧
      (part_at table entry).end.toNat ≤ table.fields.size ∧
      (part_at table entry).end - (part_at table entry).start ≤ 16 ∧
      (part_at table entry).next < entry ∧ validChain table n (part_at table entry).next

def scanBudget (count : UInt64) (n : Nat) : Nat := 5+3*count.toNat+87*n

theorem scan_loop (n fuel : Nat) (entry count : UInt64) (param : UInt32) (path : Array UInt32) (table : Replaced)
    (hv : validChain table n entry) (hf : scanBudget count n ≤ fuel) :
    «$block_add_part_4$fuel» (m := Option) fuel entry count param path table =
      some (scanParts table param path count n entry) := by
  induction n generalizing entry fuel with
  | zero =>
    have he : entry = 0 := hv
    subst entry
    have hbase : 5+3*count.toNat ≤ fuel := by simpa [scanBudget] using hf
    let extra := fuel-(5+3*count.toNat)
    rw [show fuel = (extra+2+3*count.toNat)+3 by dsimp [extra]; omega]
    simp only [«$block_add_part_4$fuel», «$block_add_part_7$fuel», «$block_add_part_5$fuel»,
      bne_self_eq_false, Bool.false_eq_true, ite_false, scanParts, newPart]
    exact append_loop count.toNat extra 0 count table.fields.size.toUInt64 count param path table (by simp)
  | succ n ih =>
    obtain ⟨hne,_,_,_,hlen,_,hchain⟩ := hv
    let p := part_at table entry
    let k := (p.end-p.start).toNat
    have hk : k ≤ 16 := by
      dsimp [k,p]
      rw [UInt64.le_iff_toNat_le] at hlen
      exact hlen
    have hbase : scanBudget count n + 7 + 5*k ≤ fuel := by
      simp only [scanBudget, Nat.mul_succ] at hf ⊢
      omega
    let extra := fuel-(scanBudget count n+7+5*k)
    have hc : ∀ f, scanBudget count n ≤ f →
        «$block_add_part_4$fuel» (m := Option) f p.next count param path table =
          some (scanParts table param path count n p.next) := by
      intro f hf'
      exact ih f p.next hchain hf'
    rw [show fuel = (extra+5+5*k+scanBudget count n)+2 by dsimp [extra]; omega]
    simp only [«$block_add_part_4$fuel», bne_iff_ne.mpr hne, ite_true, «$block_add_part_6$fuel»,
      scanParts, prefixMatch]
    exact compare_loop k extra (scanBudget count n) 0 (p.end-p.start) count param path table p
      (decide (p.end-p.start ≤ count)) (scanParts table param path count n p.next) (by simp [k]) hc

theorem add_part_entry (n extra : Nat) (param : UInt32) (path : Array UInt32) (table : Replaced)
    (hv : validChain table n (first_part table param)) :
    «add_part$fuel» (m := Option) (extra+scanBudget (cappedCount path) n+4) table param path =
      some (scanParts table param path (cappedCount path) n (first_part table param)) := by
  simp only [«add_part$fuel», «$block_add_part_0$fuel»]
  by_cases h : path.size.toUInt64 < 16
  · simp only [h, decide_true, ite_true, «$block_add_part_1$fuel», «$block_add_part_3$fuel», cappedCount]
    apply scan_loop n
    · exact hv
    · omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, «$block_add_part_2$fuel», «$block_add_part_3$fuel», cappedCount]
    apply scan_loop n
    · exact hv
    · omega

#print axioms scan_loop
#print axioms add_part_entry

def anyPrefix (table : Replaced) (path : Array UInt32) (count : UInt64) : Nat → UInt64 → Bool
  | 0, _ => false
  | n+1, entry => prefixMatch table path count (part_at table entry) ||
    anyPrefix table path count n (part_at table entry).next

theorem scan_cases (table : Replaced) (param : UInt32) (path : Array UInt32) (count : UInt64) (n : Nat) (entry : UInt64) :
    scanParts table param path count n entry =
      if anyPrefix table path count n entry then (false,table) else newPart table param path count := by
  induction n generalizing entry with
  | zero => rfl
  | succ n ih =>
    simp only [scanParts, anyPrefix]
    by_cases h : prefixMatch table path count (part_at table entry) = true <;> simp [h, ih]

theorem compare_iff (table : Replaced) (path : Array UInt32) (part : Part) (n : Nat) (i : UInt64) :
    compareFields table path part n i = true ↔
      ∀ j, j < n →
        u32_at table.fields (part.start+(i+UInt64.ofNat j)) = u32_at path (i+UInt64.ofNat j) := by
  induction n generalizing i with
  | zero => simp [compareFields]
  | succ n ih =>
    simp only [compareFields, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h,htail⟩ j hj
      cases j with
      | zero => simpa using h
      | succ j =>
        simpa [Nat.succ_eq_add_one, UInt64.add_assoc, UInt64.add_comm] using htail j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.succ_eq_add_one, UInt64.add_assoc, UInt64.add_comm] using h (j+1) (by omega)

theorem prefix_match_iff (table : Replaced) (path : Array UInt32) (count : UInt64) (p : Part) :
    prefixMatch table path count p = true ↔
      p.end-p.start ≤ count ∧ ∀ j, j < (p.end-p.start).toNat →
        u32_at table.fields (p.start+UInt64.ofNat j) = u32_at path (UInt64.ofNat j) := by
  simp [prefixMatch, Bool.and_eq_true, compare_iff]

theorem append_size (path : Array UInt32) (n : Nat) (i : UInt64) (a : Array UInt32) :
    (appendFields path n i a).size = a.size+n := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    simp [appendFields, ih]; omega

theorem cap_bound (path : Array UInt32) (hs : path.size < 18446744073709551616) :
    (cappedCount path).toNat = min path.size 16 := by
  have ht : path.size.toUInt64.toNat = path.size := by
    change path.size % 18446744073709551616 = path.size
    exact Nat.mod_eq_of_lt hs
  by_cases h : path.size.toUInt64 < 16
  · rw [UInt64.lt_iff_toNat_lt, ht] at h
    change path.size < 16 at h
    have hu : path.size.toUInt64 < 16 := by rw [UInt64.lt_iff_toNat_lt, ht]; exact h
    simp [cappedCount, hu, ht, Nat.min_eq_left (by omega : path.size ≤ 16)]
  · have hn : ¬ path.size < 16 := by intro h'; apply h; rw [UInt64.lt_iff_toNat_lt, ht]; exact h'
    simp [cappedCount, h, Nat.min_eq_right (by omega : 16 ≤ path.size)]

theorem new_part_observation (table : Replaced) (param : UInt32) (path : Array UInt32) (count : UInt64)
    (hp : param.toNat < table.first.size) :
    (newPart table param path count).1 = true ∧
      (newPart table param path count).2.fields.size = table.fields.size+count.toNat ∧
      (newPart table param path count).2.parts =
        table.parts.push ⟨table.fields.size.toUInt64, table.fields.size.toUInt64+count,first_part table param⟩ ∧
      (newPart table param path count).2.heads = table.heads ∧
      (newPart table param path count).2.next = table.next ∧
      (newPart table param path count).2.first = table.first.setIfInBounds param.toNat (table.parts.size+1).toUInt64 := by
  have hi : (UInt64.ofInt (Int.ofNat param.toNat)).toNat = param.toNat := by
    have hb := param.toNat_lt
    change ((Int.ofNat param.toNat % 18446744073709551616).toNat) % 18446744073709551616 = param.toNat
    have hm : Int.ofNat param.toNat % (18446744073709551616 : Int) = Int.ofNat param.toNat :=
      Int.emod_eq_of_lt (Int.natCast_nonneg param.toNat) (Int.ofNat_lt.mpr (show param.toNat < 18446744073709551616 by omega))
    rw [hm]
    change param.toNat % 18446744073709551616 = param.toNat
    exact Nat.mod_eq_of_lt (by omega)
  simp only [newPart, appendResult, hi]
  simp [hp, append_size, first_part, «$block_first_part_0»]

#print axioms scan_cases
#print axioms compare_iff
#print axioms prefix_match_iff
#print axioms append_size
#print axioms cap_bound
#print axioms new_part_observation

def sampleTable (first : Array UInt64) (parts : Array Part) (fields : Array UInt32) : Replaced :=
  ⟨first,parts,fields,#[77],#[88]⟩

def observe (first : Array UInt64) (parts : Array Part) (fields : Array UInt32)
    (param : UInt32) (path : Array UInt32) :
    Option (Bool × Array UInt64 × Array UInt32 × Array UInt64) :=
  match «add_part$fuel» (m := Option) 600 (sampleTable first parts fields) param path with
  | none => none
  | some (news,t) =>
    let p := part_at t t.parts.size.toUInt64
    some (news,t.first,t.fields,#[t.parts.size.toUInt64,p.start,p.end,p.next])

theorem empty_append : observe #[0] #[] #[] 0 #[] =
    some (true,#[1],#[],#[1,0,0,0]) := by decide
theorem exact_duplicate : observe #[1] #[⟨0,2,0⟩] #[7,8] 0 #[7,8] =
    some (false,#[1],#[7,8],#[1,0,2,0]) := by decide
theorem existing_prefix : observe #[1] #[⟨0,1,0⟩] #[7] 0 #[7,9] =
    some (false,#[1],#[7],#[1,0,1,0]) := by decide
theorem different_append : observe #[1,0] #[⟨0,1,0⟩] #[7] 0 #[8,9] =
    some (true,#[2,0],#[7,8,9],#[2,1,3,1]) := by decide
theorem prior_longer : observe #[1] #[⟨0,2,0⟩] #[7,8] 0 #[7] =
    some (true,#[2],#[7,8,7],#[2,2,3,1]) := by decide
theorem older_match : observe #[2] #[⟨0,1,0⟩,⟨1,2,1⟩] #[7,8] 0 #[7,9] =
    some (false,#[2],#[7,8],#[2,1,2,1]) := by decide
theorem whole_root_match : observe #[1] #[⟨0,0,0⟩] #[] 0 #[7,8] =
    some (false,#[1],#[],#[1,0,0,0]) := by decide
theorem cap16 : observe #[0] #[] #[] 0 #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] =
    some (true,#[1],#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],#[1,0,16,0]) := by decide
theorem separate_param : observe #[1,0] #[⟨0,1,0⟩] #[7] 1 #[7] =
    some (true,#[1,2],#[7,7],#[2,1,2,0]) := by decide
#print axioms empty_append
#print axioms exact_duplicate
#print axioms existing_prefix
#print axioms different_append
#print axioms prior_longer
#print axioms older_match
#print axioms whole_root_match
#print axioms cap16
#print axioms separate_param

end Vesper

