import Extract
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Vesper.LoopGraph

theorem packed_membership (sets : Array Bool) (ordinal count block : UInt64) :
    «holds» sets ordinal count block = (sets[(ordinal * count + block).toNat]?).getD false := by
  rfl

def edgeEnters (edges : Edges) (region : Array Bool) (block i : UInt64) : Bool :=
  («u64_at» edges.to i == block) && !(region[(«u64_at» edges.from i).toNat]?).getD false

-- A finite certificate of the first qualifying row or exhaustion. The
-- bound is supplied by the caller, not inferred from arbitrary graph bytes.
inductive EntryScan (edges : Edges) (region : Array Bool) (block bound : UInt64) :
    UInt64 → Bool → Nat → Prop
| endOfScan {i} (h : ¬ i < bound) : EntryScan edges region block bound i false 2
| hit {i} (h : i < bound) (matchRow : edgeEnters edges region block i = true) :
    EntryScan edges region block bound i true 5
| skip {i found cost} (h : i < bound) (miss : edgeEnters edges region block i = false)
    (rest : EntryScan edges region block bound (i+1) found cost) :
    EntryScan edges region block bound i found (cost+7)

theorem entry_scan (edges : Edges) (region : Array Bool) (block bound i : UInt64)
    (found : Bool) (cost : Nat) (cert : EntryScan edges region block bound i found cost) (fuel : Nat) :
    «$block_entered_outside_1$fuel» (m:=Option) (fuel+cost) i bound block edges region = some found := by
  induction cert with
  | endOfScan h =>
    simp [«$block_entered_outside_1$fuel», h]
  | @hit i h row =>
    unfold edgeEnters at row
    have he : «u64_at» edges.to i = block := by
      simp at row
      exact row.1
    have hr : (region[(«u64_at» edges.from i).toNat]?).getD false = false := by
      simp at row
      exact row.2
    have hr' : «Option::unwrap_or» (region[(«u64_at» edges.from i).toNat]?) false = false := hr
    simp [«$block_entered_outside_1$fuel», «$block_entered_outside_2$fuel», «$block_entered_outside_4$fuel», «$block_entered_outside_6$fuel», h, he, hr']
  | @skip i found cost h miss rest ih =>
    rw [show fuel+(cost+7)=(fuel+cost)+7 by omega]
    by_cases he : «u64_at» edges.to i = block
    · have hr : (region[(«u64_at» edges.from i).toNat]?).getD false = true := by
        simpa [edgeEnters, he] using miss
      have hr' : «Option::unwrap_or» (region[(«u64_at» edges.from i).toNat]?) false = true := hr
      simp [«$block_entered_outside_1$fuel», «$block_entered_outside_2$fuel», «$block_entered_outside_4$fuel», «$block_entered_outside_6$fuel», «$block_entered_outside_8$fuel», «$block_entered_outside_9$fuel», «$block_entered_outside_11$fuel», h, he, hr', ih]
    · simp [«$block_entered_outside_1$fuel», «$block_entered_outside_2$fuel», «$block_entered_outside_5$fuel», «$block_entered_outside_6$fuel», «$block_entered_outside_8$fuel», «$block_entered_outside_9$fuel», «$block_entered_outside_11$fuel», h, he, ih]

theorem external_entry (edges : Edges) (region : Array Bool) (block : UInt64)
    (found : Bool) (cost fuel : Nat)
    (cert : EntryScan edges region block edges.to.size.toUInt64 0 found cost) :
    «entered_outside$fuel» (m:=Option) (fuel+cost+2) edges region block = some found := by
  simpa [«entered_outside$fuel»] using entry_scan edges region block edges.to.size.toUInt64 0 found cost cert fuel

-- A certificate enumerates precisely the packed bits read by the count.
inductive CountScan (sets : Array Bool) (ordinal count bound : UInt64) :
    UInt64 → UInt64 → UInt64 → Nat → Prop
| done {i total} (h : ¬ i < bound) :
    CountScan sets ordinal count bound i total total 2
| step {i total result cost} (h : i < bound)
    (rest : CountScan sets ordinal count bound (i+1)
        (if «holds» sets ordinal count i then total+1 else total) result cost) :
    CountScan sets ordinal count bound i total result (cost+5)

theorem count_scan (sets : Array Bool) (ordinal count bound i total result : UInt64)
    (cost : Nat) (cert : CountScan sets ordinal count bound i total result cost) (fuel : Nat) :
    «$block_block_total_1$fuel» (m:=Option) (fuel+cost) i bound total count ordinal sets = some result := by
  induction cert with
  | done h =>
    simp [«$block_block_total_1$fuel», h]
  | @step i total result cost h rest ih =>
    rw [show fuel+(cost+5)=(fuel+cost)+5 by omega]
    cases hb : «holds» sets ordinal count i <;>
      simp [«$block_block_total_1$fuel», «$block_block_total_2$fuel», «$block_block_total_4$fuel», «$block_block_total_5$fuel», «$block_block_total_6$fuel», «$block_block_total_7$fuel», h, hb, «inc»] at ih ⊢ <;> exact ih

theorem packed_count (sets : Array Bool) (ordinal count result : UInt64)
    (cost fuel : Nat) (cert : CountScan sets ordinal count count 0 0 result cost) :
    «block_total$fuel» (m:=Option) (fuel+cost+2) sets ordinal count = some result := by
  simpa [«block_total$fuel»] using count_scan sets ordinal count count 0 0 result cost cert fuel

-- A certificate counts only present header flags before the desired ordinal.
inductive HeaderScan (headers : Array Bool) (bound target : UInt64) :
    UInt64 → UInt64 → UInt64 → Nat → Prop
| absent {i seen} (h : ¬ i < bound) : HeaderScan headers bound target i seen 18446744073709551615 2
| hit {i seen} (h : i < bound) (present : (headers[i.toNat]?).getD false = true) (same : seen=target) :
    HeaderScan headers bound target i seen i 4
| skipFalse {i seen result cost} (h : i < bound) (absent : (headers[i.toNat]?).getD false = false)
    (rest : HeaderScan headers bound target (i+1) seen result cost) :
    HeaderScan headers bound target i seen result (cost+5)
| skipTrue {i seen result cost} (h : i < bound) (present : (headers[i.toNat]?).getD false = true)
    (different : seen ≠ target) (rest : HeaderScan headers bound target (i+1) (seen+1) result cost) :
    HeaderScan headers bound target i seen result (cost+7)

theorem header_scan (headers : Array Bool) (bound target i seen result : UInt64)
    (cost : Nat) (cert : HeaderScan headers bound target i seen result cost) (fuel : Nat) :
    «$block_nth_header_1$fuel» (m:=Option) (fuel+cost) i bound seen headers target = some result := by
  induction cert with
  | absent h => simp [«$block_nth_header_1$fuel», h]
  | @hit i seen h p same =>
    have p' : «Option::unwrap_or» (headers[i.toNat]?) false = true := p
    simp [«$block_nth_header_1$fuel», «$block_nth_header_2$fuel», «$block_nth_header_4$fuel», h, p', same]
  | @skipFalse i seen result cost h a rest ih =>
    have a' : «Option::unwrap_or» (headers[i.toNat]?) false = false := a
    rw [show fuel+(cost+5)=(fuel+cost)+5 by omega]
    simp [«$block_nth_header_1$fuel», «$block_nth_header_2$fuel», «$block_nth_header_5$fuel», «$block_nth_header_6$fuel», «$block_nth_header_11$fuel», h, a', ih]
  | @skipTrue i seen result cost h p different rest ih =>
    have p' : «Option::unwrap_or» (headers[i.toNat]?) false = true := p
    rw [show fuel+(cost+7)=(fuel+cost)+7 by omega]
    simp [«$block_nth_header_1$fuel», «$block_nth_header_2$fuel», «$block_nth_header_4$fuel», «$block_nth_header_8$fuel», «$block_nth_header_9$fuel», «$block_nth_header_6$fuel», «$block_nth_header_11$fuel», h, p', different, «inc»] at ih ⊢
    exact ih

theorem numbered_header (headers : Array Bool) (target result : UInt64)
    (cost fuel : Nat) (cert : HeaderScan headers headers.size.toUInt64 target 0 0 result cost) :
    «nth_header$fuel» (m:=Option) (fuel+cost+2) headers target = some result := by
  simpa [«nth_header$fuel»] using header_scan headers headers.size.toUInt64 target 0 0 result cost cert fuel

#print axioms count_scan
#print axioms packed_count
#print axioms header_scan
#print axioms numbered_header
#print axioms packed_membership
#print axioms entry_scan
#print axioms external_entry
end Vesper.LoopGraph
