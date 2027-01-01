import BoxFlowExtract
open Vesper
set_option autoImplicit false

theorem value_slot (f : Flow) (id : UInt64) :
    «Flow::slot» f id = (f.values[id.toNat]?).getD 0 := by rfl

theorem move_unowned (f : Flow) (id : UInt64) (s : Owners)
    (h : «Flow::slot» f id = 0) : «Flow::move_value» f id s = (true,s) := by
  simp [«Flow::move_value», h]

theorem move_absent (f : Flow) (id : UInt64) (s : Owners)
    (h : «Flow::slot» f id ≠ 0) (hn : s.values &&& «Flow::slot» f id = 0) :
    «Flow::move_value» f id s = (false,s) := by
  simp [«Flow::move_value», h, hn]

theorem move_present (f : Flow) (id : UInt64) (s : Owners)
    (h : «Flow::slot» f id ≠ 0) (hn : s.values &&& «Flow::slot» f id ≠ 0) :
    «Flow::move_value» f id s = (true,{s with values := s.values ^^^ «Flow::slot» f id}) := by
  simp [«Flow::move_value», h, hn]

theorem define_present (f : Flow) (id : UInt64) (s : Owners)
    (h : s.values &&& «Flow::slot» f id ≠ 0) :
    «Flow::define» f id s = (false,s) := by
  simp [«Flow::define», h]

theorem define_absent (f : Flow) (id : UInt64) (s : Owners)
    (h : s.values &&& «Flow::slot» f id = 0) :
    «Flow::define» f id s = (true,{s with values := s.values ||| «Flow::slot» f id}) := by
  simp [«Flow::define», h]

theorem merge_missing (f : Flow) (b : UInt64) (s : Owners)
    (h : f.entries[b.toNat]? = none) :
    «Flow::merge» f b s = (false,f) := by
  simp [«Flow::merge», h]

theorem merge_existing (f : Flow) (b : UInt64) (s before : Owners)
    (h : f.entries[b.toNat]? = some (some before)) :
    «Flow::merge» f b s = ((before.locals == s.locals) && (before.values == s.values), f) := by
  simp [«Flow::merge», h]
  split <;> simp_all

theorem merge_new (f : Flow) (b : UInt64) (s : Owners)
    (h : f.entries[b.toNat]? = some none) (hb : b.toNat < f.entries.size) :
    «Flow::merge» f b s =
      (true,{f with pending := f.pending.push b, entries := f.entries.setIfInBounds b.toNat (some s)}) := by
  have he : f.entries[b.toNat] = none := by simpa [hb] using h
  simp [«Flow::merge», hb, he]

theorem empty_exact (s : Owners) :
    «Owners::empty» s = ((s.locals == 0) && (s.values == 0)) := by
  simp [«Owners::empty»]
  split <;> simp_all

theorem mask_full : «variant_mask» 64 = 0xffffffffffffffff := by decide +kernel

theorem mask_other (n : UInt64) (h : n ≠ 64) :
    «variant_mask» n = «block_bit» n - 1 := by
  simp [«variant_mask», h]

-- A finite certificate of the actual ordered search. Each skip consumes
-- the current observed miss; a terminal bound or a first hit stops it.
inductive Scan (f : Flow) (name : UInt32) (bound : UInt64) :
    UInt64 → Nat → Option UInt64 → Prop
  | done (i : UInt64) (h : ¬ i < bound) : Scan f name bound i 0 none
  | hit (i : UInt64) (h : i < bound) (matchName : f.locals[i.toNat]? = some name) :
      Scan f name bound i 0 (some i)
  | skip (i : UInt64) (n : Nat) (r : Option UInt64) (h : i < bound)
      (noMatch : f.locals[i.toNat]? ≠ some name)
      (tail : Scan f name bound (i + 1) n r) : Scan f name bound i (n + 1) r

theorem scan_read (f : Flow) (name : UInt32) (bound i : UInt64)
    (n : Nat) (r : Option UInt64) (plan : Scan f name bound i n r) (fuel : Nat) :
    «$block_Flow::local_bit_1$fuel» (m := Option) (fuel + 5*n + 6) i bound name f =
      some ((r.map «block_bit»).getD 0) := by
  induction plan with
  | done i h =>
    rw [«$block_Flow::local_bit_1$fuel»]
    simp [h]
  | hit i h matchName =>
    rw [«$block_Flow::local_bit_1$fuel»]
    simp [h, «$block_Flow::local_bit_2$fuel», matchName]
  | skip i n r h noMatch tail ih =>
    have hf : fuel + 5 * (n + 1) + 6 = (fuel + 5*n + 6) + 5 := by omega
    rw [hf, «$block_Flow::local_bit_1$fuel»]
    simp [h, «$block_Flow::local_bit_2$fuel», noMatch,
      «$block_Flow::local_bit_5$fuel», «$block_Flow::local_bit_6$fuel»,
      «$block_Flow::local_bit_8$fuel», ih]

def registered (f : Flow) (name : UInt32) (r : Option UInt64) : UInt64 × Flow :=
  match r with
  | some i => («block_bit» i,f)
  | none => if f.locals.size.toUInt64 ≥ 64 then (0,f) else
      («block_bit» f.locals.size.toUInt64, {f with locals := f.locals.push name})

theorem scan_admit (f : Flow) (name : UInt32) (bound i : UInt64)
    (n : Nat) (r : Option UInt64) (plan : Scan f name bound i n r) (fuel : Nat) :
    «$block_Flow::local_slot_1$fuel» (m := Option) (fuel + 5*n + 6) i bound name f =
      some (registered f name r) := by
  induction plan with
  | done i h =>
    rw [«$block_Flow::local_slot_1$fuel»]
    simp [h, registered]
    split <;> simp_all
  | hit i h matchName =>
    rw [«$block_Flow::local_slot_1$fuel»]
    simp [h, «$block_Flow::local_slot_2$fuel», matchName, registered]
  | skip i n r h noMatch tail ih =>
    have hf : fuel + 5 * (n + 1) + 6 = (fuel + 5*n + 6) + 5 := by omega
    rw [hf, «$block_Flow::local_slot_1$fuel»]
    simp [h, «$block_Flow::local_slot_2$fuel», noMatch,
      «$block_Flow::local_slot_5$fuel», «$block_Flow::local_slot_6$fuel»,
      «$block_Flow::local_slot_8$fuel», ih]

theorem lookup_exact (f : Flow) (name : UInt32) (n : Nat) (r : Option UInt64)
    (plan : Scan f name f.locals.size.toUInt64 0 n r) (fuel : Nat) :
    «Flow::local_bit$fuel» (m := Option) (fuel + 5*n + 8) f name =
      some ((r.map «block_bit»).getD 0) := by
  rw [«Flow::local_bit$fuel», «$block_Flow::local_bit_0$fuel»]
  exact scan_read f name _ 0 n r plan fuel

theorem admit_exact (f : Flow) (name : UInt32) (n : Nat) (r : Option UInt64)
    (plan : Scan f name f.locals.size.toUInt64 0 n r) (fuel : Nat) :
    «Flow::local_slot$fuel» (m := Option) (fuel + 5*n + 8) f name =
      some (registered f name r) := by
  rw [«Flow::local_slot$fuel», «$block_Flow::local_slot_0$fuel»]
  exact scan_admit f name _ 0 n r plan fuel

-- The source bind calls the same registration and copies back only locals.
-- The two outcomes share that registration, even when the bind fails.
theorem bind_denied (f : Flow) (name : UInt32) (s : Owners)
    (fuel : Nat) (b : UInt64) (g : Flow)
    (h : «Flow::local_slot$fuel» (m := Option) (fuel+4) f name = some (b,g))
    (deny : b = 0 ∨ s.locals &&& b ≠ 0) :
    «Flow::bind_local$fuel» (m := Option) (fuel+6) f name s =
      some (false, {f with locals := g.locals}, s) := by
  rw [«Flow::bind_local$fuel», «$block_Flow::bind_local_0$fuel»]
  simp only [h]
  rcases deny with z | taken
  · simp [z]
  · have nz : b ≠ 0 := by intro z; simp [z] at taken
    simp [nz, taken]

theorem bind_admitted (f : Flow) (name : UInt32) (s : Owners)
    (fuel : Nat) (b : UInt64) (g : Flow)
    (h : «Flow::local_slot$fuel» (m := Option) (fuel+4) f name = some (b,g))
    (nonzero : b ≠ 0) (free : s.locals &&& b = 0) :
    «Flow::bind_local$fuel» (m := Option) (fuel+6) f name s =
      some (true,{f with locals := g.locals},{s with locals := s.locals ||| b}) := by
  rw [«Flow::bind_local$fuel», «$block_Flow::bind_local_0$fuel»]
  simp [h, nonzero, free]

-- Word-index progress is nonwrapping for an index below a word bound.
theorem scan_next (i bound : UInt64) (h : i < bound) :
    (i+1).toNat = i.toNat+1 := by
  have hb := UInt64.toNat_lt bound
  change i.toNat < bound.toNat at h
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

-- Every finite word-bound scan has a certificate, without assuming its
-- answer. The measure decreases on precisely the emitted miss step.
theorem scan_exists (f : Flow) (name : UInt32) (bound i : UInt64) :
    ∃ n r, Scan f name bound i n r := by
  by_cases h : i < bound
  · by_cases hm : f.locals[i.toNat]? = some name
    · exact ⟨0, some i, Scan.hit i h hm⟩
    · obtain ⟨n,r,p⟩ := scan_exists f name bound (i+1)
      exact ⟨n+1,r,Scan.skip i n r h hm p⟩
  · exact ⟨0, none, Scan.done i h⟩
termination_by bound.toNat - i.toNat
decreasing_by
  rw [scan_next i bound h]
  change i.toNat < bound.toNat at h
  omega

theorem scan_result (f : Flow) (name : UInt32) (bound i : UInt64)
    (n : Nat) (r : Option UInt64) (p : Scan f name bound i n r) :
    match r with
    | none => ∀ k : UInt64, i.toNat ≤ k.toNat → k < bound → f.locals[k.toNat]? ≠ some name
    | some j => i.toNat ≤ j.toNat ∧ j < bound ∧ f.locals[j.toNat]? = some name ∧
        ∀ k : UInt64, i.toNat ≤ k.toNat → k.toNat < j.toNat → f.locals[k.toNat]? ≠ some name := by
  induction p with
  | done i h =>
    intro k hk hkb
    change k.toNat < bound.toNat at hkb
    change ¬ i.toNat < bound.toNat at h
    omega
  | hit i h hm =>
    refine ⟨Nat.le_refl _,h,hm,?_⟩
    intro k hk hki
    omega
  | skip i n r h noMatch tail ih =>
    have next := scan_next i bound h
    cases r with
    | none =>
      intro k hk hkb
      by_cases same : k.toNat = i.toNat
      · have eq : k = i := UInt64.toNat_inj.mp same
        simpa [eq] using noMatch
      · exact ih k (by omega) hkb
    | some j =>
      refine ⟨by omega,ih.2.1,ih.2.2.1,?_⟩
      intro k hk hkj
      by_cases same : k.toNat = i.toNat
      · have eq : k = i := UInt64.toNat_inj.mp same
        simpa [eq] using noMatch
      · exact ih.2.2.2 k (by omega) hkj

#print axioms value_slot
#print axioms move_unowned
#print axioms move_absent
#print axioms move_present
#print axioms define_present
#print axioms define_absent
#print axioms merge_missing
#print axioms merge_existing
#print axioms merge_new
#print axioms empty_exact
#print axioms mask_full
#print axioms mask_other
#print axioms scan_read
#print axioms scan_admit
#print axioms lookup_exact
#print axioms admit_exact
#print axioms bind_denied
#print axioms bind_admitted
#print axioms scan_next
#print axioms scan_exists
#print axioms scan_result
