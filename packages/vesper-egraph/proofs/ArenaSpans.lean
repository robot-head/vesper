namespace Vesper.ArenaCorrespondence

def midpoint (lo hi : UInt64) := lo + ((hi - lo) >>> (1 : UInt64))

theorem step_empty (get : UInt64 → Option SpanKey) (s e : UInt32)
    (lo hi : UInt64) (r : UInt8) (h : hi ≤ lo) :
    search_step get s e ⟨lo, hi, r⟩ = none := by
  simp [search_step, Id.run, pure, h]

theorem step_get (get : UInt64 → Option SpanKey) (s e : UInt32)
    (lo hi : UInt64) (r : UInt8) (h : lo < hi) :
    search_step get s e ⟨lo, hi, r⟩ =
      match get (midpoint lo hi) with
      | none => none
      | some row =>
        if row.start = s ∧ row.end = e then some ⟨midpoint lo hi, midpoint lo hi, row.code⟩
        else if row.start < s ∨ row.start = s ∧ row.end < e then some ⟨midpoint lo hi + 1, hi, 0⟩
        else some ⟨lo, midpoint lo hi, 0⟩ := by
  have hne : ¬ hi ≤ lo := by simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
  simp [search_step, Id.run, pure, hne, midpoint]
  cases get (lo + ((hi - lo) >>> (1 : UInt64))) with
  | none => rfl
  | some row =>
    by_cases hs : row.start = s
    · by_cases he : row.end = e <;> simp [hs, he]
    · simp [hs]

theorem midpoint_bounds (lo hi : UInt64) (h : lo < hi) :
    lo ≤ midpoint lo hi ∧ midpoint lo hi < hi ∧
    (midpoint lo hi).toNat - lo.toNat ≤ (hi.toNat - lo.toNat) / 2 ∧
    hi.toNat - (midpoint lo hi + 1).toNat ≤ (hi.toNat - lo.toNat) / 2 ∧
    midpoint lo hi + 1 ≤ hi ∧ midpoint lo hi < midpoint lo hi + 1 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have lt := hi.toNat_lt
  have le : lo ≤ hi := UInt64.le_iff_toNat_le.mpr (by omega)
  have m : (midpoint lo hi).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
    rw [midpoint, UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ le,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    · rfl
    · change lo.toNat + (hi.toNat - lo.toNat) / 2 < 2^64
      omega
  have i : (midpoint lo hi + 1).toNat = (midpoint lo hi).toNat + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (midpoint lo hi).toNat + 1 < 2^64
      omega
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  omega

def SpanWitness (get : UInt64 → Option SpanKey) (lo hi : UInt64)
    (s e : UInt32) (v : UInt8) : Prop :=
  ∃ i, lo ≤ i ∧ i < hi ∧ get i = some ⟨s, e, v⟩

def SpanTable (get : UInt64 → Option SpanKey) (lo hi : UInt64) : Prop :=
  (∀ i, lo ≤ i → i < hi → ∃ row, get i = some row) ∧
    ∀ i j a b, lo ≤ i → i ≤ j → j < hi → get i = some a → get j = some b →
      a.start < b.start ∨ a.start = b.start ∧ a.end ≤ b.end

theorem hit_result (get : UInt64 → Option SpanKey) (s e : UInt32)
    (mid fuel : UInt64) (code : UInt8) :
    (span_search (search_step get s e) fuel ⟨mid, mid, code⟩).result = code := by
  rw [span_search]
  simp [Id.run, bind, pure, step_empty get s e mid mid code (by simp)]


private theorem restrict_table {get : UInt64 → Option SpanKey} {lo hi l u : UInt64}
    (t : SpanTable get lo hi) (hl : lo ≤ l) (hu : u ≤ hi) : SpanTable get l u := by
  constructor
  · exact fun i a b => t.1 i (UInt64.le_trans hl a) (UInt64.lt_of_lt_of_le b hu)
  · exact fun i j a b il ij ju => t.2 i j a b (UInt64.le_trans hl il) ij (UInt64.lt_of_lt_of_le ju hu)

private theorem widen_witness {get : UInt64 → Option SpanKey} {lo hi l u : UInt64}
    {s e : UInt32} {v : UInt8} (hl : lo ≤ l) (hu : u ≤ hi)
    (w : SpanWitness get l u s e v) : SpanWitness get lo hi s e v := by
  obtain ⟨i, il, iu, h⟩ := w
  exact ⟨i, UInt64.le_trans hl il, UInt64.lt_of_lt_of_le iu hu, h⟩

private theorem right_witness {get : UInt64 → Option SpanKey} {lo hi m : UInt64}
    {s e : UInt32} {v : UInt8} {row : SpanKey} (t : SpanTable get lo hi)
    (hm : m < hi) (g : get m = some row) (lt : row.start < s ∨ row.start = s ∧ row.end < e)
    (w : SpanWitness get lo hi s e v) : SpanWitness get (m + 1) hi s e v := by
  obtain ⟨i, il, iu, h⟩ := w
  refine ⟨i, ?_, iu, h⟩
  have mi : ¬ i ≤ m := by
    intro bad
    have order := t.2 i m _ _ il bad hm h g
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, ← UInt32.toNat_inj] at lt order
    omega
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one] at mi ⊢
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

private theorem left_witness {get : UInt64 → Option SpanKey} {lo hi m : UInt64}
    {s e : UInt32} {v : UInt8} {row : SpanKey} (t : SpanTable get lo hi)
    (hm : lo ≤ m) (g : get m = some row) (ne : ¬ (row.start = s ∧ row.end = e))
    (ge : ¬ (row.start < s ∨ row.start = s ∧ row.end < e))
    (w : SpanWitness get lo hi s e v) : SpanWitness get lo m s e v := by
  obtain ⟨i, il, iu, h⟩ := w
  refine ⟨i, il, ?_, h⟩
  by_cases bad : m ≤ i
  · have order := t.2 m i _ _ hm bad iu g h
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, ← UInt32.toNat_inj] at ne ge order
    omega
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at bad ⊢
    omega


def SpanAnswer (get : UInt64 → Option SpanKey) (lo hi : UInt64)
    (s e : UInt32) (v : UInt8) : Prop :=
  SpanWitness get lo hi s e v ∨
    (v = 0 ∧ (SpanTable get lo hi → ∀ z, ¬ SpanWitness get lo hi s e z))

private theorem full_answer {get : UInt64 → Option SpanKey} {lo hi l u : UInt64}
    {s e : UInt32} {v : UInt8} (hl : lo ≤ l) (hu : u ≤ hi)
    (keep : SpanTable get lo hi → ∀ z, SpanWitness get lo hi s e z → SpanWitness get l u s e z)
    (sub : SpanAnswer get l u s e v) : SpanAnswer get lo hi s e v := by
  rcases sub with w | ⟨zero, missing⟩
  · exact Or.inl (widen_witness hl hu w)
  · exact Or.inr ⟨zero, fun t z w => missing (restrict_table t hl hu) z (keep t z w)⟩

/-- The direct binary lookup equations, without a step budget or an
accumulator. A missing midpoint ends the search immediately. -/
def binaryLookup (get : UInt64 → Option SpanKey) (s e : UInt32) (lo hi : UInt64) : UInt8 :=
  if _empty : hi ≤ lo then 0
  else
    let mid := midpoint lo hi
    match get mid with
    | none => 0
    | some row =>
      if row.start = s ∧ row.end = e then row.code
      else if row.start < s ∨ row.start = s ∧ row.end < e then binaryLookup get s e (mid + 1) hi
      else binaryLookup get s e lo mid
termination_by hi.toNat - lo.toNat
decreasing_by
  all_goals
    have positive : lo < hi := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at _empty ⊢
      omega
    obtain ⟨_, _, left, right, _, _⟩ := midpoint_bounds lo hi positive
    have lt := UInt64.lt_iff_toNat_lt.mp positive
    omega

theorem span_binary_equation (get : UInt64 → Option SpanKey) (s e : UInt32)
    (lo hi fuel : UInt64) (bound : hi.toNat - lo.toNat < 2 ^ fuel.toNat) :
    (span_search (search_step get s e) fuel ⟨lo, hi, 0⟩).result = binaryLookup get s e lo hi := by
  generalize hn : fuel.toNat = n at *
  induction n generalizing lo hi fuel with
  | zero =>
    simp only [Nat.pow_zero] at bound
    have empty : hi ≤ lo := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [span_search, binaryLookup]
    simp [Id.run, bind, pure, step_empty get s e lo hi 0 empty, empty]
  | succ n ih =>
    rw [span_search, binaryLookup]
    by_cases empty : hi ≤ lo
    · simp [Id.run, bind, pure, step_empty get s e lo hi 0 empty, empty]
    have positive : lo < hi := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at empty ⊢
      omega
    have nz : fuel ≠ 0 := by
      intro eq
      simp [eq] at hn
    have dec : (fuel - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le]
      · simp [hn]
      · simp [UInt64.le_iff_toNat_le, hn]
    rw [Nat.pow_succ] at bound
    have small : (hi.toNat - lo.toNat) / 2 < 2 ^ n := by omega
    obtain ⟨_, _, left, right, _, _⟩ := midpoint_bounds lo hi positive
    cases g : get (midpoint lo hi) with
    | none => simp [Id.run, pure, bind, nz, empty, step_get get s e lo hi 0 positive, g]
    | some row =>
      by_cases hit : row.start = s ∧ row.end = e
      · simp [Id.run, pure, bind, nz, step_get get s e lo hi 0 positive, empty, g, hit, hit_result]
      by_cases earlier : row.start < s ∨ row.start = s ∧ row.end < e
      · simp [Id.run, pure, bind, nz, step_get get s e lo hi 0 positive, empty, g, hit, earlier]
        exact ih _ hi (fuel - 1) dec (Nat.lt_of_le_of_lt right small)
      · simp [Id.run, pure, bind, nz, step_get get s e lo hi 0 positive, empty, g, hit, earlier]
        exact ih lo _ (fuel - 1) dec (Nat.lt_of_le_of_lt left small)

/-- Even an unsorted, sparse or conflicting table follows the same
midpoint selection and stopping rule. -/
theorem binary_lookup_exact (get : UInt64 → Option SpanKey) (count : UInt64) (s e : UInt32) :
    span_code get count s e = binaryLookup get s e 0 count := by
  exact span_binary_equation get s e 0 count 64 (by simpa using count.toBitVec.isLt)


private theorem binary_answer (get : UInt64 → Option SpanKey) (s e : UInt32) (lo hi : UInt64) :
    SpanAnswer get lo hi s e (binaryLookup get s e lo hi) := by
  have nonempty : ∀ a b : UInt64, ¬ b ≤ a → a < b := by
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    omega
  fun_induction binaryLookup get s e lo hi
  case case1 lo hi empty =>
    refine Or.inr ⟨rfl, fun _ _ w => ?_⟩
    obtain ⟨i, il, iu, _⟩ := w
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at empty il iu
    omega
  case case2 lo hi h mid g =>
    obtain ⟨lm, mh, _⟩ := midpoint_bounds lo hi (nonempty lo hi h)
    refine Or.inr ⟨rfl, fun t => ?_⟩
    obtain ⟨row, impossible⟩ := t.1 mid lm mh
    simp [g] at impossible
  case case3 lo hi h mid row g hit =>
    obtain ⟨lm, mh, _⟩ := midpoint_bounds lo hi (nonempty lo hi h)
    exact Or.inl ⟨mid, lm, mh, by rw [g, ← hit.1, ← hit.2]⟩
  case case4 lo hi h mid row g ne earlier ih =>
    obtain ⟨lm, mh, _, _, _, mn⟩ := midpoint_bounds lo hi (nonempty lo hi h)
    exact full_answer (UInt64.le_trans lm (UInt64.le_of_lt mn)) (by simp)
      (fun t _ => right_witness t mh g earlier) ih
  case case5 lo hi h mid row g ne later ih =>
    obtain ⟨lm, mh, _⟩ := midpoint_bounds lo hi (nonempty lo hi h)
    exact full_answer (by simp) (UInt64.le_of_lt mh)
      (fun t _ => left_witness t lm g ne later) ih

theorem span_code_exact (get : UInt64 → Option SpanKey) (count : UInt64) (s e : UInt32) :
    SpanAnswer get 0 count s e (span_code get count s e) := by
  rw [binary_lookup_exact]
  exact binary_answer get s e 0 count


variable {α : Type}

theorem span_entry_exact (rows : Array α) (project : α → SpanKey) (i : UInt64) :
    span_entry rows project i = rows[i.toNat]?.map project := by
  simp [span_entry, Id.run, pure]
  cases rows[i.toNat]? <;> rfl

def SpanRows (rows : Array α) (project : α → SpanKey) (s e : UInt32) (v : UInt8) : Prop :=
  ∃ i : Nat, ∃ row, rows[i]? = some row ∧ project row = ⟨s, e, v⟩

def SortedSpans (rows : Array α) (project : α → SpanKey) : Prop :=
  ∀ (i j : Nat) a b, i ≤ j → rows[i]? = some a → rows[j]? = some b →
    (project a).start < (project b).start ∨
      (project a).start = (project b).start ∧ (project a).end ≤ (project b).end

private theorem array_witness (rows : Array α) (project : α → SpanKey)
    (s e : UInt32) (v : UInt8) (size : rows.size < 2^64) :
    SpanWitness (span_entry rows project) 0 rows.size.toUInt64 s e v ↔ SpanRows rows project s e v := by
  constructor
  · rintro ⟨i, _, _, g⟩
    rw [span_entry_exact, Option.map_eq_some_iff] at g
    exact ⟨i.toNat, g⟩
  · rintro ⟨i, row, h, v⟩
    have inside := Array.getElem?_eq_some_iff.mp h
    have small : i < 2^64 := Nat.lt_trans inside.1 size
    refine ⟨i.toUInt64, by simp, ?_, ?_⟩
    · simp [UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt size, inside.1]
    · simp [span_entry_exact, Nat.mod_eq_of_lt small, h, v]

private theorem array_table (rows : Array α) (project : α → SpanKey)
    (sorted : SortedSpans rows project) :
    SpanTable (span_entry rows project) 0 rows.size.toUInt64 := by
  constructor
  · intro i _ lt
    have inside : i.toNat < rows.size :=
      Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp lt) (by simp [Nat.mod_le])
    exact ⟨project rows[i.toNat], by simp [span_entry_exact, inside]⟩
  · intro i j a b _ ij _ ga gb
    rw [span_entry_exact, Option.map_eq_some_iff] at ga gb
    obtain ⟨x, ha, rfl⟩ := ga
    obtain ⟨y, hb, rfl⟩ := gb
    exact sorted i.toNat j.toNat x y (UInt64.le_iff_toNat_le.mp ij) ha hb

theorem span_rows_exact (rows : Array α) (project : α → SpanKey) (s e : UInt32)
    (size : rows.size < 2^64) :
    let result := span_code (span_entry rows project) rows.size.toUInt64 s e
    SpanRows rows project s e result ∨
      (result = 0 ∧ (SortedSpans rows project → ∀ z, ¬ SpanRows rows project s e z)) := by
  rcases span_code_exact (span_entry rows project) rows.size.toUInt64 s e with w | ⟨zero, missing⟩
  · exact Or.inl ((array_witness rows project s e _ size).mp w)
  · exact Or.inr ⟨zero, fun sorted z h =>
      missing (array_table rows project sorted) z ((array_witness rows project s e z size).mpr h)⟩


/-- A non-zero lookup always comes from a matching array element. This
direction needs no ordering, density or uniqueness assumption. -/
theorem stored_type_sound (rows : Array α) (project : α → SpanKey) (s e : UInt32)
    (v : UInt8) (nonzero : v ≠ 0)
    (h : span_code (span_entry rows project) rows.size.toUInt64 s e = v) :
    SpanRows rows project s e v := by
  have answer := span_code_exact (span_entry rows project) rows.size.toUInt64 s e
  rw [h] at answer
  rcases answer with ⟨i, _, _, g⟩ | ⟨zero, _⟩
  · rw [span_entry_exact, Option.map_eq_some_iff] at g
    exact ⟨i.toNat, g⟩
  · exact (nonzero zero).elim

/-- Repeated spans are permitted when they agree on the code. -/
theorem stored_type_exact (rows : Array α) (project : α → SpanKey)
    (s e : UInt32) (v : UInt8) (nonzero : v ≠ 0) (size : rows.size < 2^64)
    (sorted : SortedSpans rows project)
    (consistent : ∀ a b, SpanRows rows project s e a → SpanRows rows project s e b → a = b) :
    span_code (span_entry rows project) rows.size.toUInt64 s e = v ↔
      SpanRows rows project s e v := by
  refine ⟨stored_type_sound rows project s e v nonzero, fun w => ?_⟩
  rcases span_rows_exact rows project s e size with seen | ⟨_, missing⟩
  · exact consistent _ _ seen w
  · exact (missing sorted v w).elim



/-- A successful word operand lookup uses an actual matching type row
even if the type table is not sorted. -/
theorem stored_word_type (rows : Array α) (project : α → SpanKey)
    (node : NodeAt) (lit : LiteralAt) (tags : ArenaSyntax)
    (offsets : Array UInt64) (text : Array UInt8) (count : UInt64) (id : UInt32)
    (unary literal : UInt8) (word : UInt64) (nonzero : tags.word_type ≠ 0)
    (read : arena_checked_word node lit
        (span_code (span_entry rows project) rows.size.toUInt64) tags
        offsets text count id unary literal = some word) :
    SpanRows rows project (node id).start (node id).end tags.word_type := by
  exact stored_type_sound rows project _ _ _ nonzero ((checked_word_exact ..).mp read).2.1
end Vesper.ArenaCorrespondence
