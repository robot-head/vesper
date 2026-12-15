namespace Vesper.ModalCorrespondence

def escrow_lookup (rows : Array EscrowView) (key missing : UInt32) : UInt32 :=
  view_source rows (last_match (fun i => view_matches rows i key) rows.size.toUInt64) missing

theorem escrow_receiver (callee base : UInt32) :
    call_place true callee base = base ∧ call_place false callee base = callee := by
  constructor <;> rfl

theorem escrow_match_exact (rows : Array EscrowView) (key : UInt32)
    (i : UInt64) (inside : i.toNat < rows.size) :
    view_matches rows i key = true ↔ rows[i.toNat].name = key := by
  simp [view_matches, Id.run, pure, Array.getElem?_eq_getElem inside]

/-- The last lexical binding decides the alias, including a non-view shadow. -/
theorem escrow_lookup_exact (rows : Array EscrowView) (key missing : UInt32) (small : rows.size < 2 ^ 64) :
    (escrow_lookup rows key missing = missing ∧ ∀ i : Fin rows.size, rows[i].name ≠ key) ∨
    ∃ i : Fin rows.size, escrow_lookup rows key missing = rows[i].source ∧ rows[i].name = key ∧
      ∀ j : Fin rows.size, i.val < j.val → rows[j].name ≠ key := by
  have n : rows.size.toUInt64.toNat = rows.size := Nat.mod_eq_of_lt small
  have lift (i : Fin rows.size) : i.val.toUInt64.toNat = i.val :=
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt small)
  have found (i : Fin rows.size) :
      view_matches rows i.val.toUInt64 key = true ↔ rows[i].name = key := by
    rw [escrow_match_exact _ _ _ (by rw [lift]; exact i.isLt)]
    simp [lift]
  have spec := last_match_exact (fun i => view_matches rows i key) rows.size.toUInt64
  unfold escrow_lookup
  rcases spec with ⟨miss, all⟩ | ⟨within, chosen, later⟩
  · left
    refine ⟨?_, fun i eq => ?_⟩
    · rw [miss]
      simp [view_source, Id.run, pure, n]
    · have no := all i.val.toUInt64 (by rw [lift, n]; exact i.isLt)
      exact Bool.false_ne_true (no.symm.trans ((found i).mpr eq))
  · right
    rw [n] at within
    refine ⟨⟨_, within⟩, ?_, (escrow_match_exact _ _ _ within).mp chosen, fun i hi eq => ?_⟩
    · simp [view_source, Id.run, pure, Array.getElem?_eq_getElem within]
    · have no := later i.val.toUInt64 (by rw [lift]; exact hi) (by rw [lift, n]; exact i.isLt)
      exact Bool.false_ne_true (no.symm.trans ((found i).mpr eq))

theorem escrow_overlap_exact (overlaps : UInt32 → Bool) (place source missing : UInt32) :
    escrow_overlap overlaps place source missing = true ↔
      overlaps place = true ∨ (source ≠ missing ∧ overlaps source = true) := by
  by_cases direct : overlaps place = true <;>
    by_cases alias : source = missing <;>
      simp [escrow_overlap, Id.run, pure, direct, alias]

theorem escrow_disjoint_access (rows : Array EscrowView) (key missing callee base : UInt32)
    (overlaps : UInt32 → Bool) (small : rows.size < 2 ^ 64)
    (accepted : escrow_overlap overlaps (call_place true callee base)
      (escrow_lookup rows key missing) missing = false) :
    overlaps base = false ∧
      ∀ i : Fin rows.size, rows[i].name = key →
        (∀ j : Fin rows.size, i.val < j.val → rows[j].name ≠ key) →
        rows[i].source ≠ missing → overlaps rows[i].source = false := by
  rw [(escrow_receiver callee base).1] at accepted
  have excluded := mt (escrow_overlap_exact overlaps base (escrow_lookup rows key missing) missing).mpr
    (by simp [accepted])
  constructor
  · exact Bool.eq_false_iff.mpr fun h => excluded (.inl h)
  intro i keyEq latest bound
  rcases escrow_lookup_exact rows key missing small with ⟨_, absent⟩ | ⟨j, source, keyEq', latest'⟩
  · exact False.elim (absent i keyEq)
  have eq : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with earlier | same | later
    · exact False.elim (latest j earlier keyEq')
    · exact Fin.ext same
    · exact False.elim (latest' i later keyEq)
  subst j
  rw [source] at excluded
  exact Bool.eq_false_iff.mpr fun h => excluded (.inr ⟨bound, h⟩)

theorem escrow_interval_overlap (lo hi start stop : UInt64) (l : lo < hi) (r : start < stop) :
    ranges_overlap lo hi start stop = true ↔
      ∃ byte : UInt64, lo ≤ byte ∧ byte < hi ∧ start ≤ byte ∧ byte < stop := by
  have exact : ranges_overlap lo hi start stop = true ↔ lo < stop ∧ start < hi := by
    by_cases h : lo < stop <;> simp [ranges_overlap, Id.run, pure, h]
  rw [exact]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
  constructor
  · rintro ⟨x, y⟩
    by_cases h : lo.toNat ≤ start.toNat
    · exact ⟨start, h, y, Nat.le_refl _, r⟩
    · exact ⟨lo, Nat.le_refl _, l, by omega, x⟩
  · rintro ⟨byte, _, _, _, _⟩
    omega

theorem escrow_origin_exact (arms : Array ViewOrigin) (i : UInt64)
    (inside : i.toNat < arms.size) (result : UInt32) (overlaps : UInt32 → Bool) :
    matching_origin arms i result overlaps = true ↔
      arms[i.toNat].result = result ∧ overlaps arms[i.toNat].place = true := by
  by_cases same : arms[i.toNat].result = result <;>
    simp [matching_origin, Id.run, pure, Array.getElem?_eq_getElem inside, same]

def branchOverlap (arms : Array ViewOrigin) (direct : UInt32 → Bool) (source : UInt32) : Bool :=
  direct source ||
    last_match (fun i => matching_origin arms i source direct) arms.size.toUInt64 != arms.size.toUInt64

theorem escrow_branch_exact (arms : Array ViewOrigin) (direct : UInt32 → Bool) (source : UInt32)
    (small : arms.size < 2 ^ 64) :
    branchOverlap arms direct source = false ↔ direct source = false ∧
      ∀ j : Fin arms.size, arms[j].result = source → direct arms[j].place = false := by
  have fit : arms.size.toUInt64.toNat = arms.size := Nat.mod_eq_of_lt small
  have scan := last_match_exact (fun i => matching_origin arms i source direct) arms.size.toUInt64
  unfold branchOverlap
  rcases scan with ⟨miss, no⟩ | ⟨hit, chosen, _⟩
  · simp only [miss, bne_self_eq_false, Bool.or_false]
    refine ⟨fun hd => ⟨hd, fun j hj => ?_⟩, And.left⟩
    have lift : j.val.toUInt64.toNat = j.val := Nat.mod_eq_of_lt (Nat.lt_trans j.isLt small)
    have bound : j.val.toUInt64.toNat < arms.size := by rw [lift]; exact j.isLt
    have negative := no j.val.toUInt64 (fit.symm ▸ bound)
    have exact := escrow_origin_exact arms _ bound source direct
    simp only [negative, Bool.false_eq_true, false_iff, lift] at exact
    exact Bool.eq_false_iff.mpr fun h => exact ⟨hj, h⟩
  · rw [fit] at hit
    obtain ⟨value, found⟩ := (escrow_origin_exact _ _ hit _ _).mp chosen
    have shorter : last_match (fun i => matching_origin arms i source direct) arms.size.toUInt64 ≠
        arms.size.toUInt64 := fun h => Nat.ne_of_lt hit (by rw [h, fit])
    apply iff_of_false
    · simp [shorter]
    · intro absent
      exact Bool.false_ne_true ((absent.2 ⟨_, hit⟩ value).symm.trans found)

theorem escrow_all_origins (rows : Array EscrowView) (arms : Array ViewOrigin)
    (key missing callee base : UInt32) (direct : UInt32 → Bool)
    (small : rows.size < 2 ^ 64) (fits : arms.size < 2 ^ 64)
    (accepted : escrow_overlap (branchOverlap arms direct) (call_place true callee base)
      (escrow_lookup rows key missing) missing = false) :
    ∀ i : Fin rows.size, rows[i].name = key →
      (∀ j : Fin rows.size, i.val < j.val → rows[j].name ≠ key) →
      rows[i].source ≠ missing →
      ∀ j : Fin arms.size, arms[j].result = rows[i].source → direct arms[j].place = false := by
  intro i name latest real
  have safe := (escrow_disjoint_access rows key missing callee base _ small accepted).2 i name latest real
  exact ((escrow_branch_exact arms direct _ fits).mp safe).2

/-- Replacing precisely the latest lexical row preserves its priority,
including when several outer bindings use the same identifier. -/
theorem escrow_rebind (rows : Array EscrowView) (i : Fin rows.size)
    (key source missing : UInt32) (small : rows.size < 2 ^ 64)
    (binds : rows[i].name = key)
    (latest : ∀ j : Fin rows.size, i.val < j.val → rows[j].name ≠ key) :
    escrow_lookup (rows.set i.val ⟨rows[i].name, source⟩) key missing = source := by
  let next := rows.set i.val ⟨rows[i].name, source⟩
  have same : next.size = rows.size := by simp [next]
  let selected : Fin next.size := ⟨i.val, by rw [same]; exact i.isLt⟩
  have row : next[selected] = ⟨key, source⟩ := by
    simp [next, selected]
    exact binds
  rcases escrow_lookup_exact next key missing (by rw [same]; exact small) with
    ⟨_, absent⟩ | ⟨j, chosen, name, last⟩
  · exact False.elim (absent selected (by rw [row]))
  rcases Nat.lt_trichotomy j.val i.val with prior | equal | later
  · exact False.elim (last selected prior (by rw [row]))
  · have h : j = selected := Fin.ext equal
    rw [h, row] at chosen
    exact chosen
  · have bound : j.val < rows.size := by rw [← same]; exact j.isLt
    have differs : i.val ≠ j.val := Nat.ne_of_lt later
    have unchanged : next[j] = rows[j.val] := by
      simp [next, Array.getElem_set, differs]
    rw [unchanged] at name
    exact False.elim (latest ⟨_, bound⟩ later name)

end Vesper.ModalCorrespondence
