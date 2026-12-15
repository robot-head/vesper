namespace Lookup.Vesper.InternerProof

/-- Dense symbol IDs are in order of first occurrence in the source history. -/
def Registered (t : Interner) (history : List String) : Prop :=
  Active t ∧ t.hashes.size = history.eraseDups.length ∧
    ∀ s : String, ∀ i, Named t s.toUTF8.data i ↔ history.eraseDups[i.toNat]? = some s

theorem initialized_empty {n : UInt64} {t : Interner}
    (start : Initializes n t) : Registered t [] := by
  obtain ⟨cap, ⟨⟨b, tail⟩, _⟩, e, bound, len⟩ := capacity_run n 16 4 rfl (by decide)
  obtain ⟨d, run⟩ := start.1
  have read : («initial_slot_capacity$fuel» (b+d+2) n : Option UInt64) = some cap :=
    tail (b+d) (by omega)
  have eq := run (b+d+3) (by omega)
  simp only [«interner_with_capacity$fuel», read, empty_slots_exact] at eq
  have same : blank cap = t := Option.some.inj eq
  subst t
  exact ⟨blank_active cap e bound len, rfl, fun _ _ => by simp [Named, blank]⟩

theorem registered_rank {t : Interner} {history : List String} (reg : Registered t history)
    (s : String) (i : UInt32) :
    Named t s.toUTF8.data i ↔ s ∈ history ∧ i.toNat = history.eraseDups.idxOf s := by
  have width := reg.1.width
  rw [reg.2.1] at width
  have ranked (h : s ∈ history) :
      Named t s.toUTF8.data (history.eraseDups.idxOf s).toUInt32 ∧
      (history.eraseDups.idxOf s).toUInt32.toNat = history.eraseDups.idxOf s := by
    have lt := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr h)
    have nat : (history.eraseDups.idxOf s).toUInt32.toNat = history.eraseDups.idxOf s :=
      Nat.mod_eq_of_lt (by omega)
    rw [reg.2.2, nat]
    exact ⟨List.getElem?_eq_some_iff.mpr ⟨lt, List.getElem_idxOf lt⟩, rfl⟩
  constructor
  · intro named
    have present := List.mem_eraseDups.mp (List.mem_iff_getElem?.mpr
      ⟨_, (reg.2.2 s i).mp named⟩)
    obtain ⟨other, nat⟩ := ranked present
    exact ⟨present, (congrArg UInt32.toNat (reg.1.consistent.2.2.2 _ _ _ named other)).trans nat⟩
  · rintro ⟨present, rank⟩
    obtain ⟨other, nat⟩ := ranked present
    rw [UInt32.toNat_inj.mp (rank.trans nat.symm)]
    exact other

theorem registered_step {t u : Interner} {history : List String} {s : String} {id : UInt32}
    (reg : Registered t history)
    (count : t.hashes.size + 1 < 2^32) (query : s.toUTF8.data.size + 8 < 2^64)
    (width : t.text.toUTF8.data.size + s.toUTF8.data.size < 2^64)
    (run : Intern t s id u) :
    Registered u (history ++ [s]) ∧ id.toNat = (history ++ [s]).eraseDups.idxOf s := by
  obtain ⟨j, w, result, valid, present, size, _, _, step⟩ :=
    intern_exact t s reg.1 count query width
  let b := _root_.Vesper.ArenaCorrespondence.emptyBase
  let g : Growth := ⟨fun _ _ _ x => ((),x), fun _ _ _ _ x => ((),x)⟩
  have equal := settles_unique _ (run b g).1 (result b g).1
  have same : u = w := (Prod.mk.inj equal).2
  have ident : id = j := congrArg Symbol.id (Prod.mk.inj equal).1
  subst w j
  suffices h : Registered u (history ++ [s]) from
    ⟨h, ((registered_rank h s id).mp present).2⟩
  have order : (history ++ [s]).eraseDups =
      if s ∈ history then history.eraseDups else history.eraseDups ++ [s] := by
    rw [List.eraseDups_append]
    by_cases h : s ∈ history <;> simp [List.removeAll,h]
    rfl
  rcases step with ⟨rfl, old⟩ | ⟨rank, extend⟩
  · have hit := ((registered_rank reg _ _).mp old).1
    unfold Registered
    rw [order, ite_eq_left hit]
    exact reg
  · have absent : s ∉ history := by
      intro hit
      have prior := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr hit)
      rw [← reg.2.1] at prior
      have cast : (history.eraseDups.idxOf s).toUInt32.toNat = history.eraseDups.idxOf s :=
        Nat.mod_eq_of_lt (by omega)
      have old := (registered_rank reg s _).mpr ⟨hit, cast⟩
      have same := valid.consistent.2.2.2 _ _ _ present ((extend _ _).mpr (Or.inl old))
      rw [← same] at cast
      omega
    unfold Registered
    rw [order, ite_eq_right absent]
    have limit := present.1
    refine ⟨valid, ?_, ?_⟩
    · rw [List.length_append, ← reg.2.1, List.length_singleton]
      omega
    intro q k
    rw [extend, reg.2.2]
    have utf : q.toUTF8.data = s.toUTF8.data ↔ q = s :=
      ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext h), by rintro rfl; rfl⟩
    rw [utf, ← UInt32.toNat_inj, rank, reg.2.1]
    by_cases prior : k.toNat < history.eraseDups.length
    · rw [List.getElem?_append_left prior]
      simp [Nat.ne_of_lt prior]
    · have ge := Nat.le_of_not_gt prior
      rw [List.getElem?_append_right ge, List.getElem?_eq_none ge,
        List.getElem?_singleton]
      by_cases last : k.toNat = history.eraseDups.length
      · simp [last, eq_comm]
      · have ne : k.toNat - history.eraseDups.length ≠ 0 := by omega
        simp [last, ne]

theorem registered_history {t u : Interner} {names prior : List String}
    (reg : Registered t prior) (run : Added t names u) :
    Registered u (prior ++ names) := by
  induction run generalizing prior with
  | done => simpa using reg
  | step count query width run tail ih =>
    exact (by simpa using ih (registered_step reg count query width run).1)

end Lookup.Vesper.InternerProof

namespace Vesper.ArenaCorrespondence
open _root_.Lookup.Vesper.InternerProof

/-- The index returned by lookup, computed solely from the insertion order. -/
def registeredId (history : List String) (s : String) : Option Lookup.Vesper.Symbol :=
  if s ∈ history then some ⟨(history.eraseDups.idxOf s).toUInt32⟩ else none

theorem registered_lookup (t : Lookup.Vesper.Interner) (history : List String)
    (reg : Registered t history) (s : String) (bound : s.toUTF8.data.size + 8 < 2^64)
    (answer : Option Lookup.Vesper.Symbol) :
    Lookup t s.toUTF8.data answer ↔ answer = registeredId history s := by
  have computed : Lookup t s.toUTF8.data (registeredId history s) := by
    unfold registeredId
    split
    · next present =>
      have rank := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr present)
      rw [← reg.2.1] at rank
      have width := reg.1.width
      exact lookup_complete _ _ _ reg.1.consistent bound
        ((registered_rank reg s _).mpr ⟨present, Nat.mod_eq_of_lt (by omega)⟩)
    · next absent =>
      exact lookup_missing t s.toUTF8.data reg.1.consistent.1 reg.1.stable
        (free_slot reg.1) bound (fun id h => absent ((registered_rank reg s id).mp h).1)
  exact ⟨fun hit => settles_unique _ (hit emptyBase).1 (computed emptyBase).1, fun eq => eq.symm ▸ computed⟩

theorem registered_operators {n : UInt64} {t u : Lookup.Vesper.Interner} {history : List String}
    (init : Initializes n t) (added : Added t history u) (answer : Option (UInt32 × UInt32)) :
    OperatorIds (storedNames u) answer ↔
      answer = if "<=" ∈ history ∧ "+%" ∈ history then
        some ((history.eraseDups.idxOf "<=").toUInt32, (history.eraseDups.idxOf "+%").toUInt32)
      else none := by
  have reg : Registered u history := by
    simpa using registered_history (initialized_empty init) added
  have less := (registered_lookup u history reg "<=" (by decide) _).mpr rfl
  have add := (registered_lookup u history reg "+%" (by decide) _).mpr rfl
  have run := paired_lookup (storedNames u) _ _ less add
  have result : OperatorIds (storedNames u)
      (if "<=" ∈ history ∧ "+%" ∈ history then
        some ((history.eraseDups.idxOf "<=").toUInt32, (history.eraseDups.idxOf "+%").toUInt32)
      else none) := by
    by_cases cmp : "<=" ∈ history <;> by_cases sum : "+%" ∈ history <;>
      simpa [registeredId, cmp, sum, pairedIds] using run
  exact ⟨fun hit => settles_unique _ (hit emptyBase).1 (result emptyBase).1,
    fun eq => eq.symm ▸ result⟩

theorem missing_registration {n : UInt64} {t u : Lookup.Vesper.Interner} {history : List String}
    (init : Initializes n t) (added : Added t history u) :
    OperatorIds (storedNames u) none ↔ "<=" ∉ history ∨ "+%" ∉ history := by
  rw [registered_operators init added]
  by_cases cmp : "<=" ∈ history <;> by_cases sum : "+%" ∈ history <;> simp [cmp, sum]

theorem selected_registration (tree : Ast) (k : MatchKinds) (rows : Array TypeRow)
    (syn : ArenaSyntax) (tags : ArenaTags) (id : UInt32) (r : ArenaRequest)
    (n : UInt64) (t : Lookup.Vesper.Interner) (history : List String)
    (init : Initializes n t) (added : Added t history (lookupTable tree.names))
    (selected : interner_request tree k rows syn tags id = some r) :
    "<=" ∈ history ∧ "+%" ∈ history ∧
    tags.le.toNat = history.eraseDups.idxOf "<=" ∧
    tags.add.toNat = history.eraseDups.idxOf "+%" := by
  have ids := built_selected_ids tree k rows syn tags id r n t history init added selected
  have result := (registered_operators init added (some (tags.le, tags.add))).mp ids
  split at result
  · next present =>
    obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj result)
    have reg : Registered (lookupTable tree.names) history := by
      simpa using registered_history (initialized_empty init) added
    have width := reg.1.width
    rw [reg.2.1] at width
    refine ⟨present.1, present.2, ?_, ?_⟩
    · have rank := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr present.1)
      rw [a]
      exact Nat.mod_eq_of_lt (by omega)
    · have rank := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr present.2)
      rw [b]
      exact Nat.mod_eq_of_lt (by omega)
  · contradiction

end Vesper.ArenaCorrespondence
