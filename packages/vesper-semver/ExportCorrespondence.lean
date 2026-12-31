import ExportExtracted
import ReleaseContract

namespace Vesper.ExportCorrespondence
open ExportBlocks ReleaseContract

-- A slice length occupies one word. There are four calls before the
-- loop header and seven on the longest route back to the header.
abbrev sliceLimit : Nat := 2 ^ 64
abbrev entryCost : Nat := 4
abbrev scanCost : Nat := 7

abbrev Loop := UInt64 → UInt64 → Array UInt64 → Array UInt64 → UInt64 → Bool

def run (initial : Loop) : Nat → Loop
  | 0 => initial
  | k+1 => openO5 (run initial k)

theorem identity_exact (a b : String) :
    same_identity a b = true ↔ a ≠ "" ∧ a = b := by
  simp [same_identity, Id.run, pure]
  split <;> simp_all

theorem layout_exact (a b : Layout) :
    compatible_layout a b = true ↔
      a.size = b.size ∧ a.alignment ≠ 0 ∧ a.alignment = b.alignment ∧
      a.exact = b.exact ∧ b.bound ≤ a.bound ∧ (a.exact = true → b.bound = a.bound) := by
  simp [compatible_layout, Id.run, pure]
  (repeat' split) <;> grind

theorem read_at (a : Array UInt64) (i : UInt64) (h : i.toNat < a.size) :
    sw a i = a[i.toNat] := by
  simp [sw, «Option::unwrap_or», Id.run, pure, getElem?_pos a i.toNat h]

def step (i n : UInt64) (b a : Array UInt64) (size : UInt64) (again : α)
    (ret : Bool → α) : α :=
  if i < n then
    if size < sw a i then ret false
    else if sw a i = sw b i then again else ret false
  else ret true

theorem opened (f : Loop) (i n : UInt64) (b a : Array UInt64) (size : UInt64) :
    openO5 f i n b a size = step i n b a size (f (i+1) n b a size) id := by
  simp [step, openO5, Id.run, pure]
  (repeat' split) <;> grind

theorem fueled (k : Nat) (i n : UInt64) (b a : Array UInt64) (size : UInt64) :
    «$block_compatible_offsets_5$fuel» (m := Option) (k + scanCost) i n b a size =
      step i n b a size («$block_compatible_offsets_5$fuel» (m := Option) k (i+1) n b a size) some := by
  simp only [step, «$block_compatible_offsets_5$fuel», «$block_compatible_offsets_6$fuel», «$block_compatible_offsets_7$fuel», «$block_compatible_offsets_8$fuel», «$block_compatible_offsets_9$fuel», «$block_compatible_offsets_10$fuel», «$block_compatible_offsets_11$fuel», «$block_compatible_offsets_12$fuel», «$block_compatible_offsets_13$fuel», «$block_compatible_offsets_15$fuel»]
  simp [pure]

def Matches (a b : Array UInt64) (size : UInt64) (i : Nat) : Prop :=
  ∀ j, i ≤ j → ∀ h : j < a.size, a[j] ≤ size ∧ a[j]? = b[j]?

theorem scan (start : Loop) (a b : Array UInt64) (size n : UInt64)
    (ha : n.toNat = a.size) (hb : n.toNat = b.size) (extra fuel : Nat)
    (left : Nat) (i : UInt64) (count : i.toNat + left = n.toNat) :
    let result := run start (left + 1 + extra) i n b a size
    «$block_compatible_offsets_5$fuel» (m := Option) (scanCost * (left + 1) + fuel) i n b a size =
      some result ∧ (result = true ↔ Matches a b size i.toNat) := by
  induction left generalizing i with
  | zero =>
    have stop : ¬ i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [run, Nat.add_comm 1 extra, Nat.add_comm scanCost fuel, Nat.mul_one, fueled, opened, step, stop, Matches]
    omega
  | succ l ih =>
    have more : i < n := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next : (i + 1).toNat = i.toNat + 1 := by
      have := n.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have h := ih (i+1) (by omega)
    have here : Matches a b size i.toNat ↔
        sw a i ≤ size ∧ sw a i = sw b i ∧ Matches a b size (i+1).toNat := by
      have ia : i.toNat < a.size := by omega
      have ib : i.toNat < b.size := by omega
      rw [read_at a i ia, read_at b i ib]
      constructor
      · intro ok
        obtain ⟨le, eq⟩ := ok i.toNat (by omega) ia
        exact ⟨le, by simpa [ia, ib] using eq, fun j hj => ok j (by omega)⟩
      · rintro ⟨le, eq, rest⟩ j hj hj'
        by_cases e : i.toNat = j
        · subst j
          exact ⟨le, by simp [ia, ib, eq]⟩
        · exact rest j (by omega) hj'
    rw [show scanCost * (l.succ + 1) + fuel = scanCost * (l + 1) + fuel + scanCost by unfold scanCost; omega,
        show l.succ + 1 + extra = l + 1 + extra + 1 by omega]
    simp only [run, opened, fueled, step, more, ↓reduceIte, here]
    split <;> try split
    all_goals grind

theorem matches_all (a b : Array UInt64) (size : UInt64) (len : a.size = b.size) :
    Matches a b size 0 ↔ a = b ∧ ∀ j, ∀ h : j < a.size, a[j] ≤ size := by
  constructor
  · intro ok
    refine ⟨Array.ext len ?_, fun j h => (ok j (Nat.zero_le j) h).1⟩
    intro i ha hb
    simpa [ha, hb] using (ok i (Nat.zero_le i) ha).2
  · rintro ⟨rfl, fits⟩ j _ h
    exact ⟨fits j h, rfl⟩

theorem offsets (start : Loop) (a b : Array UInt64) (size : UInt64)
    (ha : a.size < sliceLimit) (hb : b.size < sliceLimit) (extra fuel : Nat) :
    let result := openO (run start (a.size + 1 + extra)) a b size
    «compatible_offsets$fuel» (m := Option) (scanCost * (a.size + 1) + fuel + entryCost) a b size =
      some result ∧ (result = true ↔ a = b ∧ ∀ j, ∀ h : j < a.size, a[j] ≤ size) := by
  have la : a.size.toUInt64.toNat = a.size := by simp [Nat.mod_eq_of_lt ha]
  have lb : b.size.toUInt64.toNat = b.size := by simp [Nat.mod_eq_of_lt hb]
  simp only [openO, Id.run, pure, «compatible_offsets$fuel», «$block_compatible_offsets_0$fuel»,
    «$block_compatible_offsets_1$fuel», «$block_compatible_offsets_2$fuel», «$block_compatible_offsets_3$fuel»]
  by_cases len : a.size = b.size
  · have h := scan start a b size a.size.toUInt64 la (la.trans len) extra fuel a.size 0 (by simp [la])
    rw [UInt64.toNat_zero, matches_all a b size len] at h
    simpa [← len] using h
  · have ne : a.size.toUInt64 ≠ b.size.toUInt64 := fun eq => len (la.symm.trans ((congrArg UInt64.toNat eq).trans lb))
    have different : a ≠ b := fun eq => len (congrArg Array.size eq)
    simp [ne, different]

def offsetWords (a : Array UInt64) : List Nat := a.toList.map UInt64.toNat

def describe (s f m : String) (l : Layout) (a : Array UInt64) : Export :=
  ⟨⟨s, f, m, l.size.toNat, l.alignment.toNat, offsetWords a, l.exact⟩, l.bound.toNat⟩

def Complete (s f m : String) (l : Layout) (a : Array UInt64) : Prop :=
  s ≠ "" ∧ f ≠ "" ∧ m ≠ "" ∧ l.alignment ≠ 0 ∧ ∀ j, ∀ h : j < a.size, a[j] ≤ l.size

theorem offsets_injective (a b : Array UInt64) :
    offsetWords a = offsetWords b ↔ a = b := by
  constructor
  · intro eq
    have h := congrArg (List.map Nat.toUInt64) eq
    simpa [offsetWords, List.map_map, Function.comp_def] using h
  · rintro rfl
    rfl

theorem comparison (start : Loop) (s t f g m n : String) (x y : Layout)
    (a b : Array UInt64) (ha : a.size < sliceLimit) (hb : b.size < sliceLimit) (extra fuel : Nat) :
    let result := openE (openO (run start (a.size + 1 + extra))) s t f g m n x y a b
    «export_compatible$fuel» (m := Option) (scanCost * (a.size + 1) + fuel + (entryCost + 1)) s t f g m n x y a b =
      some result ∧ (result = true ↔ Complete s f m x a ∧ Compatible (describe s f m x a) (describe t g n y b)) := by
  have h := offsets start a b x.size ha hb extra fuel
  dsimp only at h
  simp only [openE, Id.run, pure, «export_compatible$fuel», h.1]
  simp [bind, Option.bind]
  (repeat' split) <;> simp [h.2, Complete, Compatible,
    describe, offsets_injective, ← UInt64.le_iff_toNat_le] <;> simp only [identity_exact, layout_exact] at * <;> grind

theorem checked_client (start : Loop) (s t f g m n : String) (x y : Layout)
    (a b : Array UInt64) (ha : a.size < sliceLimit) (hb : b.size < sliceLimit) (extra fuel : Nat)
    (accepted : «export_compatible$fuel» (m := Option) (scanCost * (a.size + 1) + fuel + (entryCost + 1))
      s t f g m n x y a b = some true)
    (client : Identity → Nat → Prop)
    (proof : ∀ cost, Permitted (describe s f m x a) cost → client (describe s f m x a).key cost)
    (cost : Nat) (h : Permitted (describe t g n y b) cost) :
    openE (openO (run start (a.size + 1 + extra))) s t f g m n x y a b = true ∧
      client (describe t g n y b).key cost := by
  have agreement := comparison start s t f g m n x y a b ha hb extra fuel
  have ok := Option.some.inj (agreement.1.symm.trans accepted)
  exact ⟨ok, client_transport (agreement.2.mp ok).2 client proof cost h⟩

/-! ## Finding exports by name and preserving numbered slots

The scalar comparison above is the extracted implementation. The
name and position passes and the extra metadata checks below are models.
An old client is free to look up the same slot more than once.
New slots may be appended at the end. The input identities and digests
are supplied values. Their provenance lies outside the comparison. -/

namespace Catalogue

structure Row where
  signature : String
  fields : String
  model : String
  layout : Layout
  offsets : Array UInt64
  fits : offsets.size < sliceLimit

def Row.exp (e : Row) : Export :=
  describe e.signature e.fields e.model e.layout e.offsets

def Row.complete (e : Row) : Prop :=
  Complete e.signature e.fields e.model e.layout e.offsets

/-- Accept only an explicit success. The budget uses the old field count. -/
noncomputable def paired (x y : Row) : Bool :=
  let test := «export_compatible$fuel» (m := Option)
    (scanCost * (x.offsets.size + 1) + (entryCost + 1))
    x.signature y.signature x.fields y.fields x.model y.model x.layout y.layout x.offsets y.offsets
  test == some true

theorem paired_exact (x y : Row) :
    paired x y = true ↔ x.complete ∧ Compatible x.exp y.exp := by
  have check := comparison (fun _ _ _ _ _ => false) x.signature y.signature x.fields y.fields
    x.model y.model x.layout y.layout x.offsets y.offsets x.fits y.fits 0 0
  dsimp only [Nat.add_zero] at check
  simp only [paired, check.1, beq_iff_eq, Option.some.injEq, check.2, Row.complete, Row.exp]

/-- The CLI visits every old record and stops at the first equal name in
the candidate. This models its pass after JSON decoding with an initially
empty diagnostic buffer. The parser separately rejects duplicate names. -/
abbrev Manifest := List (String × Row)

noncomputable def byName (before after : Manifest) : Bool :=
  before.all fun old =>
    match after.lookup old.1 with
    | none => false
    | some candidate => paired old.2 candidate

theorem by_name_exact {before after : Manifest} :
    byName before after = true ↔
      ∀ old ∈ before, ∃ y, after.lookup old.1 = some y ∧ old.2.complete ∧
        Compatible old.2.exp y.exp := by
  rw [byName, List.all_eq_true]
  apply forall_congr'
  intro old
  apply forall_congr'
  intro _
  cases hit : after.lookup old.1 <;> simp [paired_exact]

theorem named_match {before after : Manifest} (ok : byName before after = true)
    {name : String} {x : Row} (found : before.lookup name = some x) :
    ∃ y, after.lookup name = some y ∧ x.complete ∧ Compatible x.exp y.exp := by
  obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact by_name_exact.mp ok (name, x) (by simp [eq])

theorem named_chain {before middle after : Manifest}
    (first : byName before middle = true) (last : byName middle after = true) :
    byName before after = true := by
  apply by_name_exact.mpr
  intro old member
  obtain ⟨_, found, complete, xy⟩ := by_name_exact.mp first old member
  obtain ⟨_, hit, _, yz⟩ := named_match last found
  exact ⟨_, hit, complete, upgrade_chain xy yz⟩

theorem named_client {before after : Manifest} (ok : byName before after = true)
    {name : String} {x : Row} (found : before.lookup name = some x)
    (client : Identity → Nat → Prop)
    (valid : ∀ cost, Permitted x.exp cost → client x.exp.key cost) :
    ∃ y, after.lookup name = some y ∧
      ∀ cost, Permitted y.exp cost → client y.exp.key cost := by
  obtain ⟨y, hit, _, compatible⟩ := named_match ok found
  exact ⟨y, hit, client_transport compatible client valid⟩

/-- A single incompatible old entry suffices for rejection even when
other names and their order change. -/
theorem named_rejection {before after : Manifest} {name : String} {x : Row}
    (found : before.lookup name = some x)
    (failure : ∀ y, after.lookup name = some y →
      x.exp.key ≠ y.exp.key ∨ x.exp.bound < y.exp.bound ∨
      (x.exp.key.exact = true ∧ y.exp.bound ≠ x.exp.bound)) :
    byName before after = false := by
  cases result : byName before after with
  | false => rfl
  | true =>
    obtain ⟨y, hit, _, same, bound, exactGrade⟩ := named_match result found
    rcases failure y hit with change | raised | ⟨fixed, diff⟩
    · exact False.elim (change same)
    · exact False.elim (Nat.not_lt_of_ge bound raised)
    · exact False.elim (diff (exactGrade fixed))

/-- A numbered slot also carries the target, field widths and layout
metadata. Name-based comparison alone leaves the order unconstrained. -/
structure Entry where
  row : Row
  target : String
  wordBytes : Nat
  payload : Nat
  widths : List Nat
  layoutDigest : String
  modelDigest : String

def Entry.signature (e : Entry) : String := e.row.signature

def Entry.record (e : Entry) : AuthenticatedExport :=
  ⟨e.row.exp,
    e.target, e.wordBytes, e.payload, e.widths, e.layoutDigest, e.modelDigest⟩

def Entry.complete (e : Entry) : Prop :=
  e.row.complete

def metadata (limit : Nat) (e : AuthenticatedExport) : Bool :=
  @decide (Attested limit e) (by unfold Attested; infer_instance)

noncomputable def accepts (limit : Nat) (x y : Entry) : Bool :=
  metadata limit x.record && metadata limit y.record &&
    x.target == y.target && x.wordBytes == y.wordBytes &&
    x.payload == y.payload && x.widths == y.widths &&
    x.layoutDigest == y.layoutDigest && x.modelDigest == y.modelDigest && paired x.row y.row

theorem accepts_exact (limit : Nat) (x y : Entry) :
    accepts limit x y = true ↔
      x.complete ∧ AuthenticatedCompatible limit x.record y.record := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, paired_exact, Entry.complete,
    metadata, AuthenticatedCompatible, Entry.record]
  grind

noncomputable def upgrade (limit : Nat) : List Entry → List Entry → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => accepts limit x y && upgrade limit xs ys

variable {limit : Nat} {before after middle : List Entry}

theorem same_slot (ok : upgrade limit before after = true)
    {i : Nat} {x : Entry} (old : before[i]? = some x) :
    ∃ y, after[i]? = some y ∧ x.complete ∧ AuthenticatedCompatible limit x.record y.record := by
  induction before generalizing after i with
  | nil => simp at old
  | cons head tail ih =>
    cases after with
    | nil => simp [upgrade] at ok
    | cons next rest =>
      rw [upgrade, Bool.and_eq_true, accepts_exact] at ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at old
        subst x
        exact ⟨next, rfl, ok.1⟩
      | succ i => exact ih ok.2 old

/-- Exact coverage of the old indices. New indices may introduce
additional exports. A gap, even between identical signatures, fails. -/
theorem upgrade_exact :
    upgrade limit before after = true ↔
      ∀ (i : Nat) (x : Entry), before[i]? = some x →
        ∃ y, after[i]? = some y ∧ x.complete ∧ AuthenticatedCompatible limit x.record y.record := by
  refine ⟨fun ok _ _ hit => same_slot ok hit, ?_⟩
  intro covers
  induction before generalizing after with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, found, ok⟩ := covers 0 x rfl
    cases after with
    | nil => cases found
    | cons z zs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst y
      rw [upgrade, Bool.and_eq_true, accepts_exact]
      exact ⟨ok, ih fun i a hit => covers (i + 1) a hit⟩

theorem compose (first : upgrade limit before middle = true)
    (last : upgrade limit middle after = true) : upgrade limit before after = true := by
  apply upgrade_exact.mpr
  intro i x hit
  obtain ⟨_, found, complete, xy⟩ := same_slot first hit
  obtain ⟨_, seen, _, yz⟩ := same_slot last found
  exact ⟨_, seen, complete, authenticated_upgrade_chain xy yz⟩

theorem ordered_signatures (ok : upgrade limit before after = true) :
    ∃ appended, after.map Entry.signature = before.map Entry.signature ++ appended := by
  induction before generalizing after with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    cases after with
    | nil => simp [upgrade] at ok
    | cons y ys =>
      rw [upgrade, Bool.and_eq_true, accepts_exact] at ok
      have eq : x.signature = y.signature :=
        congrArg Identity.signature (authenticated_compatible_sound ok.1.2).1.1
      obtain ⟨appended, tail⟩ := ih ok.2
      exact ⟨appended, by simp [eq, tail]⟩

def table (entries : List Entry) : Table :=
  (List.range entries.length).zip (entries.map Entry.signature)

theorem table_preserved (ok : upgrade limit before after = true) :
    checkTable (table before) (table after) = true := by
  obtain ⟨extra, prefixEq⟩ := ordered_signatures ok
  have size := congrArg List.length prefixEq
  simp only [List.length_append, List.length_map] at size
  refine ordered_table_hashes _ _ _ _ (by simp) (by simp) (by simp; omega) (by simp) (by simp) ?_
  intro i hi
  simp only [prefixEq, List.getElem_append_left hi]

theorem lookups (ok : upgrade limit before after = true) (required : List Nat)
    (known : ∀ i ∈ required, ((table before).lookup i).isSome) :
    required.map ((table after).lookup ·) = required.map ((table before).lookup ·) :=
  table_transport (table_preserved ok) required known
    (fun answers => answers = required.map ((table before).lookup ·)) rfl

theorem slot_client (ok : upgrade limit before after = true)
    {i : Nat} {x : Entry} (old : before[i]? = some x)
    (client : Identity → String → Nat → Prop)
    (valid : ∀ cost, Permitted x.record.exp cost →
      client x.record.exp.key x.record.target cost) :
    ∃ y, after[i]? = some y ∧ passingMode x.record = passingMode y.record ∧
      LayoutBounds y.record.variant ∧ FieldAccess y.record.wordBytes limit y.record.variant ∧
      ∀ cost, Permitted y.record.exp cost → client y.record.exp.key y.record.target cost := by
  obtain ⟨y, hit, _, compatible⟩ := same_slot ok old
  obtain ⟨_, _, bounds, _, access⟩ := authenticated_compatible_sound compatible
  exact ⟨y, hit, passing_mode_preserved compatible, bounds, access,
    fun cost permitted => (authenticated_client_transport compatible client valid cost permitted).1⟩

end Catalogue

end Vesper.ExportCorrespondence
