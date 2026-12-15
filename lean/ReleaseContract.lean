import Std

namespace Vesper.ReleaseContract

-- A row describes required capabilities after resolution of active edges.
-- A successful final check includes the budget at *each* outgoing edge.
variable {Pkg Cap : Type}

structure Graph (P C : Type) where
  edge : P → P → Prop
  direct : P → C → Prop
  ceiling : P → C → Prop
  budget : P → P → C → Prop

variable (g : Graph Pkg Cap)

inductive Uses : Pkg → Cap → Prop
  | localUse {p c} : g.direct p c → Uses p c
  | through {p q c} : g.edge p q → Uses q c → Uses p c

structure Closed (row : Pkg → Cap → Prop) : Prop where
  seed : ∀ p c, g.direct p c → row p c
  propagate : ∀ p q c, g.edge p q → row q c → row p c

theorem least_closed (row : Pkg → Cap → Prop) (closed : Closed g row)
    {p c} (use : Uses g p c) : row p c := by
  induction use with
  | localUse h => exact closed.seed _ _ h
  | through edge _ ih => exact closed.propagate _ _ _ edge ih

def Checked (row : Pkg → Cap → Prop) : Prop :=
  Closed g row ∧ (∀ p c, row p c → g.ceiling p c) ∧
    (∀ p q c, g.edge p q → row q c → g.budget p q c)

-- Cycles need no special case. A denied reachable use refutes the existence
-- of *any* successful closed assignment, including overapproximations.
theorem ceiling_exact :
    (∃ row, Checked g row) ↔
      (∀ p c, Uses g p c → g.ceiling p c) ∧
      (∀ p q c, g.edge p q → Uses g q c → g.budget p q c) := by
  constructor
  · rintro ⟨row, closed, node, edge⟩
    exact ⟨fun p c h => node p c (least_closed g row closed h),
      fun p q c e h => edge p q c e (least_closed g row closed h)⟩
  · intro checks
    exact ⟨Uses g, ⟨fun _ _ => Uses.localUse, fun _ _ _ => Uses.through⟩, checks⟩

-- Equal canonical identities are required for one matched export.
structure Identity where
  signature : String
  fields : String
  model : String
  size : Nat
  alignment : Nat
  offsets : List Nat
  exact : Bool
  deriving DecidableEq

structure Export where
  key : Identity
  bound : Nat

def Compatible (a b : Export) : Prop :=
  a.key = b.key ∧ b.bound ≤ a.bound ∧ (a.key.exact = true → b.bound = a.bound)

theorem upgrade_chain {a b c : Export} (ab : Compatible a b) (bc : Compatible b c) :
    Compatible a c := by
  refine ⟨ab.1.trans bc.1, Nat.le_trans bc.2.1 ab.2.1, ?_⟩
  intro exactGrade
  exact (bc.2.2 (ab.1 ▸ exactGrade)).trans (ab.2.2 exactGrade)

-- Client proofs may depend on all identity components and on the observed
-- cost. Exact clients require equality even when a cheaper implementation
-- would satisfy the corresponding upper bound.
def Permitted (e : Export) (cost : Nat) : Prop :=
  cost ≤ e.bound ∧ (e.key.exact = true → cost = e.bound)

theorem client_transport {a b : Export} (ok : Compatible a b)
    (client : Identity → Nat → Prop)
    (proof : ∀ cost, Permitted a cost → client a.key cost)
    (cost : Nat) (h : Permitted b cost) : client b.key cost := by
  rw [← ok.1]
  apply proof
  refine ⟨Nat.le_trans h.1 ok.2.1, ?_⟩
  intro exactGrade
  exact (h.2 (ok.1 ▸ exactGrade)).trans (ok.2.2 exactGrade)

theorem distinct_brand_rejected {a b : Export}
    (different : a.key.model ≠ b.key.model) : ¬ Compatible a b :=
  fun ok => different (congrArg Identity.model ok.1)

-- One key per exported symbol or named layout. A table entry is its
-- complete declaration, including the order of parameter and field lists.
-- Keys in the two namespaces must be distinguished by the producer.
-- Intern keys across both builds. The payload retains the original
-- qualified key alongside the declaration, so sharing a numeric key
-- cannot make a differently named declaration compare equal.
abbrev Table := List (Nat × String)

def checkTable (old new : Table) : Bool :=
  decide (old.map Prod.fst).Nodup && decide (new.map Prod.fst).Nodup &&
    old.all fun row => new.lookup row.1 == some row.2

theorem table_exact (old new : Table) :
    checkTable old new = true ↔
      (old.map Prod.fst).Nodup ∧ (new.map Prod.fst).Nodup ∧
      ∀ entry ∈ old, new.lookup entry.1 = some entry.2 := by
  simp [checkTable, List.all_eq_true, and_assoc]

private theorem lookup_entry {rows : Table} (unique : (rows.map Prod.fst).Nodup)
    {entry : Nat × String} (hit : entry ∈ rows) :
    rows.lookup entry.1 = some entry.2 := by
  induction rows with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨k, value⟩ := head
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hit with eq | mem
    · simp [eq, List.lookup]
    · have ne : entry.1 ≠ k := fun eq =>
        unique.1 (List.mem_map.mpr ⟨entry, mem, eq⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih unique.2 mem]

-- Sort by interned key to make comparison linear in the table length:
-- the concrete proof can use reflexivity on complete declarations
-- instead of computing string equality inside the kernel.
theorem ordered_extension (old new : Table)
    (oldKeys : old.map Prod.fst = List.range old.length)
    (newKeys : new.map Prod.fst = List.range new.length)
    (preserved : new.take old.length = old) :
    checkTable old new = true := by
  have unique : (new.map Prod.fst).Nodup := newKeys.symm ▸ List.nodup_range
  refine (table_exact old new).mpr ⟨by rw [oldKeys]; exact List.nodup_range, unique, ?_⟩
  intro entry mem
  exact lookup_entry unique (List.mem_of_mem_take (preserved.symm ▸ mem : entry ∈ new.take old.length))

-- Clients can use many symbols and repeat a lookup arbitrarily. They
-- only require definitions present in the baseline, so adding an export
-- is harmless. This does not identify a declaration with machine code.
theorem table_transport {old new : Table} (ok : checkTable old new = true)
    (required : List Nat) (known : ∀ key ∈ required, (old.lookup key).isSome)
    (client : List (Option String) → Prop) (valid : client (required.map (old.lookup ·))) :
    client (required.map (new.lookup ·)) := by
  have agree : required.map (new.lookup ·) = required.map (old.lookup ·) := by
    apply List.map_congr_left
    intro key mem
    obtain ⟨payload, hit⟩ := Option.isSome_iff_exists.mp (known key mem)
    rw [hit]
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hit
    exact (table_exact _ _ |>.mp ok).2.2 (key, payload) (by simp [eq])
  rwa [agree]

-- The export checker decodes a target's word counts into bytes. Each row
-- is one variant. A tag, if present, precedes the first payload field.
-- Shorter variants may leave unused storage after the last field.
structure VariantLayout where
  name : String
  size : Nat
  payloadStart : Nat
  fields : List (Nat × Nat)

def packed (size cursor : Nat) : List (Nat × Nat) → Bool
  | [] => decide (cursor ≤ size)
  | (offset, width) :: rest =>
    decide (offset = cursor ∧ 0 < width) && packed size (cursor + width) rest

def LayoutBounds (layout : VariantLayout) : Prop :=
  ∀ before offset width after,
    layout.fields = before ++ (offset, width) :: after →
    offset = layout.payloadStart + (before.map Prod.snd).sum ∧
      0 < width ∧ offset + width ≤ layout.size

private theorem packed_end {size cursor : Nat} {fields : List (Nat × Nat)}
    (ok : packed size cursor fields = true) : cursor ≤ size := by
  induction fields generalizing cursor with
  | nil => simpa [packed] using ok
  | cons field rest ih =>
    simp only [packed, Bool.and_eq_true] at ok
    exact Nat.le_trans (Nat.le_add_right _ field.2) (ih ok.2)

-- This covers every field, including repeated types and empty prefixes.
-- Its offset is exactly the end of the preceding fields. Thus payloads
-- neither overlap the tag nor overlap one another within a variant.
theorem layout_bounds (layouts : List VariantLayout)
    (ok : (layouts.all fun v => packed v.size v.payloadStart v.fields) = true) :
    ∀ v ∈ layouts, LayoutBounds v := by
  intro v member before offset width after split
  have valid := List.all_eq_true.mp ok v member
  rw [split] at valid
  clear split
  generalize v.payloadStart = start at *
  induction before generalizing start with
  | nil =>
    simp only [List.nil_append, packed, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨rfl, positive⟩, tail⟩ := valid
    exact ⟨by simp, positive, packed_end tail⟩
  | cons head rest ih =>
    simp only [List.cons_append, packed, Bool.and_eq_true] at valid
    obtain ⟨position, bounds⟩ := ih _ valid.2
    exact ⟨by simpa [Nat.add_assoc] using position, bounds⟩

-- The ABI consumer addresses bytes relative to an aligned object base.
-- The release task supplies the word width and address space for the target.
def aligned (word limit : Nat) (v : VariantLayout) : Bool :=
  decide (0 < word ∧ v.size < limit ∧ v.size % word = 0 ∧ v.payloadStart % word = 0) &&
    v.fields.all (fun f => decide (f.1 % word = 0 ∧ f.2 % word = 0))

def FieldAccess (word limit : Nat) (v : VariantLayout) : Prop :=
  ∀ base, base % word = 0 → base + v.size ≤ limit →
    ∀ before offset width after,
      v.fields = before ++ (offset, width) :: after →
      (base + offset) % word = 0 ∧ width % word = 0 ∧
      ∀ byte, byte < width →
        base + v.payloadStart ≤ base + offset + byte ∧
        base + offset + byte < base + v.size ∧
        base + offset + byte < limit ∧
        ∀ middle next count tail, after = middle ++ (next, count) :: tail →
          base + offset + byte < base + next

theorem field_access (word limit : Nat) (layouts : List VariantLayout)
    (bounds : ∀ v ∈ layouts, LayoutBounds v)
    (ok : layouts.all (aligned word limit) = true) :
    ∀ v ∈ layouts, FieldAccess word limit v := by
  intro v mem base ha fits before offset width after split
  have valid := List.all_eq_true.mp ok v mem
  have here : (offset, width) ∈ v.fields := by simp [split]
  obtain ⟨pos, _, endBound⟩ := bounds v mem _ _ _ _ split
  simp only [aligned, Bool.and_eq_true] at valid
  have spans := List.all_eq_true.mp valid.2 (offset, width) here
  have parts : offset % word = 0 ∧ width % word = 0 := of_decide_eq_true spans
  refine ⟨by rw [Nat.add_mod, ha, parts.1]; simp, parts.2, ?_⟩
  intro byte within
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro middle next count tail later
  have joined : v.fields = (before ++ (offset, width) :: middle) ++ (next, count) :: tail := by
    simp [split, later]
  have following := (bounds v mem _ _ _ _ joined).1
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at following
  omega

end Vesper.ReleaseContract
