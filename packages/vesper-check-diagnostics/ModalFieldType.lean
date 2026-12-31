namespace Vesper.ModalCorrespondence
open TableEquations
noncomputable section

/- `declared_field` scans the variants of every ADT named `owner` for `field`,
starting at the row `first_adt` gives. -/

abbrev FieldTables := Array AdtNode → UInt32 → Array FieldNode → Array ListRef →
  UInt32 → UInt32 → Array UInt32 → Array VariantNode → Option (UInt32 × UInt32)
abbrev AdtResume := UInt64 → UInt64 → FieldTables
abbrev VariantResume := UInt64 → UInt64 → UInt64 → UInt64 → AdtNode → FieldTables
abbrev FieldResume := UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
  AdtNode → VariantNode → FieldTables

def fieldSteps (variant : VariantResume) : Nat → FieldResume → FieldResume
  | 0, cut => cut
  | n + 1, cut =>
    let more := fieldSteps variant n cut
    «open_$block_declared_field_11»
      («open_$block_declared_field_12» «open_$block_declared_field_14»
        («open_$block_declared_field_15» («open_$block_declared_field_16»
          («open_$block_declared_field_18» more))))
      («open_$block_declared_field_13» («open_$block_declared_field_19» variant))

def variantSteps (cut : FieldResume) (adt : AdtResume) : Nat → VariantResume → VariantResume
  | 0, k => k
  | n + 1, k =>
    let more := variantSteps cut adt n k
    let fields : FieldResume := fun j jb c cb i b a v => fieldSteps more (cb.toNat + 1) cut j jb c cb i b a v
    «open_$block_declared_field_8» («open_$block_declared_field_9» fields)
      («open_$block_declared_field_10» («open_$block_declared_field_20»
        («open_$block_declared_field_21» adt)))

def adtSteps (cut : FieldResume) (k : VariantResume) : Nat → AdtResume → AdtResume
  | 0, rest => rest
  | n + 1, rest =>
    let more := adtSteps cut k n rest
    let variants : VariantResume := fun j jb i b a => variantSteps cut more (jb.toNat + 1) k j jb i b a
    «open_$block_declared_field_1»
      («open_$block_declared_field_2»
        («open_$block_declared_field_4» («open_$block_declared_field_20»
          («open_$block_declared_field_21» more)))
        («open_$block_declared_field_5» («open_$block_declared_field_6» variants)))
      «open_$block_declared_field_3»

def fieldBack : Nat := 5
def fieldExit : Nat := 3
def fieldCost (n : Nat) := fieldBack * n + fieldExit

/-- The tables `declared_field` reads to choose the row its scan starts at. -/
structure NameTables where
  aliases : Array TypeAliasNode
  count : UInt64
  graph : Array UInt64

/-- A graph with name tables answers a nominal read like the scan. -/
def NameTables.Holds (index : NameTables) (adts : Array AdtNode) : Prop :=
  ∀ key, indexed adts index.aliases index.graph = true →
    NameIndex.FirstRow adts index.aliases index.count index.graph key

variable (adts : Array AdtNode) (variants : Array VariantNode) (fields : Array FieldNode)
  (lists : Array ListRef) (pool : Array UInt32) (index : NameTables) (missing owner key : UInt32)

def declaredField (v : VariantNode) (start n : Nat) :=
  (List.range' start n).findSome? fun idx =>
    let row := field_node fields missing (list_at lists pool missing v.fields idx.toUInt64)
    if row.name == key then some row.ty else none

private theorem cursor_step (x bound : UInt64) (lt : x < bound) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (by
    change x.toNat + 1 < 2 ^ 64
    have h := UInt64.lt_iff_toNat_lt.mp lt
    have := bound.toNat_lt
    omega)

theorem field_loop (variant : VariantResume) (cut : FieldResume) (extra : Nat)
    (j jb i aBound : UInt64) (a : AdtNode) (v : VariantNode) (l bound : UInt64) (n : Nat)
    (range : l.toNat + n = bound.toNat) :
    let hit := (declaredField fields lists pool missing key v l.toNat n).map
      fun ty => some (ty, a.generics)
    fieldSteps variant (n + 1) cut j jb l bound i aBound a v
        adts key fields lists missing owner pool variants =
      hit.getD (variant (j + 1) jb i aBound a adts key fields lists missing owner pool variants) ∧
    «$block_declared_field_11$fuel» (m := Option) (extra + fieldCost n) j jb l bound i aBound a v
        adts key fields lists missing owner pool variants =
      hit.orElse (fun _ => «$block_declared_field_8$fuel» (m := Option) extra
        (j + 1) jb i aBound a adts key fields lists missing owner pool variants) := by
  induction n generalizing l with
  | zero =>
    have eq : l = bound := UInt64.toNat_inj.mp range
    subst l
    simp [fieldSteps, fieldCost, fieldExit, declaredField, Id.run, pure,
      «open_$block_declared_field_11», «$block_declared_field_11$fuel»,
      «open_$block_declared_field_13», «$block_declared_field_13$fuel»,
      «open_$block_declared_field_19», «$block_declared_field_19$fuel»]
  | succ n ih =>
    have lt : l < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := cursor_step l bound lt
    have tail := ih (l + 1) (by omega)
    have cost : extra + fieldCost (n + 1) = extra + fieldCost n + fieldBack := by
      unfold fieldCost; rw [Nat.mul_add, Nat.mul_one]; omega
    let row := field_node fields missing (list_at lists pool missing v.fields l)
    have lookup : declaredField fields lists pool missing key v l.toNat (n + 1) =
        (if row.name == key then some row.ty
          else declaredField fields lists pool missing key v (l + 1).toNat n) := by
      by_cases hit : row.name = key <;> unfold row at hit <;>
        simp [declaredField, List.range'_succ, next, row, hit]
    rw [lookup, cost, fieldSteps, fieldBack]
    by_cases found : row.name = key <;>
      simp only [row] at found ⊢ <;>
      simp [-UInt64.toNat_add, Id.run, pure, lt, found, «open_$block_declared_field_11»,
        «$block_declared_field_11$fuel», «open_$block_declared_field_12»,
        «$block_declared_field_12$fuel», «open_$block_declared_field_14»,
        «$block_declared_field_14$fuel», «open_$block_declared_field_15»,
        «$block_declared_field_15$fuel», «open_$block_declared_field_16»,
        «$block_declared_field_16$fuel», «open_$block_declared_field_18»,
        «$block_declared_field_18$fuel», tail.1, tail.2]

def variantAt (a : AdtNode) (j : UInt64) :=
  variant_node variants missing (list_at lists pool missing a.variants j)

def variantField (a : AdtNode) (start n : Nat) :=
  (List.range' start n).findSome? fun index =>
    let v := variantAt variants lists pool missing a index.toUInt64
    declaredField fields lists pool missing key v 0 (list_len lists v.fields).toNat

def variantExit : Nat := 4
def variantEnter : Nat := 2

def variantCost (a : AdtNode) : Nat → Nat → Nat
  | _, 0 => variantExit
  | start, n + 1 =>
    let v := variantAt variants lists pool missing a start.toUInt64
    variantCost a (start + 1) n + fieldCost (list_len lists v.fields).toNat + variantEnter

theorem variant_loop (adt : AdtResume) (cut : FieldResume) (k : VariantResume)
    (extra : Nat) (i aBound : UInt64) (a : AdtNode) (j bound : UInt64)
    (n : Nat) (range : j.toNat + n = bound.toNat) :
    let hit := (variantField variants fields lists pool missing key a j.toNat n).map
      fun ty => some (ty, a.generics)
    variantSteps cut adt (n + 1) k j bound i aBound a adts key fields lists missing owner pool variants =
      hit.getD (adt (i + 1) aBound adts key fields lists missing owner pool variants) ∧
    «$block_declared_field_8$fuel» (m := Option)
        (extra + variantCost variants lists pool missing a j.toNat n)
        j bound i aBound a adts key fields lists missing owner pool variants =
      hit.orElse (fun _ => «$block_declared_field_1$fuel» (m := Option)
        extra (i + 1) aBound adts key fields lists missing owner pool variants) := by
  induction n generalizing j with
  | zero =>
    have eq : j = bound := UInt64.toNat_inj.mp range
    subst j
    simp [variantSteps, variantCost, variantExit, variantField, Id.run, pure,
      «open_$block_declared_field_8», «$block_declared_field_8$fuel»,
      «open_$block_declared_field_10», «$block_declared_field_10$fuel»,
      «open_$block_declared_field_20», «$block_declared_field_20$fuel»,
      «open_$block_declared_field_21», «$block_declared_field_21$fuel»]
  | succ n ih =>
    have lt : j < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := cursor_step j bound lt
    have tail := ih (j + 1) (by omega)
    let v := variantAt variants lists pool missing a j
    let size := list_len lists v.fields
    let budget := extra + variantCost variants lists pool missing a (j + 1).toNat n
    have inner := field_loop adts variants fields lists pool missing owner key
      (variantSteps cut adt (n + 1) k) cut budget j bound i aBound a v 0 size size.toNat (by simp)
    have cost : extra + variantCost variants lists pool missing a j.toNat (n + 1) =
        budget + fieldCost size.toNat + variantEnter := by
      rw [variantCost]
      simp [budget, size, v, next, Nat.add_assoc]
    have lookup : variantField variants fields lists pool missing key a j.toNat (n + 1) =
        (declaredField fields lists pool missing key v 0 size.toNat).orElse fun _ =>
          variantField variants fields lists pool missing key a (j + 1).toNat n := by
      simp [variantField, List.range'_succ, List.findSome?_cons, Option.or, v, size, next]
      cases declaredField fields lists pool missing key (variantAt variants lists pool missing a j) 0
        (list_len lists (variantAt variants lists pool missing a j).fields).toNat <;> rfl
    rw [lookup, cost, variantSteps, variantEnter]
    simp [-UInt64.toNat_add, Id.run, pure, lt, «open_$block_declared_field_8»,
      «$block_declared_field_8$fuel», «open_$block_declared_field_9», «$block_declared_field_9$fuel»]
    rw [show variant_node variants missing (list_at lists pool missing a.variants j) = v from rfl]
    rw [inner.1, inner.2, tail.1, UInt64.toNat_zero]
    unfold budget
    rw [tail.2]
    cases declaredField fields lists pool missing key v 0 size.toNat <;> simp

/-- The type and the ADT generics of the first matching field, in declaration
order. -/
def declaredRow (start n : Nat) :=
  (List.range' start n).findSome? fun index =>
    let a := adt_node adts missing index.toUInt64
    if a.name == owner then
      (variantField variants fields lists pool missing key a 0 (list_len lists a.variants).toNat).map
        fun ty => (ty, a.generics)
    else none

def fieldDeclaration (start n : Nat) :=
  ((declaredRow adts variants fields lists pool missing owner key start n).map Prod.fst).getD missing

def adtEnter : Nat := 4
def adtSkip : Nat := 5
def adtExit : Nat := 2

def adtCost : Nat → Nat → Nat
  | _, 0 => adtExit
  | start, n + 1 =>
    let a := adt_node adts missing start.toUInt64
    adtCost (start + 1) n +
      if a.name == owner then
        variantCost variants lists pool missing a 0 (list_len lists a.variants).toNat + adtEnter
      else adtSkip

theorem adt_field_loop (cut : FieldResume) (k : VariantResume) (rest : AdtResume)
    (extra : Nat) (i bound : UInt64) (m n : Nat) (range : i.toNat + n = bound.toNat)
    (enough : n < m) :
    let result := declaredRow adts variants fields lists pool missing owner key i.toNat n
    adtSteps cut k m rest i bound adts key fields lists missing owner pool variants = result ∧
    «$block_declared_field_1$fuel» (m := Option)
        (extra + adtCost adts variants lists pool missing owner i.toNat n)
        i bound adts key fields lists missing owner pool variants = some result := by
  induction n generalizing i m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have eq : i = bound := UInt64.toNat_inj.mp range
    subst i
    simp [adtSteps, adtCost, adtExit, declaredRow, Id.run, pure, «open_$block_declared_field_1»,
      «$block_declared_field_1$fuel», «open_$block_declared_field_3», «$block_declared_field_3$fuel»]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have lt : i < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := cursor_step i bound lt
    have tail := ih (i + 1) m (by omega) (by omega)
    let a := adt_node adts missing i
    let size := list_len lists a.variants
    let budget := extra + adtCost adts variants lists pool missing owner (i + 1).toNat n
    by_cases matchOwner : a.name = owner
    · have middle := variant_loop adts variants fields lists pool missing owner key
        (adtSteps cut k m rest) cut k budget i bound a 0 size size.toNat (by simp)
      have cost : extra + adtCost adts variants lists pool missing owner i.toNat (n + 1) =
          budget + variantCost variants lists pool missing a 0 size.toNat + adtEnter := by
        rw [adtCost]
        simp [budget, next, ← show a = adt_node adts missing i from rfl, matchOwner, size, Nat.add_assoc]
      have lookup : declaredRow adts variants fields lists pool missing owner key i.toNat (n + 1) =
          ((variantField variants fields lists pool missing key a 0 size.toNat).map
            fun ty => (ty, a.generics)).orElse fun _ =>
              declaredRow adts variants fields lists pool missing owner key (i + 1).toNat n := by
        simp [declaredRow, List.range'_succ, List.findSome?_cons, next, size,
          ← show a = adt_node adts missing i from rfl, matchOwner]
        cases variantField variants fields lists pool missing key a 0 (list_len lists a.variants).toNat <;> rfl
      rw [lookup, cost, adtSteps, adtEnter]
      simp [-UInt64.toNat_add, Id.run, pure, lt, ← show a = adt_node adts missing i from rfl,
        matchOwner, «open_$block_declared_field_1», «$block_declared_field_1$fuel»,
        «open_$block_declared_field_2», «$block_declared_field_2$fuel»,
        «open_$block_declared_field_5», «$block_declared_field_5$fuel»,
        «open_$block_declared_field_6», «$block_declared_field_6$fuel»]
      simp only [UInt64.toNat_zero] at middle
      rw [middle.1, middle.2, tail.1]
      unfold budget
      rw [tail.2]
      cases variantField variants fields lists pool missing key a 0 size.toNat <;> simp
    · have cost : extra + adtCost adts variants lists pool missing owner i.toNat (n + 1) =
          budget + adtSkip := by
        rw [adtCost]
        simp [budget, next, ← show a = adt_node adts missing i from rfl, matchOwner, Nat.add_assoc]
      have lookup : declaredRow adts variants fields lists pool missing owner key i.toNat (n + 1) =
          declaredRow adts variants fields lists pool missing owner key (i + 1).toNat n := by
        simp [declaredRow, List.range'_succ, next,
          ← show a = adt_node adts missing i from rfl, matchOwner]
      rw [lookup, cost, adtSteps, adtSkip]
      simpa [-UInt64.toNat_add, Id.run, pure, lt, ← show a = adt_node adts missing i from rfl,
        matchOwner, «open_$block_declared_field_1», «$block_declared_field_1$fuel»,
        «open_$block_declared_field_2», «$block_declared_field_2$fuel»,
        «open_$block_declared_field_4», «$block_declared_field_4$fuel»,
        «open_$block_declared_field_20», «$block_declared_field_20$fuel»,
        «open_$block_declared_field_21», «$block_declared_field_21$fuel», budget] using tail

/- The scan starts at `first_adt`. Every ADT below that row has another name, so
it answers as a scan of every row does. -/

/-- The row `adt_node` reads is never past the one asked for. -/
theorem adt_node_row (i : UInt64) (inside : i.toNat < adts.size) :
    ∃ k : Fin adts.size, k.val ≤ i.toNat ∧ adt_node adts missing i = adts[k] := by
  have small : i.toNat % 2 ^ 32 ≤ i.toNat := Nat.mod_le ..
  refine ⟨⟨i.toNat % 2 ^ 32, by omega⟩, small, ?_⟩
  have narrow : (UInt32.ofInt ↑i.toNat).toNat = i.toNat % 2 ^ 32 := by
    simp [UInt32.ofInt]; omega
  have wide : (UInt64.ofInt ((i.toNat : Int) % 4294967296)).toNat =
      i.toNat % 4294967296 := by
    have := i.toNat_lt
    simp [UInt64.ofInt]; omega
  have found : i.toNat % 2 ^ 32 < adts.size := by omega
  simp [adt_node, narrow, wide, found, Id.run, pure]

theorem first_adt_value :
    first_adt adts index.aliases index.count index.graph owner =
      if indexed adts index.aliases index.graph then
        match table_row adts index.aliases index.count index.graph 1 owner with
        | some row => if row < adts.size.toUInt64 then row else adts.size.toUInt64
        | none => adts.size.toUInt64
      else 0 := by
  cases built : indexed adts index.aliases index.graph
  · simp [first_adt, built, Id.run, pure]
  · cases found : table_row adts index.aliases index.count index.graph 1 owner with
    | none => simp [first_adt, built, found, Id.run, pure]
    | some row =>
      by_cases low : row < adts.size.toUInt64 <;>
        simp [first_adt, built, found, low, Id.run, pure]

theorem first_adt_skips (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) :
    let start := (first_adt adts index.aliases index.count index.graph owner).toNat
    start ≤ adts.size ∧
      ∀ j, j < start → (adt_node adts missing j.toUInt64).name ≠ owner := by
  have width : adts.size.toUInt64.toNat = adts.size := Nat.mod_eq_of_lt fits
  dsimp only
  rw [first_adt_value]
  cases built : indexed adts index.aliases index.graph with
  | false => exact ⟨Nat.zero_le _, fun j low => absurd low (Nat.not_lt_zero _)⟩
  | true =>
    have held := tables owner built
    have row : ∀ j, j < adts.size → ∃ k : Fin adts.size, k.val ≤ j ∧
        adt_node adts missing j.toUInt64 = adts[k] := by
      intro j inside
      have exact_ : j.toUInt64.toNat = j := Nat.mod_eq_of_lt (Nat.lt_trans inside fits)
      have := adt_node_row adts missing j.toUInt64 (by omega)
      rwa [exact_] at this
    simp only [↓reduceIte]
    cases found : matching adts AdtNode.name owner with
    | none =>
      have absent : ∀ k : Fin adts.size, adts[k].name ≠ owner := by
        intro k same
        exact List.find?_eq_none.mp found k (List.mem_finRange k) (beq_iff_eq.mpr same)
      have bound : (match table_row adts index.aliases index.count index.graph 1 owner with
          | some row => if row < adts.size.toUInt64 then row else adts.size.toUInt64
          | none => adts.size.toUInt64).toNat ≤ adts.size := by
        split
        next =>
          split
          next low =>
            have := UInt64.lt_iff_toNat_lt.mp low
            omega
          next => omega
        next => omega
      refine ⟨bound, fun j low => ?_⟩
      obtain ⟨k, _, read⟩ := row j (Nat.lt_of_lt_of_le low bound)
      rw [read]
      exact absent k
    | some first =>
      have scan := row_scan adts AdtNode.name owner fits
      rw [found] at scan
      simp only [Option.map_some, Option.getD_some] at scan
      have there := nominal_row_exact adts index.aliases owner
      simp only [adt_hit_exact, alias_hit_exact] at there
      change _ = declarationLookup adts index.aliases AdtNode.name TypeAliasNode.name owner at there
      rw [emitted_lookup] at there
      have short : first_match (fun j => row_matches adts AdtNode.name j owner) 0 adts.size.toUInt64 ≠
          adts.size.toUInt64 := by
        intro same
        rw [same, width] at scan
        have := first.isLt
        omega
      simp only [bne_iff_ne, ne_eq, short, not_false_eq_true, ↓reduceIte] at there
      have read := held.read
      rw [there] at read
      simp only [↓reduceIte] at read
      have low : first_match (fun j => row_matches adts AdtNode.name j owner) 0 adts.size.toUInt64 <
          adts.size.toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, scan, width]
        exact first.isLt
      simp only [read, ite_eq_left low, scan]
      refine ⟨Nat.le_of_lt first.isLt, fun j below => ?_⟩
      obtain ⟨k, under, value⟩ := row j (Nat.lt_trans below first.isLt)
      rw [value]
      intro same
      have split := (List.find?_eq_some_iff_getElem.mp found).2
      obtain ⟨at_, inside, here, before⟩ := split
      have position : at_ = first.val := by
        have := congrArg Fin.val here
        simpa using this
      have miss := before k.val (by omega)
      simp at miss same
      exact miss same

theorem declared_row_skips (start : Nat) (below : start ≤ adts.size)
    (other : ∀ j, j < start → (adt_node adts missing j.toUInt64).name ≠ owner) :
    declaredRow adts variants fields lists pool missing owner key 0 adts.size =
      declaredRow adts variants fields lists pool missing owner key start (adts.size - start) := by
  have split : List.range' 0 adts.size =
      List.range' 0 start ++ List.range' start (adts.size - start) := by
    have joined := List.range'_append_1 (s := 0) (m := start) (n := adts.size - start)
    rw [Nat.zero_add] at joined
    rw [joined, Nat.add_sub_cancel' below]
  unfold declaredRow
  rw [split, List.findSome?_append]
  have none_ : ((List.range' 0 start).findSome? fun index =>
      let a := adt_node adts missing index.toUInt64
      if a.name == owner then
        (variantField variants fields lists pool missing key a 0 (list_len lists a.variants).toNat).map
          fun ty => (ty, a.generics)
      else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro j member
    have low : j < start := by
      have := (List.mem_range'_1.mp member).2
      omega
    exact ite_eq_right (fun same => other j low (beq_iff_eq.mp same))
  rw [none_, Option.none_or]

def declaredExec (cut : FieldResume) (k : VariantResume) (rest : AdtResume) :=
  «open_declared_field» («open_$block_declared_field_0» (adtSteps cut k (adts.size + 1) rest))
    adts variants fields lists pool missing index.aliases index.count index.graph owner key

def declaredEntryCost : Nat := 2

def declaredCost : Nat :=
  let start := (first_adt adts index.aliases index.count index.graph owner).toNat
  adtCost adts variants lists pool missing owner start (adts.size - start) + declaredEntryCost

theorem declared_field_exact (cut : FieldResume) (k : VariantResume) (rest : AdtResume)
    (extra : Nat) (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) :
    let answer := declaredRow adts variants fields lists pool missing owner key 0 adts.size
    declaredExec adts variants fields lists pool index missing owner key cut k rest = answer ∧
    «declared_field$fuel» (m := Option)
        (extra + declaredCost adts variants lists pool index missing owner)
        adts variants fields lists pool missing index.aliases index.count index.graph owner key =
      some answer := by
  have width : adts.size.toUInt64.toNat = adts.size := Nat.mod_eq_of_lt fits
  obtain ⟨below, other⟩ := first_adt_skips adts index missing owner fits tables
  have start := adt_field_loop adts variants fields lists pool missing owner key cut k rest extra
    (first_adt adts index.aliases index.count index.graph owner) adts.size.toUInt64 (adts.size + 1)
    (adts.size - (first_adt adts index.aliases index.count index.graph owner).toNat)
    (by rw [width]; exact Nat.add_sub_cancel' below) (by omega)
  dsimp only
  rw [declared_row_skips adts variants fields lists pool missing owner key _ below other]
  simpa [declaredExec, declaredCost, declaredEntryCost, «open_declared_field»,
    «open_$block_declared_field_0», «declared_field$fuel», «$block_declared_field_0$fuel»,
    Id.run, pure] using start

def fieldTypeExec (cut : FieldResume) (k : VariantResume) (rest : AdtResume) :=
  ((declaredExec adts variants fields lists pool index missing owner key cut k rest).map
    Prod.fst).getD missing

def fieldEntryCost : Nat := 1

theorem field_type_exact (cut : FieldResume) (k : VariantResume) (rest : AdtResume)
    (extra : Nat) (fits : adts.size < 2 ^ 64) (tables : index.Holds adts) :
    let answer := fieldDeclaration adts variants fields lists pool missing owner key 0 adts.size
    fieldTypeExec adts variants fields lists pool index missing owner key cut k rest = answer ∧
    «field_type$fuel» (m := Option)
        (extra + declaredCost adts variants lists pool index missing owner + fieldEntryCost)
        adts variants fields lists pool missing index.aliases index.count index.graph owner key =
      some answer := by
  have found := declared_field_exact adts variants fields lists pool index missing owner key
    cut k rest extra fits tables
  dsimp only at found ⊢
  refine ⟨by rw [fieldTypeExec, found.1, fieldDeclaration], ?_⟩
  simp only [fieldEntryCost, «field_type$fuel», found.2]
  rw [fieldDeclaration]
  cases declaredRow adts variants fields lists pool missing owner key 0 adts.size <;> rfl

def missingExpr : ExprNode := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem receiver_expr_exact (exprs : Array ExprNode) (index : UInt32) :
    receiver_expr exprs index = (exprs[index.toNat]?).getD missingExpr := by
  simp [receiver_expr, read_expr, arena_width, Id.run, pure]
  cases exprs[index.toNat]? <;> rfl

theorem receiver_variant_exact (index : UInt32) :
    variant_node variants missing index = (variants[index.toNat]?).getD ⟨missing, missing, false⟩ := by
  simp [variant_node, arena_width, Id.run, pure]
  cases variants[index.toNat]? <;> rfl

def unknownModality : UInt8 := 3

theorem receiver_field_exact (index : UInt32) :
    field_node fields missing index =
      (fields[index.toNat]?).getD ⟨missing, missing, unknownModality, 0⟩ := by
  simp [field_node, arena_width, Id.run, pure]
  cases fields[index.toNat]? <;> rfl

theorem receiver_adt_exact (index : UInt64) (fits : index.toNat < 2 ^ 32) :
    adt_node adts missing index =
      (adts[index.toNat]?).getD ⟨missing, 0, missing, missing, false, false, 0, false, 0, 0⟩ := by
  have width : (UInt32.ofInt ↑index.toNat).toNat = index.toNat := by
    simp [UInt32.ofInt]; omega
  have wide : (UInt64.ofInt ↑index.toNat).toNat = index.toNat := by
    have := index.toNat_lt
    simp [UInt64.ofInt]; omega
  simp [adt_node, wide, width, Id.run, pure]
  cases adts[index.toNat]? <;> rfl

def exprRead (exprs : Array ExprNode) (index : UInt32) :=
  (exprs[index.toNat]?).getD missingExpr

/-- Field paths of a self receiver, with every table supplied by the
projection. The implementation and field searches use arbitrary cuts. -/
theorem self_projection (impls : Array ImplNode) (types : Array TypeNode)
    (exprs : Array ExprNode) (fieldCut : FieldResume) (variantCut : VariantResume)
    (adtCut : AdtResume) (methodCut : MethodResume) (implCut : ImplResume) (k : OwnerResume)
    (extra : Nat) (fitAdt : adts.size < 2 ^ 64) (fitImpl : impls.size < 2 ^ 64)
    {x root : ExprNode} {keys : List UInt32} (path : ReceiverPath (exprRead exprs) x keys root)
    (selfName caller : UInt32) (tables : index.Holds adts) :
    let lookup := fun fid => implOwnerExec impls types lists pool missing fid methodCut implCut
    let field := fun o f =>
      fieldTypeExec adts variants fields lists pool index missing o f fieldCut variantCut adtCut
    let expected := receiverOwner (firstOwner impls types lists pool missing)
      (fun o f => fieldDeclaration adts variants fields lists pool missing o f 0 adts.size)
      (type_name types missing) selfName missing caller keys root
    ownerSteps (keys.length + 1 + extra) k (receiver_expr exprs) lookup field
      (type_name types missing) selfName missing caller x = expected ∧
    «self_owner$fuel» (m := Option) (ownerFuel keys.length + extra) (receiver_expr exprs)
      lookup field (type_name types missing) selfName missing caller x = some expected := by
  have read : receiver_expr exprs = exprRead exprs := funext (receiver_expr_exact exprs)
  have typesOf : (fun o f =>
      fieldTypeExec adts variants fields lists pool index missing o f fieldCut variantCut adtCut) =
      (fun o f => fieldDeclaration adts variants fields lists pool missing o f 0 adts.size) := by
    funext o f
    exact (field_type_exact adts variants fields lists pool index missing o f
      fieldCut variantCut adtCut extra fitAdt tables).1
  dsimp only
  rw [read, typesOf]
  exact enclosing_receiver impls types lists pool missing methodCut implCut extra fitImpl
    (exprRead exprs) path _ _ selfName caller k

end
end Vesper.ModalCorrespondence
