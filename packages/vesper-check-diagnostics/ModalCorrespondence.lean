import ModalExtracted

/-!
The update in modal_transfer.ves is re-extracted before replay. The row pass
reads each declaration's inputs from a snapshot and sees earlier declarations'
writes. Flattening the pass to individual edge updates preserves its result.
Each changed pass adds at least one previously absent bit. At convergence
the table contains exactly those facts justified by finite masked paths.

The word-level crossing tests below characterize those paths for explicit
annotations, defaults and function signatures. Their formulas follow
modal_types.ves and modal_signatures.ves by transcription. Extracting those
formulas, resolving source types to rows, validating fields and enforcing
the separate usage order all remain distinct proof obligations.
-/

namespace Vesper.ModalCorrespondence

abbrev Bit := Fin 64
abbrev Table (n : Nat) := Fin n → UInt64

def has (w : UInt64) (b : Bit) : Bool := w.toBitVec.getLsbD b.val

theorem emitted_merge (old child mask : UInt64) (b : Bit) :
    has (merge_facts old child mask) b = true ↔
      has old b = true ∨ (has child b = true ∧ has mask b = true) := by
  change has (old ||| (child &&& mask)) b = true ↔ _
  simp [has]

structure Edge (n : Nat) where
  parent : Fin n
  child : Fin n
  mask : UInt64

variable {n : Nat}

def write (g : Table n) (e : Edge n) : Table n :=
  fun v => if v = e.parent then merge_facts (g v) (g e.child) e.mask else g v

def sweep (es : List (Edge n)) (g : Table n) : Table n := es.foldl write g

def iterate (es : List (Edge n)) (g : Table n) : Nat → Table n
  | 0 => g
  | k + 1 => sweep es (iterate es g k)

private theorem write_iff (g : Table n) (e : Edge n) (v : Fin n) (b : Bit) :
    has (write g e v) b = true ↔ has (g v) b = true ∨
      (v = e.parent ∧ has (g e.child) b = true ∧ has e.mask b = true) := by
  unfold write
  split <;> simp_all [emitted_merge]

private theorem retains (es : List (Edge n)) (g : Table n) {v : Fin n} {b : Bit}
    (h : has (g v) b = true) : has (sweep es g v) b = true := by
  induction es generalizing g with
  | nil => exact h
  | cons e tail ih => exact ih (write g e) ((write_iff ..).mpr (.inl h))

private theorem inherits (es : List (Edge n)) (g : Table n) {e : Edge n} {b : Bit}
    (mem : e ∈ es) (child : has (g e.child) b = true) (mask : has e.mask b = true) :
    has (sweep es g e.parent) b = true := by
  induction es generalizing g with
  | nil => cases mem
  | cons first tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact retains tail _ ((write_iff ..).mpr (.inr ⟨rfl, child, mask⟩))
    · exact ih (write g first) rest ((write_iff ..).mpr (.inl child))

private def coords (n : Nat) : List (Fin n × Bit) :=
  (List.finRange n).flatMap fun v => (List.finRange 64).map (v, ·)

def missing (g : Table n) : List (Fin n × Bit) :=
  (coords n).filter fun p => !has (g p.1) p.2

private theorem absent (g : Table n) (v : Fin n) (b : Bit) :
    (v, b) ∈ missing g ↔ has (g v) b = false := by
  simp [missing, coords]

private theorem decrease (es : List (Edge n)) (g : Table n) (h : sweep es g ≠ g) :
    (missing (sweep es g)).length < (missing g).length := by
  let p : Fin n × Bit → Bool := fun x => !has (sweep es g x.1) x.2
  have sub : (missing (sweep es g)).Sublist (missing g) := by
    have eq : missing (sweep es g) = (missing g).filter p := by
      unfold missing
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      unfold p
      cases old : has (g x.1) x.2 with
      | false => simp
      | true => simp [retains es g old]
    rw [eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro ge
  have same := sub.eq_of_length_le ge
  apply h
  funext v
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := absent (sweep es g) v ⟨i, hi⟩
  rw [same, absent] at eq
  simp only [has] at eq
  exact Bool.eq_iff_iff.mpr (by grind)

/-- A no-change sweep occurs within the initial number of unset bits,
including on empty graphs, self edges and mutually recursive aliases. -/
theorem converges (es : List (Edge n)) (g : Table n) :
    ∃ k ≤ (missing g).length, sweep es (iterate es g k) = iterate es g k := by
  have bound (fuel : Nat) (enough : (missing g).length ≤ fuel) :
      ∃ k ≤ fuel, sweep es (iterate es g k) = iterate es g k := by
    induction fuel generalizing g with
    | zero =>
      refine ⟨0, Nat.le_refl _, ?_⟩
      change sweep es g = g
      apply Classical.byContradiction
      intro h
      have := decrease es g h
      omega
    | succ fuel ih =>
      by_cases stable : sweep es g = g
      · exact ⟨0, Nat.zero_le _, stable⟩
      have := decrease es g stable
      obtain ⟨k, le, fixed⟩ := ih (sweep es g) (by omega)
      have shift (i : Nat) : iterate es g (i + 1) = iterate es (sweep es g) i := by
        induction i with
        | zero => rfl
        | succ i hyp => exact congrArg (sweep es) hyp
      exact ⟨k + 1, Nat.succ_le_succ le, by rw [shift]; exact fixed⟩
  exact bound _ (Nat.le_refl _)

inductive Justified (es : List (Edge n)) (g : Table n) (b : Bit) : Fin n → Prop where
  | seed {v} : has (g v) b = true → Justified es g b v
  | via {e} : e ∈ es → has e.mask b = true →
      Justified es g b e.child → Justified es g b e.parent

theorem exact_restrictions (es : List (Edge n)) (g : Table n) (k : Nat)
    (done : sweep es (iterate es g k) = iterate es g k) (v : Fin n) (b : Bit) :
    has (iterate es g k v) b = true ↔ Justified es g b v := by
  constructor
  · let sound (s : Table n) := ∀ w, has (s w) b = true → Justified es g b w
    have pass (s : Table n) (initial : sound s) : sound (sweep es s) := by
      have aux (tail : List (Edge n)) (sub : tail ⊆ es) : sound (sweep tail s) := by
        induction tail generalizing s with
        | nil => exact initial
        | cons e rest ih =>
          apply ih (write s e) _ (fun _ h => sub (List.mem_cons_of_mem _ h))
          intro w hw
          rcases (write_iff ..).mp hw with prev | ⟨rfl, child, mask⟩
          · exact initial _ prev
          · exact .via (sub List.mem_cons_self) mask (initial _ child)
      exact aux es (fun _ h => h)
    have all (i : Nat) : sound (iterate es g i) := by
      induction i with
      | zero => exact fun _ h => .seed h
      | succ i ih => exact pass _ ih
    exact all k v
  · intro path
    induction path with
    | seed h =>
      clear done
      induction k with
      | zero => exact h
      | succ k ih => exact retains es _ ih
    | via mem mask _ ih =>
      rw [← done]
      exact inherits es _ mem ih mask

/-- Run a sufficient number of passes without taking a fixed point as input. -/
def solve (es : List (Edge n)) (g : Table n) : Table n :=
  iterate es g (missing g).length

theorem stable_solution (es : List (Edge n)) (g : Table n) :
    sweep es (solve es g) = solve es g := by
  obtain ⟨k, le, fixed⟩ := converges es g
  unfold solve
  generalize (missing g).length = limit at le ⊢
  induction le with
  | refl => exact fixed
  | step _ ih => rw [iterate, ih]; exact ih

/-- Masks compose by intersection. A zero mask still describes a path,
but no restriction traverses it. The empty path passes every bit. -/
inductive Path (es : List (Edge n)) : Fin n → Fin n → UInt64 → Prop where
  | here (v) : Path es v v (~~~0)
  | step {e v mask} : e ∈ es → Path es e.child v mask →
      Path es e.parent v (e.mask &&& mask)

def Origin (es : List (Edge n)) (g : Table n) (v : Fin n) (b : Bit) : Prop :=
  ∃ u mask, Path es v u mask ∧ has mask b = true ∧ has (g u) b = true

/-- Each bit has its own witness. Different restrictions in a row need
not originate in the same field, variant, or even the same declaration. -/
theorem solution_paths (es : List (Edge n)) (g : Table n) (v : Fin n) (b : Bit) :
    has (solve es g v) b = true ↔ Origin es g v b := by
  rw [solve, exact_restrictions es g _ (stable_solution es g)]
  constructor
  · intro path
    induction path with
    | seed h =>
      refine ⟨_, _, .here _, ?_, h⟩
      change (~~~(0 : BitVec 64)).getLsbD b.val = true
      rw [BitVec.getLsbD_not]
      simp [b.isLt]
    | via mem allowed _ ih =>
      obtain ⟨u, mask, path, along, seed⟩ := ih
      exact ⟨u, _, .step mem path, by simp_all [has], seed⟩
  · rintro ⟨u, mask, path, along, seed⟩
    induction path with
    | here => exact .seed seed
    | step mem _ ih =>
      simp [has] at along
      exact .via mem along.1 (ih along.2 seed)

/-- An inclusion test limited by a caller-supplied mask, as for variance
checks that compare a projection of the two restriction words. -/
def fits (actual expected mask : UInt64) : Prop :=
  merge_facts expected actual mask = expected

private theorem fits_iff (actual expected mask : UInt64) :
    fits actual expected mask ↔ ∀ b, has mask b = true → has actual b = true →
      has expected b = true := by
  constructor
  · intro eq b m a
    unfold fits at eq
    rw [← eq]
    exact (emitted_merge ..).mpr (.inr ⟨a, m⟩)
  · intro le
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let b : Bit := ⟨i, hi⟩
    change has _ b = has expected b
    apply Bool.eq_iff_iff.mpr
    rw [emitted_merge]
    exact ⟨fun h => h.elim id (fun ⟨a, m⟩ => le b m a), Or.inl⟩

/-- Every masked crossing, including through recursive declarations, is
accepted exactly when every relevant incoming path has a witness at the
destination. The path lengths, graph sizes, masks and seeds are independent. -/
theorem crossing_paths {m : Nat} (es : List (Edge n)) (g : Table n) (v : Fin n)
    (fs : List (Edge m)) (h : Table m) (w : Fin m) (mask : UInt64) :
    fits (solve es g v) (solve fs h w) mask ↔
      ∀ b, has mask b = true → Origin es g v b → Origin fs h w b := by
  simp only [fits_iff, solution_paths]

/-- Any number of accepted specializations preserves every restriction
which the masks on all intervening steps retain. -/
inductive Crossings : UInt64 → UInt64 → UInt64 → Prop where
  | here (x) : Crossings x x (~~~0)
  | step {x y z mask rest} : fits x y mask → Crossings y z rest →
      Crossings x z (mask &&& rest)

theorem crossing_chain {actual expected mask : UInt64}
    (ok : Crossings actual expected mask) : fits actual expected mask := by
  induction ok with
  | here => exact (fits_iff ..).mpr fun _ _ h => h
  | step first _ ih =>
    rw [fits_iff] at first ih ⊢
    intro b m h
    simp [has] at m
    exact ih b m.2 (first b m.1 h)

/- The following word formulas mirror modal_types.ves. Only merge_facts
is currently emitted by the extractor. The usage check below detects
contradictory annotations. The separate ownership checker compares the
concrete usage of the value with the declared usage floor. -/

inductive Axis where
  | portability
  | contention
  | order

-- Bit positions of the MODE_*_BIT constants in vesper-front/src/parse.ves.
def positive : Axis → Bit
  | .portability => 3
  | .contention => 5
  | .order => 7

def restriction : Axis → Bit
  | .portability => 4
  | .contention => 6
  | .order => 8

def flag (b : Bit) : UInt64 := .ofBitVec (BitVec.twoPow 64 b.val)
def usageMask : UInt64 := flag 0 ||| flag 1 ||| flag 2

private theorem flag_has (b c : Bit) :
    has (flag b) c = true ↔ b = c := by
  simp only [has, flag, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_twoPow, b.isLt]
  simp [Fin.ext_iff]

private theorem flag_absent (w : UInt64) (b : Bit) :
    w &&& flag b = 0 ↔ has w b = false := by
  constructor
  · intro h
    have eq := congrArg (fun t => has t b) h
    simp only [has, UInt64.toBitVec_and, BitVec.getLsbD_and] at eq
    have self : has (flag b) b = true := (flag_has ..).mpr rfl
    change (has w b && has (flag b) b) = has 0 b at eq
    rw [self, Bool.and_true] at eq
    exact eq.trans (by simp [has])
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let c : Bit := ⟨i, hi⟩
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_zero,
      BitVec.getLsbD_zero]
    change (has w c && has (flag b) c) = false
    rw [Bool.and_eq_false_imp]
    intro present
    rw [← Bool.not_eq_true]
    intro eq
    have := (flag_has ..).mp eq
    rw [← this, h] at present
    contradiction

def malformedUsage (required : UInt64) : Bool :=
  let usage := required &&& usageMask
  usage != 0 && (usage &&& (usage - 1)) != 0

def conflict (actual required : UInt64) : Bool :=
  let both := actual ||| required
  let blocked := fun axis =>
    (required &&& flag (positive axis)) != 0 &&
    (both &&& flag (restriction axis)) != 0
  malformedUsage required || blocked .portability || blocked .contention || blocked .order

private def demand (bits : UInt64) (axis : Axis) : UInt64 :=
  if (bits &&& flag (restriction axis)) == 0 then flag (positive axis) else 0

def defaults (bits : UInt64) : UInt64 :=
  demand bits .portability ||| demand bits .contention ||| demand bits .order

private theorem flag_present (w : UInt64) (b : Bit) :
    (w &&& flag b != 0) = true ↔ has w b = true := by
  simp [flag_absent]

private theorem has_union (x y : UInt64) (b : Bit) :
    has (x ||| y) b = true ↔ has x b = true ∨ has y b = true := by
  simp [has]

private theorem conflict_iff (actual required : UInt64) :
    conflict actual required = true ↔ malformedUsage required = true ∨
      ∃ axis, has required (positive axis) = true ∧
        (has actual (restriction axis) = true ∨ has required (restriction axis) = true) := by
  simp only [conflict, Bool.or_eq_true, Bool.and_eq_true, flag_present, has_union]
  constructor
  · rintro (((h | h) | h) | h)
    · exact .inl h
    · exact .inr ⟨.portability, h⟩
    · exact .inr ⟨.contention, h⟩
    · exact .inr ⟨.order, h⟩
  · rintro (bad | ⟨axis, h⟩)
    · exact .inl (.inl (.inl bad))
    cases axis with
    | portability => exact .inl (.inl (.inr h))
    | contention => exact .inl (.inr h)
    | order => exact .inr h

/-- At an arbitrary annotation, failure is witnessed by either malformed
usage, a contradictory annotation, or a restriction reaching the crossing. -/
theorem conflict_paths (es : List (Edge n)) (g : Table n) (v : Fin n) (required : UInt64) :
    conflict (solve es g v) required = true ↔ malformedUsage required = true ∨
      ∃ axis, has required (positive axis) = true ∧
        (Origin es g v (restriction axis) ∨ has required (restriction axis) = true) := by
  simp only [conflict_iff, solution_paths]

private theorem demand_bit (w : UInt64) (a : Axis) (b : Bit) :
    has (demand w a) b = true ↔ positive a = b ∧ has w (restriction a) = false := by
  simp only [demand, beq_iff_eq, flag_absent]
  split
  · simp_all [flag_has]
  · simp_all [has]

private theorem demanded (w : UInt64) (a : Axis) :
    has (defaults w) (positive a) = true ↔ has w (restriction a) = false := by
  cases a <;> simp [defaults, has_union, demand_bit, positive]

private theorem default_unrestricted (w : UInt64) (a : Axis) :
    has (defaults w) (restriction a) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  cases a <;> simp [defaults, has_union, demand_bit, positive, restriction]

private theorem default_usage (w : UInt64) : malformedUsage (defaults w) = false := by
  have empty : defaults w &&& usageMask = 0 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let b : Bit := ⟨i, hi⟩
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
    change (has (defaults w) b && has usageMask b) = false
    rw [Bool.and_eq_false_imp]
    simp only [defaults, has_union, demand_bit, usageMask, Bool.eq_false_iff]
    rintro ((⟨eq, _⟩ | ⟨eq, _⟩) | ⟨eq, _⟩) <;> rw [← eq] <;> decide
  simp [malformedUsage, empty]

def axisMask := flag (restriction .portability) ||| flag (restriction .contention) |||
  flag (restriction .order)

private theorem axis_mask_iff (b : Bit) :
    has axisMask b = true ↔ ∃ a, restriction a = b := by
  simp only [axisMask, has_union, flag_has]
  constructor
  · rintro ((p | c) | o)
    · exact ⟨.portability, p⟩
    · exact ⟨.contention, c⟩
    · exact ⟨.order, o⟩
  · rintro ⟨a, eq⟩
    cases a <;> simp [eq]

/-- The exact default-demand test reduces to containment on the three
restriction axes. No usage, ownership, isolation or presence bit is tested
by this comparison. -/
theorem default_crossing (actual expected : UInt64) :
    conflict actual (defaults expected) = false ↔ fits actual expected axisMask := by
  rw [Bool.eq_false_iff, ne_eq, conflict_iff, fits_iff]
  simp only [default_usage, demanded, default_unrestricted, Bool.false_eq_true, or_false,
    false_or, axis_mask_iff]
  constructor
  · rintro ok _ ⟨a, rfl⟩ haveBit
    cases h : has expected (restriction a) with
    | true => rfl
    | false => exact False.elim (ok ⟨a, h, haveBit⟩)
  · rintro ok ⟨a, missingBit, haveBit⟩
    rw [ok _ ⟨a, rfl⟩ haveBit] at missingBit
    contradiction

/-- The resolved signature entries inspected by modal_signatures.contract.
The two parameter lists have already been arity-checked. Presence markers
refer to the unprojected types, independently of their restriction words. -/
structure Signature (n arity : Nat) where
  result : Fin n
  inferred : UInt64
  resultErased : Bool
  argument : Fin arity → Fin n
  argumentErased : Fin arity → Bool

variable {m arity : Nat}

def acceptsSignature (actual : Signature n arity) (expected : Signature m arity)
    (source : Table n) (target : Table m) : Prop :=
  actual.resultErased = expected.resultErased ∧
  conflict (source actual.result ||| actual.inferred)
    (defaults (target expected.result ||| expected.inferred)) = false ∧
  ∀ i, actual.argumentErased i = expected.argumentErased i ∧
    conflict (target (expected.argument i)) (defaults (source (actual.argument i))) = false

private theorem fits_axes (actual expected : UInt64) :
    fits actual expected axisMask ↔ ∀ a, has actual (restriction a) = true →
      has expected (restriction a) = true := by
  rw [fits_iff]
  simp only [axis_mask_iff]
  constructor
  · exact fun ok a => ok _ ⟨a, rfl⟩
  · rintro ok _ ⟨a, rfl⟩
    exact ok a

/-- Higher-order crossings check every output origin covariantly and every
argument origin contravariantly. Closure inference can supply a missing
result restriction on either side, but cannot change presence. -/
theorem signature_paths (actual : Signature n arity) (expected : Signature m arity)
    (es : List (Edge n)) (g : Table n) (fs : List (Edge m)) (h : Table m) :
    acceptsSignature actual expected (solve es g) (solve fs h) ↔
      actual.resultErased = expected.resultErased ∧
      (∀ a, (Origin es g actual.result (restriction a) ∨
        has actual.inferred (restriction a) = true) →
        (Origin fs h expected.result (restriction a) ∨
        has expected.inferred (restriction a) = true)) ∧
      ∀ i, actual.argumentErased i = expected.argumentErased i ∧
        ∀ a, Origin fs h (expected.argument i) (restriction a) →
          Origin es g (actual.argument i) (restriction a) := by
  simp only [acceptsSignature, default_crossing, fits_axes, has_union, solution_paths]

/- graph_of reads all the fields of one declaration against the same
snapshot, then stores the result once. A field can refer to arbitrarily
many children, as when an applied type contains a tuple of type arguments.
Constant inputs can be represented by seeded vertices without defining rows.
The bridge below works on resolved dependencies. It does not assume that
the source resolver found all and only the intended dependencies. -/

structure Field (n : Nat) where
  inputs : List (Fin n)
  mask : UInt64

structure Row (n : Nat) where
  owner : Fin n
  fields : List (Field n)

def rowEdges (r : Row n) : List (Edge n) :=
  r.fields.flatMap fun f => f.inputs.map fun child => ⟨r.owner, child, f.mask⟩

def readInputs (g : Table n) (xs : List (Fin n)) (initial : UInt64) : UInt64 :=
  xs.foldl (fun word i => word ||| g i) initial

def readFields (g : Table n) (fields : List (Field n)) (initial : UInt64) : UInt64 :=
  fields.foldl (fun old f => merge_facts old (readInputs g f.inputs 0) f.mask) initial

def commit (g : Table n) (r : Row n) : Table n :=
  fun v => if v = r.owner then readFields g r.fields (g v) else g v

private theorem read_inputs (g : Table n) (xs : List (Fin n)) (initial : UInt64) (b : Bit) :
    has (readInputs g xs initial) b = true ↔ has initial b = true ∨
      ∃ i ∈ xs, has (g i) b = true := by
  induction xs generalizing initial with
  | nil => simp [readInputs]
  | cons i xs ih =>
    change has (readInputs g xs (initial ||| g i)) b = true ↔ _
    rw [ih, has_union]
    simp [or_assoc]

private theorem read_fields (g : Table n) (fields : List (Field n)) (initial : UInt64)
    (b : Bit) : has (readFields g fields initial) b = true ↔ has initial b = true ∨
      ∃ f ∈ fields, (∃ i ∈ f.inputs, has (g i) b = true) ∧ has f.mask b = true := by
  induction fields generalizing initial with
  | nil => simp [readFields]
  | cons f fields ih =>
    change has (readFields g fields (merge_facts initial (readInputs g f.inputs 0) f.mask)) b =
      true ↔ _
    rw [ih, emitted_merge, read_inputs]
    have zero : has 0 b = false := by simp [has]
    simp [zero, or_assoc]

private theorem row_edges (r : Row n) (e : Edge n) : e ∈ rowEdges r ↔
    ∃ f ∈ r.fields, ∃ i ∈ f.inputs, (⟨r.owner, i, f.mask⟩ : Edge n) = e := by
  simp [rowEdges]

private theorem commit_iff (g : Table n) (r : Row n) (v : Fin n) (b : Bit) :
    has (commit g r v) b = true ↔ has (g v) b = true ∨
      ∃ e ∈ rowEdges r, v = e.parent ∧ has (g e.child) b = true ∧ has e.mask b = true := by
  unfold commit
  constructor
  · split
    · intro result
      rcases (read_fields ..).mp result with old | ⟨f, mem, ⟨i, input, fact⟩, allowed⟩
      · exact .inl old
      · exact .inr ⟨_, (row_edges ..).mpr ⟨f, mem, i, input, rfl⟩, by assumption, fact, allowed⟩
    · exact Or.inl
  · rintro (old | ⟨e, mem, eq, fact, allowed⟩)
    · split
      · exact (read_fields ..).mpr (.inl old)
      · exact old
    · obtain ⟨f, inRow, i, input, rfl⟩ := (row_edges ..).mp mem
      rw [ite_eq_left eq]
      exact (read_fields ..).mpr (.inr ⟨f, inRow, ⟨i, input, fact⟩, allowed⟩)

/-- Intermediate writes to the parent cannot contribute a new bit
through a self edge. This is why flattened updates may use the latest
table even though the compiler reads a whole row from one snapshot. -/
private theorem one_owner (es : List (Edge n)) (g : Table n) (owner v : Fin n)
    (same : ∀ e ∈ es, e.parent = owner) (b : Bit) :
    has (sweep es g v) b = true ↔ has (g v) b = true ∨
      ∃ e ∈ es, v = e.parent ∧ has (g e.child) b = true ∧ has e.mask b = true := by
  constructor
  · induction es generalizing g with
    | nil => exact Or.inl
    | cons first es ih =>
      have rest : ∀ e ∈ es, e.parent = owner :=
        fun e mem => same e (List.mem_cons_of_mem _ mem)
      intro result
      rcases ih (write g first) rest result with initial | ⟨e, mem, eq, child, mask⟩
      · rcases (write_iff ..).mp initial with old | fresh
        · exact .inl old
        · exact .inr ⟨first, List.mem_cons_self, fresh⟩
      · rcases (write_iff ..).mp child with old | fresh
        · exact .inr ⟨e, List.mem_cons_of_mem _ mem, eq, old, mask⟩
        · have parent := eq.trans ((rest e mem).trans (same first List.mem_cons_self).symm)
          exact .inr ⟨first, List.mem_cons_self, parent, fresh.2⟩
  · rintro (old | ⟨e, mem, rfl, child, mask⟩)
    · exact retains _ _ old
    · exact inherits _ _ mem child mask

private theorem commit_eq (g : Table n) (r : Row n) :
    commit g r = sweep (rowEdges r) g := by
  have same : ∀ e ∈ rowEdges r, e.parent = r.owner := by
    intro e mem
    obtain ⟨_, _, _, _, rfl⟩ := (row_edges ..).mp mem
    rfl
  funext v
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let b : Bit := ⟨i, hi⟩
  change has (commit g r v) b = has (sweep (rowEdges r) g v) b
  apply Bool.eq_iff_iff.mpr
  rw [commit_iff, one_owner _ _ _ _ same]

/-- A complete ordered pass with one write per row has the same table
as the expanded list of individually masked dependencies. -/
theorem row_sweep (rows : List (Row n)) (g : Table n) :
    rows.foldl commit g = sweep (rows.flatMap rowEdges) g := by
  induction rows generalizing g with
  | nil => rfl
  | cons r rows ih =>
    rw [List.foldl_cons, ih, commit_eq, List.flatMap_cons]
    simp only [sweep, List.foldl_append]

def runRows (rows : List (Row n)) (g : Table n) : Nat → Table n
  | 0 => g
  | k + 1 => rows.foldl commit (runRows rows g k)

private theorem run_eq (rows : List (Row n)) (g : Table n) (k : Nat) :
    runRows rows g k = iterate (rows.flatMap rowEdges) g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runRows, row_sweep, ih, iterate]

/-- The first stable row pass is sufficient. Its result is exactly the
table used by the crossing tests, regardless of when stability occurs. -/
theorem row_convergence (rows : List (Row n)) (g : Table n) :
    (∃ k ≤ (missing g).length, runRows rows g (k + 1) = runRows rows g k) ∧
    (∀ k, runRows rows g (k + 1) = runRows rows g k →
      runRows rows g k = solve (rows.flatMap rowEdges) g) := by
  constructor
  · obtain ⟨k, le, fixed⟩ := converges (rows.flatMap rowEdges) g
    exact ⟨k, le, by rw [run_eq, run_eq, iterate]; exact fixed⟩
  · intro k stable
    rw [run_eq, run_eq, iterate] at stable
    rw [run_eq]
    funext v
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let b : Bit := ⟨i, hi⟩
    change has (iterate _ _ _ v) b = has (solve _ _ v) b
    apply Bool.eq_iff_iff.mpr
    rw [exact_restrictions _ _ _ stable, solve, exact_restrictions _ _ _ (stable_solution ..)]

end Vesper.ModalCorrespondence
