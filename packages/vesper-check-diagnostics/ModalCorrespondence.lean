import ModalExtracted

/-!
The update in modal_transfer.ves is re-extracted before replay. The row pass
reads each declaration's inputs from a snapshot and sees earlier declarations'
writes. Flattening the pass to individual edge updates preserves its result.
Each changed pass adds at least one previously absent bit. At convergence
the table contains exactly those facts justified by finite masked paths.

The source-level construction below resolves names in the two declaration
arenas, builds rows from nested types and checks the field diagnostics.
Its scalar operations, including defaults and conflicts, come from the
emitted module. The traversal, parser bit layout and signature comparison
are transcriptions. Decoding packed AST indices, inferring closure facts,
finding every crossing site and enforcing usage are separate obligations.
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

/-!
At the call sites in modal_graph and modal_types the parser provides
individual bit tags. Only the layout is recorded here. Mask construction,
seeding, joins, defaults and the conflict test come from the emitted code.
-/
def layout : ModalBits where
  pinned := flag (restriction .portability)
  contended := flag (restriction .contention)
  lifo := flag (restriction .order)
  portable := flag (positive .portability)
  uncontended := flag (positive .contention)
  unordered := flag (positive .order)
  usage := usageMask
  external := flag 9
  erased := flag 10
  owned := flag 11

def aliasMask : UInt64 := axisMask ||| layout.erased ||| layout.owned
def fieldMask : UInt64 := axisMask ||| layout.external ||| layout.owned
def invalid : Bit := 12

theorem emitted_masks (old child : UInt64) :
    inherit_alias old child layout = merge_facts old child aliasMask ∧
    inherit_field old child layout = merge_facts old child fieldMask ∧
    annotation_facts child layout = child &&& (axisMask ||| layout.erased) := by
  exact ⟨rfl, rfl, rfl⟩

theorem emitted_seed (declared : UInt64) (copyable : Bool) :
    declaration_seed declared copyable layout =
      (declared &&& (axisMask ||| layout.erased)) ||| (if copyable then 0 else layout.owned) := by
  cases copyable <;> rfl

theorem emitted_conflict (actual required : UInt64) :
    crossing_conflict actual required layout = conflict actual required := by
  simp [crossing_conflict, conflict, malformedUsage, Id.run, pure, layout, positive, restriction]
  repeat' split
  all_goals simp_all

theorem emitted_defaults (bits : UInt64) :
    crossing_defaults bits layout = defaults bits := by
  simp [crossing_defaults, defaults, demand, Id.run, pure, layout, positive, restriction]
  repeat' split
  all_goals simp_all

theorem argument_bit (previous child required : UInt64) (b : Bit) :
    has (join_argument previous child required layout) b = true ↔
      has previous b = true ∨ has child b = true ∨
        (b = invalid ∧ conflict child required = true) := by
  have eq : join_argument previous child required layout =
      if crossing_conflict child required layout then previous ||| flag invalid ||| child
      else previous ||| child := by
    simp [join_argument, Id.run, pure]
    split <;> rfl
  rw [eq, emitted_conflict]
  split <;> simp_all [has_union, flag_has] <;> grind

/-! A declaration table is in arena order: nominal rows followed by aliases.
Names here are the interned spellings after package assembly. A type has
an annotated head and an ordered, arbitrarily nested list of arguments,
represented as successive applications. Qualifiers record every mode or
ghost wrapper, not just the outermost wrapper. -/
inductive Mark where
  | mode (bits : UInt64)
  | ghost

def annotations : List Mark → UInt64
  | [] => 0
  | .mode bits :: rest => bits ||| annotations rest
  | .ghost :: rest => annotations rest ||| layout.erased

inductive Head where
  | named (name : String)
  | tuple
  | function
  | other

inductive Ty where
  | atom (head : Head) (qualifiers : List Mark)
  | apply (parent child : Ty)

def Ty.annotation : Ty → UInt64
  | .atom _ marks => annotations marks
  | .apply parent _ => parent.annotation

-- Formals shadow nominal spellings. A Capsule's payload is checked on
-- opening, rather than carried as an exposed field of the sealed type.
def Ty.exposes (params : List String) : Ty → Bool
  | .atom (.named name) _ => !params.contains name && name != "Capsule"
  | .atom .tuple _ => true
  | .atom _ _ => false
  | .apply parent _ => parent.exposes params

inductive Body where
  | alias (target : Ty)
  | aggregate (copyable : Bool) (variants : List (List Ty))

structure Declaration where
  name : String
  params : List String
  marks : List Mark
  body : Body

def Declaration.isAlias (d : Declaration) : Bool :=
  match d.body with
  | .alias _ => true
  | .aggregate _ _ => false

def Declaration.fields (d : Declaration) : List Ty :=
  match d.body with
  | .alias t => [t]
  | .aggregate _ variants => variants.flatten

abbrev Declarations (n : Nat) := Fin n → Declaration

def initialGraph (ds : Declarations n) : Table n := fun i =>
  match (ds i).body with
  | .alias _ => layout.external
  | .aggregate copyable _ => declaration_seed (annotations (ds i).marks) copyable layout

def adtIndices (ds : Declarations n) : List (Fin n) :=
  (List.finRange n).filter fun i => !(ds i).isAlias

def aliasIndices (ds : Declarations n) : List (Fin n) :=
  (List.finRange n).filter fun i => (ds i).isAlias

-- Named references use the first matching declaration, with nominal
-- declarations searched before aliases. The update order is the reverse.
inductive Input (n : Nat) where
  | literal (bits : UInt64)
  | ref (index : Fin n)

def Input.read (g : Table n) : Input n → UInt64
  | .literal bits => bits
  | .ref i => g i

def builtin (name : String) : UInt64 :=
  if ["RegionBox", "RegionRef", "RegionSlice", "SlotArena", "NodeId", "Watermark"].contains name then
    layout.external ||| layout.pinned
  else if ["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize",
      "i128", "u128", "f32", "f64", "bool", "Unit", "Never", "Option", "Result"].contains name then
    0
  else if ["String", "ChunkSeq", "Box"].contains name then layout.owned
  else layout.external

def nominal (ds : Declarations n) (name : String) : Input n :=
  if name == "Capsule" then .literal layout.owned
  else match (adtIndices ds ++ aliasIndices ds).find? (fun i => (ds i).name == name) with
    | some i => .ref i
    | none => .literal (builtin name)

def fieldFacts (ds : Declarations n) (params : List String) (g : Table n) : Ty → UInt64
  | .atom head marks =>
    let bits := annotation_facts (annotations marks) layout
    match head with
    | .named name => if params.contains name then bits else bits ||| (nominal ds name).read g
    | .tuple => bits
    | .function => bits ||| layout.external
    | .other => layout.external
  | .apply parent child =>
    let previous := fieldFacts ds params g parent
    if parent.exposes params then
      join_argument previous (fieldFacts ds params g child) child.annotation layout
    else previous

-- Compute edges directly from syntax, independently of graph contents.
def inputs (ds : Declarations n) (params : List String) : Ty → List (Input n)
  | .atom head marks =>
    let ann := Input.literal (n := n) (annotations marks &&& (axisMask ||| layout.erased))
    match head with
    | .named name => if params.contains name then [ann] else [ann, nominal ds name]
    | .tuple => [ann]
    | .function => [ann, .literal layout.external]
    | .other => [.literal layout.external]
  | .apply parent child =>
    inputs ds params parent ++ if parent.exposes params then inputs ds params child else []

-- The transient failed-annotation marker is tested by graph_of. Neither
-- kind of declaration may propagate it. All other bits are explained by
-- source annotations, builtins, or references to declaration rows.
theorem field_inputs (ds : Declarations n) (params : List String) (g : Table n)
    (t : Ty) (b : Bit) (ordinary : b ≠ invalid) :
    has (fieldFacts ds params g t) b = true ↔
      ∃ x ∈ inputs ds params t, has (x.read g) b = true := by
  induction t with
  | atom h marks =>
    have ann := (emitted_masks 0 (annotations marks)).2.2
    cases h with
    | named name =>
      by_cases formal : name ∈ params <;>
        simp [fieldFacts, inputs, formal, ann, Input.read, has_union]
    | _ => simp [fieldFacts, inputs, ann, Input.read, has_union]
  | apply parent child hp hc =>
    cases sel : parent.exposes params <;>
      simp [fieldFacts, inputs, sel, argument_bit, ordinary, hp, hc, or_and_right, exists_or]

-- A single read-only source of all ones represents every constant.
-- Its incident edge masks select exactly the bits of each literal. All
-- actual declarations keep their original indices, including aliases.
def extend (g : Table n) : Table (n + 1) := Fin.lastCases (~~~0) g

def Input.field (mask : UInt64) : Input n → Field (n + 1)
  | .ref i => ⟨[i.castSucc], mask⟩
  | .literal word => ⟨[Fin.last n], word &&& mask⟩

private theorem extend_last (g : Table n) (b : Bit) :
    has (extend g (Fin.last n)) b = true := by
  rw [extend, Fin.lastCases_last]
  change (~~~(0 : BitVec 64)).getLsbD b.val = true
  rw [BitVec.getLsbD_not]
  simp [b.isLt]

private theorem extend_old (g : Table n) (v : Fin n) : extend g v.castSucc = g v := by
  simp [extend]

private theorem read_literal (g : Table n) (mask : UInt64) (x : Input n) (b : Bit) :
    ((∃ i ∈ (x.field mask).inputs, has (extend g i) b = true) ∧
      has (x.field mask).mask b = true) ↔ has (x.read g) b = true ∧ has mask b = true := by
  cases x with
  | ref i => simp [Input.field, Input.read, extend_old]
  | literal bits =>
    have inter : has (bits &&& mask) b = true ↔ has bits b = true ∧ has mask b = true := by
      simp [has]
    simp [Input.field, Input.read, extend_last, inter]

def Declaration.mask (d : Declaration) : UInt64 :=
  if d.isAlias then aliasMask else fieldMask

def transfer (alias : Bool) (old child : UInt64) : UInt64 :=
  if alias then inherit_alias old child layout else inherit_field old child layout

private theorem transfer_eq (d : Declaration) (old child : UInt64) :
    transfer d.isAlias old child = merge_facts old child d.mask := by
  cases h : d.isAlias <;> simp only [transfer, Declaration.mask, h, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

private theorem mask_clean (d : Declaration) : has d.mask invalid = false := by
  unfold Declaration.mask
  split <;> decide

private theorem merge_inputs (g : Table n) (old mask : UInt64) (xs : List (Input n)) (b : Bit) :
    has (readFields (extend g) (xs.map (Input.field mask)) old) b = true ↔
      has old b = true ∨ (∃ x ∈ xs, has (x.read g) b = true) ∧ has mask b = true := by
  rw [read_fields]
  simp only [List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨x, mem, rfl⟩, child, allows⟩)
    · exact Or.inl h
    · obtain ⟨source, permit⟩ := (read_literal ..).mp ⟨child, allows⟩
      exact Or.inr ⟨⟨x, mem, source⟩, permit⟩
  · rintro (h | ⟨⟨x, mem, source⟩, allows⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨x, mem, rfl⟩, (read_literal ..).mpr ⟨source, allows⟩⟩

def compileField (ds : Declarations n) (d : Declaration) (t : Ty) : List (Field (n + 1)) :=
  (inputs ds d.params t).map (Input.field d.mask)

private theorem bits_ext {x y : UInt64} (eq : ∀ b, has x b = true ↔ has y b = true) :
    x = y := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact Bool.eq_iff_iff.mpr (eq ⟨i, hi⟩)

theorem transfer_field (ds : Declarations n) (d : Declaration) (g : Table n)
    (old : UInt64) (t : Ty) :
    transfer d.isAlias old (fieldFacts ds d.params g t) =
      readFields (extend g) (compileField ds d t) old := by
  apply bits_ext
  intro b
  rw [transfer_eq, emitted_merge, compileField, merge_inputs]
  by_cases marker : b = invalid
  · simp [marker, mask_clean]
  · rw [field_inputs ds d.params g t b marker]

def collect (ds : Declarations n) (d : Declaration) (g : Table n) (old : UInt64)
    (fields : List Ty) : UInt64 :=
  fields.foldl (fun word t => transfer d.isAlias word (fieldFacts ds d.params g t)) old

private theorem collect_eq (ds : Declarations n) (d : Declaration) (g : Table n)
    (old : UInt64) (fields : List Ty) :
    collect ds d g old fields =
      readFields (extend g) (fields.flatMap (compileField ds d)) old := by
  induction fields generalizing old with
  | nil => rfl
  | cons t ts ih =>
    change collect ds d g (transfer d.isAlias old (fieldFacts ds d.params g t)) ts = _
    rw [ih, transfer_field]
    simp only [readFields, List.flatMap_cons, List.foldl_append]

-- Aliases have one target. Only a genuinely fieldless aggregate can
-- acquire the conservative external fact in finish_aggregate.
def opaqueFields (d : Declaration) : List (Field (n + 1)) :=
  if d.fields.isEmpty && (annotations d.marks &&& layout.pinned) != 0 then
    [⟨[Fin.last n], layout.external⟩]
  else []

private theorem finish_fields (d : Declaration) (g : Table n) (bits : UInt64) :
    finish_aggregate bits (annotations d.marks) d.fields.isEmpty layout =
      readFields (extend g) (opaqueFields d) bits := by
  apply bits_ext
  intro b
  rw [read_fields]
  simp [finish_aggregate, opaqueFields, Id.run, pure]
  repeat' split
  all_goals simp_all [extend_last, has_union]

def compileRow (ds : Declarations n) (i : Fin n) : Row (n + 1) :=
  let d := ds i
  ⟨i.castSucc, d.fields.flatMap (compileField ds d) ++ opaqueFields d⟩

def sourceWord (ds : Declarations n) (g : Table n) (i : Fin n) : UInt64 :=
  let d := ds i
  finish_aggregate (collect ds d g (g i) d.fields) (annotations d.marks) d.fields.isEmpty layout

def sourceUpdate (ds : Declarations n) (g : Table n) (i : Fin n) : Table n :=
  fun v => if v = i then sourceWord ds g i else g v

theorem source_commit (ds : Declarations n) (g : Table n) (i : Fin n) :
    extend (sourceUpdate ds g i) = commit (extend g) (compileRow ds i) := by
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · have unequal : Fin.last n ≠ i.castSucc := by simp [Fin.ext_iff]; omega
    simp [extend, commit, compileRow, unequal]
  · by_cases h : w = i
    · subst w
      simp only [extend_old, sourceUpdate, sourceWord, commit, compileRow, ite_true, collect_eq]
      rw [finish_fields _ g]
      simp only [readFields, List.foldl_append]
    · have unequal : w.castSucc ≠ i.castSucc := by simpa [Fin.ext_iff] using h
      simp [extend_old, sourceUpdate, commit, compileRow, h, unequal]

def order (ds : Declarations n) := aliasIndices ds ++ adtIndices ds
def sourceRows (ds : Declarations n) := (order ds).map (compileRow ds)
def sourceEdges (ds : Declarations n) := (sourceRows ds).flatMap rowEdges
def sourcePass (ds : Declarations n) (g : Table n) := (order ds).foldl (sourceUpdate ds) g

theorem source_sweep (ds : Declarations n) (g : Table n) :
    extend (sourcePass ds g) = (sourceRows ds).foldl commit (extend g) := by
  unfold sourcePass sourceRows
  induction order ds generalizing g with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, ih, source_commit, List.map_cons, List.foldl_cons]

def sourceRun (ds : Declarations n) : Nat → Table n
  | 0 => initialGraph ds
  | k + 1 => sourcePass ds (sourceRun ds k)

private theorem source_run (ds : Declarations n) (k : Nat) :
    extend (sourceRun ds k) = runRows (sourceRows ds) (extend (initialGraph ds)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sourceRun, source_sweep, ih, runRows]

def stable (ds : Declarations n) (k : Nat) := sourceRun ds (k + 1) = sourceRun ds k

theorem source_convergence (ds : Declarations n) :
    (∃ k ≤ (missing (extend (initialGraph ds))).length, stable ds k) ∧
    (∀ k, stable ds k →
      extend (sourceRun ds k) = solve (sourceEdges ds) (extend (initialGraph ds))) := by
  obtain ⟨⟨k, bound, fixed⟩, agrees⟩ := row_convergence (sourceRows ds) (extend (initialGraph ds))
  constructor
  · refine ⟨k, bound, ?_⟩
    rw [← source_run, ← source_run] at fixed
    funext v
    simpa only [extend_old] using congrFun fixed v.castSucc
  · intro t done
    rw [source_run]
    apply agrees
    rw [← source_run, ← source_run, done]

/-! The diagnostic guards execute before each corresponding write. Compare
them with the fixed point without assuming that the early passes succeed. -/
def forbidden (d : Declaration) : UInt64 :=
  if d.isAlias then flag invalid else layout.lifo ||| flag invalid

def badField (ds : Declarations n) (g : Table n) (i : Fin n) (t : Ty) : Bool :=
  let value := fieldFacts ds (ds i).params g t
  (value &&& forbidden (ds i)) != 0 || crossing_conflict value t.annotation layout

def blocked (ds : Declarations n) (g : Table n) (i : Fin n) : Bool :=
  (ds i).fields.any (badField ds g i) ||
    (!(ds i).isAlias && crossing_conflict (sourceWord ds g i) (annotations (ds i).marks) layout)

def checks (ds : Declarations n) (g : Table n) : List (Fin n) → Bool
  | [] => true
  | i :: rest => !blocked ds g i && checks ds (sourceUpdate ds g i) rest

def changed (ds : Declarations n) (g : Table n) : List (Fin n) → Bool
  | [] => false
  | i :: rest =>
    (g i != sourceWord ds g i) || changed ds (sourceUpdate ds g i) rest

def accepted (ds : Declarations n) (k : Nat) : Prop :=
  (∀ j ≤ k, checks ds (sourceRun ds j) (order ds) = true) ∧
  (∀ j < k, changed ds (sourceRun ds j) (order ds) = true) ∧
  changed ds (sourceRun ds k) (order ds) = false

private def Below (x y : UInt64) : Prop := ∀ b, has x b = true → has y b = true
private def Included (g h : Table n) : Prop := ∀ i, Below (g i) (h i)

private theorem incl_trans {g h t : Table n} (p : Included g h) (q : Included h t) :
    Included g t := fun v b present => q v b (p v b present)

private theorem incl_eq {g h : Table n} (p : Included g h) (q : Included h g) : g = h :=
  funext fun i => bits_ext fun b => ⟨p i b, q i b⟩

private theorem more_conflicts {x y : UInt64} (le : Below x y) (required : UInt64) :
    conflict x required = true → conflict y required = true := by
  rw [conflict_iff, conflict_iff]
  rintro (h | ⟨a, need, present⟩)
  · exact Or.inl h
  · exact Or.inr ⟨a, need, present.imp_left (le _)⟩

private theorem fields_grow (ds : Declarations n) (params : List String) (t : Ty)
    {g h : Table n} (le : Included g h) :
    Below (fieldFacts ds params g t) (fieldFacts ds params h t) := by
  induction t with
  | atom head marks =>
    intro b bit
    cases head with
    | named name =>
      have reads : Below ((nominal ds name).read g) ((nominal ds name).read h) := by
        cases nominal ds name with
        | literal _ => exact fun _ p => p
        | ref i => exact le i
      by_cases h : name ∈ params
      · simpa [fieldFacts, h] using bit
      · simp [fieldFacts, h, has_union] at bit ⊢
        exact bit.imp_right (reads b)
    | _ => exact bit
  | apply parent child hp hc =>
    intro b bit
    cases exposed : parent.exposes params with
    | false =>
      simp only [fieldFacts, exposed, Bool.false_eq_true, ↓reduceIte] at bit ⊢
      exact hp b bit
    | true =>
      simp only [fieldFacts, exposed, ↓reduceIte, argument_bit] at bit ⊢
      exact bit.imp (hp b) (Or.imp (hc b) (And.imp_right (more_conflicts hc _)))

private theorem grows (ds : Declarations n) (g : Table n) (i : Fin n) :
    Included g (sourceUpdate ds g i) := by
  intro v b present
  rw [← extend_old (sourceUpdate ds g i), source_commit, commit_iff]
  exact Or.inl (by rwa [extend_old])

private theorem update_mono (ds : Declarations n) {g h : Table n} (le : Included g h) (i : Fin n) :
    Included (sourceUpdate ds g i) (sourceUpdate ds h i) := by
  have lifted : Included (extend g) (extend h) := by
    intro v
    refine Fin.lastCases ?_ (fun w => ?_) v
    · exact fun b _ => extend_last h b
    · simpa only [extend_old] using le w
  intro v b
  rw [← extend_old (sourceUpdate ds g i), ← extend_old (sourceUpdate ds h i),
    source_commit, source_commit, commit_iff, commit_iff]
  rintro (old | ⟨e, edge, dst, child, allowed⟩)
  · exact Or.inl (lifted _ _ old)
  · exact Or.inr ⟨e, edge, dst, lifted _ _ child, allowed⟩

private theorem forbidden_grows {x y : UInt64} (le : Below x y) (d : Declaration) :
    (x &&& forbidden d != 0) = true → (y &&& forbidden d != 0) = true := by
  unfold forbidden
  split
  · rw [flag_present, flag_present]
    exact le _
  · change (x &&& (flag (restriction .order) ||| flag invalid) != 0) = true → _
    have test (a : UInt64) :
        (a &&& (flag (restriction .order) ||| flag invalid) != 0) = true ↔
         has a (restriction .order) = true ∨ has a invalid = true := by
      rw [← flag_present, ← flag_present]
      have dist (l r : UInt64) : a &&& (l ||| r) = (a &&& l) ||| (a &&& r) := by
        apply bits_ext
        intro b
        simp [has, and_or_left]
      simp only [dist, bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff]
      grind
    exact (test y).mpr ∘ Or.imp (le _) (le _) ∘ (test x).mp

private theorem blocked_mono (ds : Declarations n) {g h : Table n} (le : Included g h) (i : Fin n) :
    blocked ds g i = true → blocked ds h i = true := by
  simp only [blocked, badField, emitted_conflict, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true]
  rintro (⟨t, field, bad⟩ | ⟨adt, bad⟩)
  · have child := fields_grow ds (ds i).params t le
    exact Or.inl ⟨t, field, bad.imp (forbidden_grows child _) (more_conflicts child _)⟩
  · have word : Below (sourceWord ds g i) (sourceWord ds h i) := by
      simpa [sourceUpdate] using (update_mono ds le i i)
    exact Or.inr ⟨adt, more_conflicts word _ bad⟩

private theorem pass_extends (ds : Declarations n) (g : Table n) (rows : List (Fin n)) :
    Included g (rows.foldl (sourceUpdate ds) g) := by
  induction rows generalizing g with
  | nil => exact fun _ _ h => h
  | cons i rest ih => exact incl_trans (grows ds g i) (ih _)

private theorem head_fixed (ds : Declarations n) (g : Table n) (i : Fin n)
    (rest : List (Fin n)) (fixed : (i :: rest).foldl (sourceUpdate ds) g = g) :
    sourceUpdate ds g i = g ∧ rest.foldl (sourceUpdate ds) g = g := by
  rw [List.foldl_cons] at fixed
  have head := incl_eq (pass_extends ds (sourceUpdate ds g i) rest)
    (by rw [fixed]; exact grows ds g i)
  rw [fixed] at head
  exact ⟨head, by rwa [head] at fixed⟩

theorem change_flag (ds : Declarations n) (g : Table n) (rows : List (Fin n)) :
    changed ds g rows = false ↔ rows.foldl (sourceUpdate ds) g = g := by
  induction rows with
  | nil => simp [changed]
  | cons i rest ih =>
    constructor
    · intro quiet
      simp only [changed, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at quiet
      have head : sourceUpdate ds g i = g := by
        funext v
        by_cases same : v = i <;> simp [sourceUpdate, same, quiet.1]
      rw [List.foldl_cons, head, ← ih, ← head]
      exact quiet.2
    · intro fixed
      obtain ⟨head, tail⟩ := head_fixed ds g i rest fixed
      have eq : sourceWord ds g i = g i := by simpa [sourceUpdate] using congrFun head i
      simp [changed, eq, head, ih.mpr tail]

private theorem checks_before (ds : Declarations n) {g h : Table n} (le : Included g h)
    (rows : List (Fin n)) : checks ds h rows = true → checks ds g rows = true := by
  induction rows generalizing g h with
  | nil => exact id
  | cons i rest ih =>
    simp only [checks, Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨allowed, next⟩
    refine ⟨?_, ih (update_mono ds le i) next⟩
    cases flag : blocked ds g i with
    | false => rfl
    | true => exact Bool.noConfusion (allowed.symm.trans (blocked_mono ds le i flag))

private theorem stable_checks (ds : Declarations n) (g : Table n) (rows : List (Fin n))
    (fixed : rows.foldl (sourceUpdate ds) g = g) :
    checks ds g rows = true ↔ ∀ i ∈ rows, blocked ds g i = false := by
  induction rows with
  | nil => simp [checks]
  | cons i rest ih =>
    obtain ⟨head, tail⟩ := head_fixed ds g i rest fixed
    simp [checks, head, ih tail]

def solvedGraph (ds : Declarations n) : Table n :=
  fun v => solve (sourceEdges ds) (extend (initialGraph ds)) v.castSucc

private theorem stable_value (ds : Declarations n) {k : Nat} (done : stable ds k) :
    sourceRun ds k = solvedGraph ds := by
  funext v
  exact (extend_old _ v).symm.trans (congrFun ((source_convergence ds).2 k done) v.castSucc)

private theorem first_stable (ds : Declarations n) (k : Nat) (fixed : stable ds k) :
    ∃ j ≤ k, stable ds j ∧ ∀ i < j, ¬ stable ds i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ i < k, stable ds i
    · obtain ⟨i, lt, done⟩ := earlier
      obtain ⟨j, le, ok⟩ := ih i lt done
      exact ⟨j, Nat.le_trans le (Nat.le_of_lt lt), ok⟩
    · exact ⟨k, Nat.le_refl _, fixed, fun i lt ok => earlier ⟨i, lt, ok⟩⟩

-- An accepted traversal is bounded by the number of initially missing
-- facts. A conflict discovered early cannot disappear on a later pass.
-- This concerns the graph loop after graph_of's separate bound precheck.
theorem graph_acceptance (ds : Declarations n) :
    (∃ k ≤ (missing (extend (initialGraph ds))).length, accepted ds k) ↔
    ∀ i ∈ order ds, blocked ds (solvedGraph ds) i = false := by
  constructor
  · rintro ⟨k, _, passed, _, quiet⟩
    have fixed := (change_flag ..).mp quiet
    rw [← stable_value ds (k := k) fixed]
    exact (stable_checks ds _ _ fixed).mp (passed k (Nat.le_refl _))
  · intro permitted
    obtain ⟨k, bound, fixed⟩ := (source_convergence ds).1
    obtain ⟨j, le, done, first⟩ := first_stable ds k fixed
    refine ⟨j, Nat.le_trans le bound, ?_, ?_, (change_flag ..).mpr done⟩
    · intro i earlier
      have trace : Included (sourceRun ds i) (sourceRun ds j) := by
        clear done first le
        induction earlier with
        | refl => exact fun _ _ h => h
        | step _ ih => exact incl_trans ih (pass_extends ds _ (order ds))
      apply checks_before ds trace
      rw [stable_checks ds _ _ done, stable_value ds done]
      exact permitted
    · intro i earlier
      cases quiet : changed ds (sourceRun ds i) (order ds) with
      | true => rfl
      | false => exact (first i earlier ((change_flag ..).mp quiet)).elim

def typeOrigin (ds : Declarations n) (params : List String) (t : Ty) (b : Bit) : Prop :=
  ∃ x ∈ inputs ds params t, match x with
    | .literal bits => has bits b = true
    | .ref i => Origin (sourceEdges ds) (extend (initialGraph ds)) i.castSucc b

theorem source_paths (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (i : Fin n) (b : Bit) :
    has (sourceRun ds k i) b = true ↔
      Origin (sourceEdges ds) (extend (initialGraph ds)) i.castSucc b := by
  have done : stable ds k := (change_flag ..).mp ok.2.2
  rw [stable_value ds done, solvedGraph, solution_paths]

theorem type_paths (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (params : List String) (t : Ty) (b : Bit) (ordinary : b ≠ invalid) :
    has (fieldFacts ds params (sourceRun ds k) t) b = true ↔ typeOrigin ds params t b := by
  rw [field_inputs ds params _ t b ordinary, typeOrigin]
  apply exists_congr
  intro x
  cases x with
  | literal _ => rfl
  | ref i => simp only [Input.read, source_paths ds ok]

private theorem axis_paths (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (params : List String) (t : Ty) (a : Axis) :
    has (fieldFacts ds params (sourceRun ds k) t) (restriction a) = true ↔
      typeOrigin ds params t (restriction a) :=
  type_paths ds ok params t _ (by cases a <;> decide)

-- At an annotated type, report either an intrinsically inconsistent
-- requirement or a conflicting restriction with a path into this module.
theorem source_conflict (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (params : List String) (t : Ty) (required : UInt64) :
    crossing_conflict (fieldFacts ds params (sourceRun ds k) t) required layout = true ↔
      malformedUsage required = true ∨ ∃ a, has required (positive a) = true ∧
        (typeOrigin ds params t (restriction a) ∨ has required (restriction a) = true) := by
  simp only [emitted_conflict, conflict_iff, axis_paths ds ok]

theorem source_crossing (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (actual expected : Ty) :
    crossing_conflict (fieldFacts ds [] (sourceRun ds k) actual)
      (crossing_defaults (fieldFacts ds [] (sourceRun ds k) expected) layout) layout = false ↔
    ∀ a, typeOrigin ds [] actual (restriction a) → typeOrigin ds [] expected (restriction a) := by
  simp only [emitted_conflict, emitted_defaults, default_crossing, fits_axes, axis_paths ds ok]

-- Function and closure signatures inspect declared wrappers for erasure.
-- They use graph facts for restrictions, plus the closure's inferred
-- result, independently of whether those facts contain the erased tag.
structure TypedSignature (arity : Nat) where
  result : Ty
  inferred : UInt64
  argument : Fin arity → Ty

def Ty.erased (t : Ty) := t.annotation &&& layout.erased != 0

def contract (ds : Declarations n) (g : Table n)
    (provided expected : TypedSignature arity) : Prop :=
  let facts := fieldFacts ds [] g
  provided.result.erased = expected.result.erased ∧
  crossing_conflict (facts provided.result ||| provided.inferred)
    (crossing_defaults (facts expected.result ||| expected.inferred) layout) layout = false ∧
  ∀ i, (provided.argument i).erased = (expected.argument i).erased ∧
    crossing_conflict (facts (expected.argument i))
      (crossing_defaults (facts (provided.argument i)) layout) layout = false

theorem source_signature (ds : Declarations n) {k : Nat} (ok : accepted ds k)
    (provided expected : TypedSignature arity) :
    contract ds (sourceRun ds k) provided expected ↔
      provided.result.erased = expected.result.erased ∧
      (∀ a, (typeOrigin ds [] provided.result (restriction a) ∨
         has provided.inferred (restriction a) = true) →
        typeOrigin ds [] expected.result (restriction a) ∨
          has expected.inferred (restriction a) = true) ∧
      ∀ i, (provided.argument i).erased = (expected.argument i).erased ∧
        ∀ a, typeOrigin ds [] (expected.argument i) (restriction a) →
          typeOrigin ds [] (provided.argument i) (restriction a) := by
  simp only [contract, emitted_conflict, emitted_defaults, default_crossing, fits_axes,
    has_union, axis_paths ds ok]

/-! Separate source arenas and the module's owner/parameter bound list.
Only mode and ghost entries carry a mark. Other trait bounds contribute
nothing to the bit union. -/
structure Aggregate where
  name : String
  generics : List String
  copyable : Bool
  variants : List (List Ty)

structure Alias where
  name : String
  params : List String
  target : Ty

structure Bound where
  owner : String
  param : String
  mark : Option Mark

structure Module where
  adts : List Aggregate
  aliases : List Alias
  bounds : List Bound

def Module.bound (u : Module) (owner param : String) : List Mark :=
  u.bounds.filterMap fun b =>
    if b.owner == owner && b.param == param then b.mark else none

def Module.preflight (u : Module) : Bool :=
  u.bounds.all fun b => b.owner == b.param ||
    !crossing_conflict 0 (annotations (u.bound b.owner b.param)) layout

def Module.declarations (u : Module) : Declarations (u.adts.length + u.aliases.length) :=
  Fin.addCases
    (fun i : Fin u.adts.length =>
      let a := u.adts.get i
      ⟨a.name, a.generics, u.bound a.name a.name, .aggregate a.copyable a.variants⟩)
    (fun i : Fin u.aliases.length =>
      let a := u.aliases.get i
      ⟨a.name, a.params, [], .alias a.target⟩)

theorem module_seeds (u : Module) :
    (∀ i : Fin u.adts.length,
      let a := u.adts.get i
      initialGraph u.declarations (i.castAdd u.aliases.length) =
        (annotations (u.bound a.name a.name) &&& (axisMask ||| layout.erased)) |||
          (if a.copyable then 0 else layout.owned)) ∧
    (∀ i : Fin u.aliases.length,
      initialGraph u.declarations (i.natAdd u.adts.length) = layout.external) := by
  simp [initialGraph, Module.declarations, emitted_seed]

private theorem split_range (m n : Nat) :
    List.finRange (m + n) = (List.finRange m).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd m) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases left : i < m
    · rw [List.getElem_append_left (by simpa using left)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt left)]
      simp [Fin.ext_iff]
      omega

theorem module_order (u : Module) :
    order u.declarations =
      (List.finRange u.aliases.length).map (Fin.natAdd u.adts.length) ++
      (List.finRange u.adts.length).map (Fin.castAdd u.aliases.length) := by
  unfold order adtIndices aliasIndices
  rw [split_range]
  have keep {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs := by
    induction xs <;> simp_all
  have skip {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
    induction xs <;> simp_all
  simp [List.filter_map, Function.comp_def, Declaration.isAlias, Module.declarations, keep, skip]

def Module.accepts (u : Module) (k : Nat) : Prop :=
  u.preflight = true ∧ accepted u.declarations k

theorem module_acceptance (u : Module) :
    (∃ k ≤ (missing (extend (initialGraph u.declarations))).length, u.accepts k) ↔
      (∀ b ∈ u.bounds, b.owner ≠ b.param →
        conflict 0 (annotations (u.bound b.owner b.param)) = false) ∧
      ∀ i ∈ order u.declarations, blocked u.declarations (solvedGraph u.declarations) i = false := by
  rw [← graph_acceptance]
  have pre : u.preflight = true ↔ ∀ b ∈ u.bounds, b.owner ≠ b.param →
      conflict 0 (annotations (u.bound b.owner b.param)) = false := by
    simp only [Module.preflight, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      emitted_conflict]
    grind
  simp only [Module.accepts, pre]
  constructor
  · rintro ⟨k, limit, bounds, accepted⟩
    exact ⟨bounds, k, limit, accepted⟩
  · rintro ⟨bounds, k, limit, accepted⟩
    exact ⟨k, limit, bounds, accepted⟩

end Vesper.ModalCorrespondence
