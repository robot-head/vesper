import ModalExtracted

/-!
The update in modal_transfer.ves is re-extracted before replay. For any finite
table and ordered list of masked dependencies, a complete pass reads each
child from the current table, including earlier writes in the same pass.
Every changed pass spends at least one previously absent bit. At convergence
the table contains exactly those facts justified by finite paths. Constructing
the dependency list from an AST and rejecting ill-formed fields are separate
obligations.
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

end Vesper.ModalCorrespondence
