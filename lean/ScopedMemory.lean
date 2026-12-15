import Std

namespace Vesper.ScopedMemory

-- Every byte of a lowered access must lie in a granted half-open interval.
-- Worker logs record byte loads in reverse program order.
structure Loan where
  start : Nat
  stop : Nat
  mutable : Bool

inductive Op where
  | load (address : Nat)
  | store (address : Nat) (byte : UInt8)

def Op.address : Op → Nat
  | .load a | .store a _ => a

def Op.writes : Op → Bool
  | .load _ => false
  | .store _ _ => true

def Allows (l : Loan) (op : Op) : Prop :=
  l.start ≤ op.address ∧ op.address < l.stop ∧ (op.writes → l.mutable)

def Separate (l r : Loan) : Prop :=
  l.stop ≤ r.start ∨ r.stop ≤ l.start ∨ (l.mutable = false ∧ r.mutable = false)

def Independent (x y : Op) : Prop :=
  x.address ≠ y.address ∨ (x.writes = false ∧ y.writes = false)

theorem separate_bytes {l r : Loan} {x y : Op}
    (ok : Separate l r) (hx : Allows l x) (hy : Allows r y) :
    Independent x y := by
  rcases hx with ⟨lx, ux, ax⟩
  rcases hy with ⟨ly, uy, ay⟩
  rcases ok with h | h | ⟨a,b⟩
  · left; omega
  · left; omega
  · right
    simp [a, b] at ax ay
    exact ⟨ax, ay⟩

structure State where
  mem : Nat → UInt8
  left : List UInt8
  right : List UInt8

def step (left : Bool) (op : Op) (s : State) : State :=
  match op with
  | .load a =>
    if left then {s with left := s.mem a :: s.left}
    else {s with right := s.mem a :: s.right}
  | .store a b => {s with mem := fun i => if i = a then b else s.mem i}

theorem diamond (x y : Op) (s : State) (safe : Independent x y) :
    step false y (step true x s) = step true x (step false y s) := by
  cases x <;> cases y <;> simp [Independent, Op.address, Op.writes] at safe
  · rfl
  · simp [step, safe]
  · simp [step, Ne.symm safe]
  · simp [step]
    funext i
    split <;> split <;> first | rfl | grind

def Safe (xs ys : List Op) : Prop := ∀ x ∈ xs, ∀ y ∈ ys, Independent x y

theorem covered {xs ys : List Op} {ls rs : List Loan}
    (left : ∀ x ∈ xs, ∃ l ∈ ls, Allows l x)
    (right : ∀ y ∈ ys, ∃ r ∈ rs, Allows r y)
    (checks : ∀ l ∈ ls, ∀ r ∈ rs, Separate l r) : Safe xs ys := by
  intro x hx y hy
  obtain ⟨l, hl, a⟩ := left x hx
  obtain ⟨r, hr, b⟩ := right y hy
  exact separate_bytes (checks l hl r hr) a b

def run (left : Bool) (ops : List Op) (s : State) : State :=
  ops.foldl (fun st op => step left op st) s

inductive Schedule : List Op → List Op → State → State → Prop
  | done : Schedule [] [] s s
  | left : Schedule xs ys (step true x s) t → Schedule (x :: xs) ys s t
  | right : Schedule xs ys (step false y s) t → Schedule xs (y :: ys) s t

theorem commute (xs : List Op) (y : Op) (s : State)
    (ok : ∀ x ∈ xs, Independent x y) :
    run true xs (step false y s) = step false y (run true xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change run true xs (step true x (step false y s)) =
      step false y (run true xs (step true x s))
    rw [← diamond x y s (ok x (by simp))]
    exact ih _ (fun z hz => ok z (by simp [hz]))

theorem serializable {xs ys : List Op} {s t : State}
    (trace : Schedule xs ys s t) (ok : Safe xs ys) :
    t = run false ys (run true xs s) := by
  induction trace with
  | done => rfl
  | left _ ih => exact ih (fun x hx => ok x (by simp [hx]))
  | @right xs ys y s t _ ih =>
    rw [ih (fun x hx z hz => ok x hx z (by simp [hz]))]
    rw [commute xs y s (fun x hx => ok x hx y (by simp))]
    rfl

-- Facts refer to binding indices, so shadowing a name cannot alter a
-- path. The interpretation below is valid for one control-flow branch.
abbrev Facts := Nat → Nat → Prop

inductive Path (facts : Facts) : Nat → Nat → Prop
  | refl (i) : Path facts i i
  | next {i j k} : Path facts i j → facts j k → Path facts i k

def Holds (facts : Facts) (value : Nat → Nat) : Prop :=
  ∀ i j, facts i j → value i ≤ value j

theorem path_order {facts : Facts} {value : Nat → Nat} (h : Holds facts value)
    {i j : Nat} (p : Path facts i j) : value i ≤ value j := by
  induction p with
  | refl => exact Nat.le_refl _
  | next _ edge ih => exact Nat.le_trans ih (h _ _ edge)

-- A join may keep any ordering established on both predecessors. It
-- cannot assume the particular comparison that selected one branch.
theorem joined_order {l r : Facts} {value : Nat → Nat}
    (incoming : Holds l value ∨ Holds r value) :
    Holds (fun i j => Path l i j ∧ Path r i j) value := by
  intro i j h
  exact incoming.elim (fun a => path_order a h.1) (fun b => path_order b h.2)

-- Intervals share an allocation base and element stride. Natural-number
-- byte arithmetic requires a separate address bound on the target.
def slice (base stride lo hi : Nat) : Loan :=
  ⟨base + lo * stride, base + hi * stride, true⟩

theorem split_access {facts : Facts} {value : Nat → Nat}
    (h : Holds facts value) {i j : Nat} (p : Path facts i j)
    (base stride lo hi : Nat) {x y : Op}
    (left : Allows (slice base stride lo (value i)) x)
    (right : Allows (slice base stride (value j) hi) y) :
    Independent x y := by
  apply separate_bytes _ left right
  exact Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_right stride (path_order h p)) base)

end Vesper.ScopedMemory
