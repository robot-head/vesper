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

end Vesper.ReleaseContract
