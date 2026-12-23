import Std

/-!
# Modal Coverage: Parser Registration, Lexical Scope, Graph Seeds, and Crossings

Connects interned parser declaration registrations, lexical scope push/shadow/pop
discipline, monotone declaration-graph bit propagation, and three-axis modal
crossing containment (`pinned`, `contended`, `linear`).
-/

namespace Vesper.ModalCoverage

inductive Axis where
  | pinned
  | contended
  | linear
  deriving DecidableEq, Repr

def axisBit : Axis → UInt64
  | .pinned => 1
  | .contended => 2
  | .linear => 4

def hasAxis (word : UInt64) (a : Axis) : Bool :=
  (word &&& axisBit a) != 0

structure ParserRegistry where
  table : List (UInt32 × Nat)
  deriving Repr

def ParserRegistry.register (r : ParserRegistry) (sym : UInt32) (declId : Nat) : ParserRegistry :=
  ⟨(sym, declId) :: r.table⟩

def ParserRegistry.lookup (r : ParserRegistry) (sym : UInt32) : Option Nat :=
  (r.table.find? (fun p => p.1 == sym)).map (·.2)

theorem parser_registration_resolves (r : ParserRegistry) (sym : UInt32) (declId : Nat) :
    (r.register sym declId).lookup sym = some declId := by
  simp [ParserRegistry.register, ParserRegistry.lookup]

theorem parser_registration_preserves (r : ParserRegistry) {s1 s2 : UInt32} (declId : Nat)
    (hne : s2 ≠ s1) :
    (r.register s1 declId).lookup s2 = r.lookup s2 := by
  have hbeq : (s1 == s2) = false := beq_false_of_ne (Ne.symm hne)
  simp [ParserRegistry.register, ParserRegistry.lookup, hbeq]

structure GraphNode where
  id : Nat
  seed : UInt64
  children : List Nat

def graphStep (nodes : Nat → GraphNode) (state : Nat → UInt64) (v : Nat) : UInt64 :=
  (nodes v).children.foldl (fun acc c => acc ||| state c) (state v ||| (nodes v).seed)

private theorem hasAxis_or_left (x y : UInt64) (a : Axis) (h : hasAxis x a = true) :
    hasAxis (x ||| y) a = true := by
  simp only [hasAxis, bne_iff_ne, ne_eq] at h ⊢
  intro hzero
  have hbit : ∀ (k : Nat) (hk : k < 64),
      ((x ||| y) &&& axisBit a).toBitVec[k] = false := by
    intro k hk
    rw [hzero]
    simp
  have hx0 : ∀ (k : Nat) (hk : k < 64), (x &&& axisBit a).toBitVec[k] = false := by
    intro k hk
    have hk0 := hbit k hk
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or] at hk0 ⊢
    cases hx : x.toBitVec[k] <;> cases hy : y.toBitVec[k] <;> cases ha : (axisBit a).toBitVec[k] <;>
      simp [hx, hy, ha] at hk0 ⊢
  apply h
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simpa [UInt64.toBitVec_zero] using hx0 k hk

theorem graph_seed_included (nodes : Nat → GraphNode) (state : Nat → UInt64)
    (v : Nat) (a : Axis) (h : hasAxis (nodes v).seed a = true) :
    hasAxis (graphStep nodes state v) a = true := by
  have fold_mono : ∀ (cs : List Nat) (init : UInt64),
      hasAxis init a = true → hasAxis (cs.foldl (fun acc c => acc ||| state c) init) a = true := by
    intro cs
    induction cs with
    | nil =>
      intro init hi
      exact hi
    | cons c rest ih =>
      intro init hi
      exact ih (init ||| state c) (hasAxis_or_left init (state c) a hi)
  apply fold_mono
  have hcomm : (state v ||| (nodes v).seed) = ((nodes v).seed ||| state v) := by
    apply UInt64.eq_of_toBitVec_eq
    simp [BitVec.or_comm]
  rw [hcomm]
  exact hasAxis_or_left (nodes v).seed (state v) a h

abbrev Scope := List (UInt32 × Nat)

def pushBinding (sc : Scope) (name : UInt32) (binding : Nat) : Scope := (name, binding) :: sc
def popScope (sc : Scope) : Scope := sc.tail
def lookupScope (sc : Scope) (name : UInt32) : Option Nat :=
  (sc.find? (fun p => p.1 == name)).map (·.2)

theorem scope_binding_installed (sc : Scope) (name : UInt32) (b : Nat) :
    lookupScope (pushBinding sc name b) name = some b := by
  simp [pushBinding, lookupScope]

theorem scope_binding_shadows (sc : Scope) (name : UInt32) (outer inner : Nat) :
    lookupScope (pushBinding (pushBinding sc name outer) name inner) name = some inner := by
  simp [pushBinding, lookupScope]

theorem scope_restored_exact (sc : Scope) (name : UInt32) (b : Nat) :
    popScope (pushBinding sc name b) = sc := by
  simp [popScope, pushBinding]

def visitOccurrences (nodes : Nat → GraphNode) : Nat → Nat → UInt64
  | 0, v => (nodes v).seed
  | fuel + 1, v =>
    (nodes v).children.foldl (fun acc c => acc ||| visitOccurrences nodes fuel c) (nodes v).seed

theorem recursive_visit_retains_seed (nodes : Nat → GraphNode) (fuel v : Nat) (a : Axis)
    (h : hasAxis (nodes v).seed a = true) :
    hasAxis (visitOccurrences nodes fuel v) a = true := by
  cases fuel with
  | zero =>
    simpa [visitOccurrences] using h
  | succ f =>
    simp only [visitOccurrences]
    have fold_mono : ∀ (cs : List Nat) (init : UInt64),
        hasAxis init a = true →
        hasAxis (cs.foldl (fun acc c => acc ||| visitOccurrences nodes f c) init) a = true := by
      intro cs
      induction cs with
      | nil =>
        intro init hi
        exact hi
      | cons c rest ih =>
        intro init hi
        exact ih (init ||| visitOccurrences nodes f c)
          (hasAxis_or_left init (visitOccurrences nodes f c) a hi)
    exact fold_mono (nodes v).children (nodes v).seed h

def crossingAllowed (actual expected : UInt64) : Prop :=
  ∀ a : Axis, hasAxis actual a = true → hasAxis expected a = true

theorem crossing_transitive {x y z : UInt64}
    (hxy : crossingAllowed x y) (hyz : crossingAllowed y z) :
    crossingAllowed x z :=
  fun a hx => hyz a (hxy a hx)

theorem parser_scope_graph_crossing_sound
    (r : ParserRegistry) (sc : Scope) (sym : UInt32) (declId : Nat)
    (nodes : Nat → GraphNode) (state : Nat → UInt64) (expected : UInt64)
    (hDemanded : crossingAllowed (graphStep nodes state declId) expected) :
    (r.register sym declId).lookup sym = some declId ∧
    lookupScope (pushBinding sc sym declId) sym = some declId ∧
    (∀ a : Axis, hasAxis (nodes declId).seed a = true → hasAxis expected a = true) := by
  refine ⟨parser_registration_resolves r sym declId,
          scope_binding_installed sc sym declId, ?_⟩
  intro a ha
  exact hDemanded a (graph_seed_included nodes state declId a ha)

end Vesper.ModalCoverage
