import CapabilityEffects

/-!
# Host permissions for compiled bindings

The input is the decoded function index space of a validated core WebAssembly
module. It has function imports only, private tables with known element
segments, no reference-valued arguments or results, and no start function.
Direct calls include tail calls. An indirect call may select any function
from an element segment. An import may call back through any function export.

The decoder and the assignment of host permissions to imports are trusted.
The reachability certificate is untrusted. It has to account for every
successor and also exhibit a path to every binding that it charges.
-/

namespace CompiledHostEffects

open CapabilityEffects

inductive Binding where
  | host (required : UInt64)
  | body (direct : List Nat) (indirect : Bool)

structure Program where
  bindings : List Binding
  elements : List Nat
  exports : List Nat

def Program.ids (p : Program) : List Nat := List.range p.bindings.length

def Program.binding (p : Program) (v : Nat) : Binding :=
  p.bindings.getD v (.body [] false)

/-- Each of the three transfers available in the admitted core fragment. -/
inductive Transfer (p : Program) : Nat → Nat → Prop where
  | direct {v w targets table} :
      p.binding v = .body targets table → w ∈ targets → Transfer p v w
  | indirect {v w targets} :
      p.binding v = .body targets true → w ∈ p.elements → Transfer p v w
  | reenter {v w required} :
      p.binding v = .host required → w ∈ p.exports → Transfer p v w

inductive Visits (p : Program) (start : Nat) : Nat → Prop where
  | enter : Visits p start start
  | next {v w} : Visits p start v → Transfer p v w → Visits p start w

def Program.graph (p : Program) (ceiling : UInt64) : EffectGraph := fun v =>
  match p.binding v with
  | .host mask => ⟨.wasiHostImport, mask, [], p.exports, ceiling⟩
  | .body calls indirect =>
      ⟨.vesperFn, 0, calls, if indirect then p.elements else [], ceiling⟩

variable {p : Program} {cap : UInt64} {v w t : Nat}

theorem transfer_iff :
    Transfer p v w ↔ DependsOn (p.graph cap) v w := by
  constructor
  · intro h
    cases h with
    | direct body mem | indirect body mem | reenter body mem =>
      simp [DependsOn, Program.graph, body, mem]
  · intro h
    cases eq : p.binding v with
    | host mask =>
      exact .reenter eq (by simpa [DependsOn, Program.graph, eq] using h)
    | body calls table =>
      cases table with
      | false => exact .direct eq (by simpa [DependsOn, Program.graph, eq] using h)
      | true =>
        simp [DependsOn, Program.graph, eq] at h
        exact h.elim (.direct eq) (.indirect eq)

/-- The route omits the starting vertex. An empty route witnesses the entry. -/
def route (g : EffectGraph) (v t : Nat) : List Nat → Bool
  | [] => v == t
  | w :: rest =>
      ((g v).callees.contains w || (g v).callbacks.contains w) && route g w t rest

def closed (g : EffectGraph) (vs : List Nat) : Bool :=
  vs.all fun v => (g v).callees.all vs.contains && (g v).callbacks.all vs.contains

abbrev Certificate := List (Nat × List Nat)

def members (c : Certificate) : List Nat := c.map Prod.fst

def valid (p : Program) (entry : Nat) (c : Certificate) : Bool :=
  let g := p.graph 0
  p.ids.contains entry && closed g p.ids &&
    (members c).contains entry && closed g (members c) &&
    c.all fun (v, path) => route g entry v path

def permits (p : Program) (c : Certificate) (cap : UInt64) : Bool :=
  (members c).all fun v =>
    let needed := (p.graph cap v).directMask
    needed &&& cap == needed

def required (p : Program) (c : Certificate) : UInt64 :=
  (members c).foldr (fun v mask => (p.graph 0 v).directMask ||| mask) 0

private theorem same_edges (p : Program) (cap : UInt64) (v : Nat) :
    (p.graph 0 v).callees = (p.graph cap v).callees ∧
    (p.graph 0 v).callbacks = (p.graph cap v).callbacks := by
  unfold Program.graph
  cases p.binding v <;> exact ⟨rfl, rfl⟩

theorem route_sound {path : List Nat} (ok : route (p.graph 0) v t path = true) :
    EffectPath (p.graph cap) v t (v :: path) := by
  induction path generalizing v with
  | nil =>
    simp only [route, beq_iff_eq] at ok
    subst t
    exact .here v
  | cons w rest ih =>
    simp only [route, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ok
    obtain ⟨calls, callbacks⟩ := same_edges p cap v
    exact .step (by simpa only [DependsOn, calls, callbacks] using ok.1) (ih ok.2)

theorem closed_sound {vs : List Nat} (ok : closed (p.graph 0) vs = true) :
    ClosedOn (p.graph cap) vs := by
  intro v mem w edge
  have h := List.all_eq_true.mp ok v mem
  obtain ⟨calls, callbacks⟩ := same_edges p cap v
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, calls, callbacks] at h
  exact edge.elim (h.1 w) (h.2 w)

variable {c : Certificate} {entry : Nat}

/-- A certificate may neither omit a possible call nor charge an unreachable
import. Cycles through callbacks require no bound on the execution length. -/
theorem members_iff (ok : valid p entry c = true) (cap : UInt64) :
    t ∈ members c ↔ ∃ xs, EffectPath (p.graph cap) entry t xs := by
  simp only [valid, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at ok
  obtain ⟨⟨⟨bounds, start⟩, edges⟩, routes⟩ := ok
  clear bounds
  constructor
  · intro mem
    obtain ⟨⟨u, path⟩, recorded, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, route_sound (routes (u, path) recorded)⟩
  · rintro ⟨xs, path⟩
    clear routes
    induction path with
    | here => exact start
    | step edge _ ih => exact ih (closed_sound edges _ start _ edge)

private theorem mask_iff (need cap : UInt64) :
    need &&& cap = need ↔ withinHostCeiling need cap := by
  constructor
  · intro subset bit h
    simp only [hasEffectBit, bne_iff_ne, ne_eq] at h ⊢
    intro zero
    apply h
    rw [← subset]
    apply UInt64.eq_of_toBitVec_eq
    have z := congrArg UInt64.toBitVec zero
    rw [UInt64.toBitVec_and, UInt64.toBitVec_zero] at z
    rw [UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.and_assoc, z]
    simp
  · intro h
    have missing : need &&& ~~~cap = 0 := by
      apply Classical.byContradiction
      intro nz
      have bad := h (~~~cap) (by simpa [hasEffectBit] using nz)
      simp only [hasEffectBit, bne_iff_ne] at bad
      exact bad (UInt64.eq_of_toBitVec_eq (by simp))
    apply UInt64.eq_of_toBitVec_eq
    have disjoint := congrArg UInt64.toBitVec missing
    rw [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero] at disjoint
    have split := @BitVec.and_or_distrib_left 64 need.toBitVec cap.toBitVec (~~~cap.toBitVec)
    rw [BitVec.or_not_self, BitVec.and_allOnes, disjoint] at split
    simpa using split.symm

/-- The checked import test gives exactly the entry ceiling of the finite
least fixed point, without enumerating paths around reentrant cycles. -/
theorem permits_iff (ok : valid p entry c = true) :
    permits p c cap = true ↔
      withinHostCeiling (propagate (p.graph cap) p.ids.length entry) cap := by
  have facts := ok
  simp only [valid, Bool.and_eq_true, List.contains_iff_mem] at facts
  have entryCap : (p.graph cap entry).hostCeiling = cap := by
    unfold Program.graph
    cases p.binding entry <;> rfl
  have exactCeiling := host_ceiling_iff (g := p.graph cap)
    (closed_sound facts.1.1.1.2) facts.1.1.1.1
  rw [entryCap] at exactCeiling
  rw [exactCeiling]
  simp only [permits, List.all_eq_true, beq_iff_eq, mask_iff]
  constructor
  · exact fun allowed t xs path => allowed t ((members_iff ok cap).mpr ⟨xs, path⟩)
  · intro allowed t mem
    obtain ⟨xs, path⟩ := (members_iff ok cap).mp mem
    exact allowed t xs path

private theorem charged (p : Program) (vs : List Nat) (bit : UInt64) :
    hasEffectBit (vs.foldr (fun v mask => (p.graph 0 v).directMask ||| mask) 0) bit = true ↔
      ∃ v ∈ vs, hasEffectBit (p.graph cap v).directMask bit = true := by
  induction vs with
  | nil => simp [hasEffectBit]
  | cons v rest ih =>
    have join (x y : UInt64) :
        hasEffectBit (x ||| y) bit = true ↔
        hasEffectBit x bit = true ∨ hasEffectBit y bit = true := by
      simp only [hasEffectBit, bne_iff_ne, Ne, ← UInt64.toBitVec_inj,
        UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero,
        BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
      grind
    have direct : (p.graph 0 v).directMask = (p.graph cap v).directMask := by
      unfold Program.graph
      cases p.binding v <;> rfl
    rw [List.foldr_cons, join, ih, direct]
    simp

/-- Every ceiling admitting the entry includes this mask, and this mask alone
is sufficient. An overestimate in a submitted mask also fails the check. -/
theorem least (ok : valid p entry c = true) :
    withinHostCeiling (propagate (p.graph cap) p.ids.length entry) cap ↔
      required p c &&& cap = required p c := by
  rw [← permits_iff ok, mask_iff]
  simp only [permits, List.all_eq_true, beq_iff_eq, mask_iff]
  constructor
  · intro allow bit used
    obtain ⟨v, inside, uses⟩ := (charged (cap := cap) p (members c) bit).mp used
    exact allow v inside bit uses
  · intro allow v mem bit used
    exact allow bit ((charged (cap := cap) p (members c) bit).mpr ⟨v, mem, used⟩)

/-- Every finite sequence of decoded transfers, including repeated entries
from the host, stays inside the certified region. -/
theorem covers_transfers (ok : valid p entry c = true) (allowed : permits p c cap = true)
    (taken : Visits p entry t) :
    withinHostCeiling (p.graph cap t).directMask cap := by
  have facts := ok
  simp only [valid, Bool.and_eq_true, List.contains_iff_mem] at facts
  have included : t ∈ members c := by
    induction taken with
    | enter => exact facts.1.1.2
    | next _ step ih =>
      exact closed_sound facts.1.2 _ ih _ ((transfer_iff (cap := cap)).mp step)
  exact (mask_iff _ _).mp (beq_iff_eq.mp (List.all_eq_true.mp allowed t included))

end CompiledHostEffects
