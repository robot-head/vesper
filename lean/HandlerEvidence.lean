import Std

/- Source environments are innermost first. The direct fiber ABI stores
   installations in the opposite order. Resolve a lexical site once,
   then carry the selected identity across a park and an unwind. -/
namespace Vesper.HandlerEvidence

structure Site where
  effect : Nat
  key : Nat
  label : Option Nat
  deriving DecidableEq

inductive Query where
  | effect (tag : Nat)
  | instanceKey (key : Nat)
  | labelled (label : Nat)

def provides (q : Query) (s : Site) : Bool :=
  match q with
  | .effect tag => s.effect == tag
  | .instanceKey key => s.key == key
  | .labelled l => s.label == some l

structure Slot where
  site : Site
  identity : Nat
  deriving DecidableEq

-- The static computation can inspect effect keys and labels, never the
-- fresh installation identities chosen at run time.
def depth (q : Query) : List Site → Option Nat
  | [] => none
  | site :: outer => if provides q site then some outer.length else depth q outer

def dispatch (q : Query) (env : List Slot) :=
  env.find? (fun slot => provides q slot.site)

def load (slots : List Slot) (offset : Option Nat) :=
  offset.bind fun i => slots[i]?

theorem depth_in_bounds (q : Query) (env : List Site) (i : Nat)
    (resolved : depth q env = some i) : i < env.length := by
  induction env with
  | nil => simp [depth] at resolved
  | cons site outer ih =>
    simp only [depth] at resolved
    split at resolved
    · simp_all
    · exact Nat.lt_succ_of_lt (ih resolved)

theorem lexical_load (q : Query) (env : List Slot) :
    load env.reverse (depth q (env.map Slot.site)) = dispatch q env := by
  induction env with
  | nil => rfl
  | cons slot outer ih =>
    simp only [List.map_cons, depth, List.reverse_cons, List.length_map,
      dispatch, List.find?_cons]
    cases hp : provides q slot.site with
    | true => simp [load]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← show load outer.reverse (depth q (outer.map Slot.site)) =
        outer.find? (fun s => provides q s.site) from ih]
      cases h : depth q (outer.map Slot.site) with
      | none => rfl
      | some i =>
        have bound := depth_in_bounds q _ i h
        simp only [List.length_map] at bound
        simp only [load, Option.bind_some]
        apply List.getElem?_append_left
        simpa using bound

-- A register and a frame offset live in distinct address spaces even
-- when they have the same numeric index.
inductive Location where
  | reg (index : Nat)
  | spill (offset : Nat)
  deriving DecidableEq

abbrev Bank := Location → Option Slot

def put (bank : Bank) (dst : Location) (value : Option Slot) : Bank :=
  fun atLoc => if atLoc = dst then value else bank atLoc

def save (bank : Bank) (reg offset : Nat) :=
  put bank (.spill offset) (bank (.reg reg))

def restore (bank : Bank) (reg offset : Nat) :=
  put bank (.reg reg) (bank (.spill offset))

def execute (bank : Bank) : List (Location × Option Slot) → Bank
  | [] => bank
  | (atLoc, value) :: rest => execute (put bank atLoc value) rest

theorem untouched (bank : Bank) (loc : Location) (writes : List (Location × Option Slot))
    (separate : loc ∉ writes.map Prod.fst) : execute bank writes loc = bank loc := by
  induction writes generalizing bank with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨dst, value⟩ := w
    simp only [List.map_cons, List.mem_cons, not_or] at separate
    rw [execute, ih _ separate.2]
    simp [put, separate.1]

theorem spill_round_trip (q : Query) (env : List Slot) (bank : Bank) (reg offset : Nat)
    (writes : List (Location × Option Slot))
    (disjoint : Location.spill offset ∉ writes.map Prod.fst) :
    let loaded := put bank (.reg reg) (load env.reverse (depth q (env.map Slot.site)))
    let after := execute (save loaded reg offset) writes
    restore after reg offset (.reg reg) = dispatch q env := by
  simp [restore, put, untouched _ _ _ disjoint, save, lexical_load]

-- Unwinding pops a suffix of the physical vector. Freshness prevents a
-- captured slot from being mistaken for the next handler at that depth.
def resume (vector : List Slot) (identity : Nat) :=
  vector.find? (fun s => s.identity == identity)

theorem unwound_rejected (inner outer : List Slot) (slot : Slot)
    (fresh : ((inner ++ outer).map Slot.identity).Nodup)
    (captured : slot ∈ inner) : resume outer.reverse slot.identity = none := by
  have disjoint := (List.nodup_append.mp (by simpa using fresh :
      (inner.map Slot.identity ++ outer.map Slot.identity).Nodup)).2.2
  have gone : slot.identity ∉ outer.map Slot.identity :=
    fun present => disjoint slot.identity (List.mem_map_of_mem captured) slot.identity present rfl
  simp [resume, List.find?_eq_none]
  grind

end Vesper.HandlerEvidence
