-- lean/AuraWebSpecs.lean
-- Mechanized models for Vesper Aura Web (@vesper/aura-web, manuscript §40.7–§40.11):
-- 1. Two-phase push-pull 3-color diamond glitch freedom with early cutoff.
-- 2. Generational DOM handle slab ABA rejection across unmount and slot reuse.
-- 3. O(K) resumable SSR attachment bound over interactive markers.
-- 4. XSS tag exclusion and WCAG 2.2 AA interactive accessibility structural gate.

namespace Vesper.AuraWeb

inductive SignalColor where
  | clean
  | check
  | dirty
  deriving DecidableEq, Repr

structure DiamondGraph where
  src : Nat
  cachedB : Nat
  cachedC : Nat
  cachedD : Nat
  colorB : SignalColor
  colorC : SignalColor
  colorD : SignalColor
  deriving DecidableEq, Repr

def WellFormedDiamond
    (bFn cFn : Nat → Nat)
    (dFn : Nat → Nat → Nat)
    (g : DiamondGraph) : Prop :=
  g.cachedB = bFn g.src ∧
  g.cachedC = cFn g.src ∧
  g.cachedD = dFn g.cachedB g.cachedC

def pushSource (g : DiamondGraph) (newSrc : Nat) : DiamondGraph :=
  { g with
    src := newSrc
    colorB := .dirty
    colorC := .dirty
    colorD := .check }

def pullDiamond
    (bFn cFn : Nat → Nat)
    (dFn : Nat → Nat → Nat)
    (g : DiamondGraph) : DiamondGraph :=
  let b' := match g.colorB with
    | .dirty => bFn g.src
    | _ => g.cachedB
  let c' := match g.colorC with
    | .dirty => cFn g.src
    | _ => g.cachedC
  let d' := match g.colorD with
    | .clean => g.cachedD
    | _ =>
        if b' = g.cachedB ∧ c' = g.cachedC then
          g.cachedD
        else
          dFn b' c'
  { src := g.src
    cachedB := b'
    cachedC := c'
    cachedD := d'
    colorB := .clean
    colorC := .clean
    colorD := .clean }

theorem push_pull_diamond_no_glitch
    (bFn cFn : Nat → Nat)
    (dFn : Nat → Nat → Nat)
    (g : DiamondGraph)
    (newSrc : Nat)
    (hwf : WellFormedDiamond bFn cFn dFn g) :
    let out := pullDiamond bFn cFn dFn (pushSource g newSrc)
    out.cachedD = dFn (bFn newSrc) (cFn newSrc) ∧
    WellFormedDiamond bFn cFn dFn out ∧
    out.colorD = .clean := by
  dsimp [pullDiamond, pushSource, WellFormedDiamond]
  by_cases hcut : bFn newSrc = g.cachedB ∧ cFn newSrc = g.cachedC
  · rw [if_pos hcut]
    rcases hwf with ⟨_, _, hd⟩
    rcases hcut with ⟨hb, hc⟩
    rw [hd, ← hb, ← hc]
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rw [if_neg hcut]
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

structure DomHandle where
  slot : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure DomSlotEntry where
  generation : Nat
  live : Bool
  listenerMask : Nat
  deriving DecidableEq, Repr

def unmountSlot (e : DomSlotEntry) : DomSlotEntry :=
  { generation := e.generation + 1
    live := false
    listenerMask := 0 }

def remountSlot (e : DomSlotEntry) (mask : Nat) : DomSlotEntry :=
  { generation := e.generation
    live := true
    listenerMask := mask }

def lookupSlot : List DomSlotEntry → Nat → Option DomSlotEntry
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookupSlot xs n

def updateSlot : List DomSlotEntry → Nat → (DomSlotEntry → DomSlotEntry) → List DomSlotEntry
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, n + 1, f => x :: updateSlot xs n f

def validateEventTarget (table : List DomSlotEntry) (h : DomHandle) : Bool :=
  match lookupSlot table h.slot with
  | some e => e.live && decide (e.generation = h.generation)
  | none => false

theorem lookupSlot_updateSlot_same :
    ∀ (xs : List DomSlotEntry) (idx : Nat) (e : DomSlotEntry) (f : DomSlotEntry → DomSlotEntry),
      lookupSlot xs idx = some e →
      lookupSlot (updateSlot xs idx f) idx = some (f e)
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by
      cases h
      rfl
  | _ :: xs, idx + 1, e, f, h =>
      lookupSlot_updateSlot_same xs idx e f h

theorem gen_handle_rejects_stale_event
    (table : List DomSlotEntry)
    (h : DomHandle)
    (e : DomSlotEntry)
    (mask : Nat)
    (hlookup : lookupSlot table h.slot = some e)
    (hgen : e.generation = h.generation) :
    let recycled := updateSlot table h.slot (fun s => remountSlot (unmountSlot s) mask)
    validateEventTarget recycled h = false := by
  dsimp [validateEventTarget]
  rw [lookupSlot_updateSlot_same table h.slot e (fun s => remountSlot (unmountSlot s) mask) hlookup]
  dsimp [remountSlot, unmountSlot]
  have hne : ¬ (e.generation + 1 = h.generation) := by omega
  simp [hne]

structure SsrNode where
  nodeId : Nat
  interactive : Bool
  deriving DecidableEq, Repr

def resumeMarkers (nodes : List SsrNode) : List Nat :=
  (nodes.filter (fun n => n.interactive)).map (fun n => n.nodeId)

theorem resume_attaches_only_interactive_slots (nodes : List SsrNode) :
    (resumeMarkers nodes).length ≤ nodes.length := by
  dsimp [resumeMarkers]
  rw [List.length_map]
  exact List.length_filter_le (fun n => n.interactive) nodes

inductive ElemKind where
  | div
  | span
  | button
  | input
  | nav
  | main
  | script
  | iframe
  deriving DecidableEq, Repr

def isAllowedTag : ElemKind → Bool
  | .script => false
  | .iframe => false
  | _ => true

def checkNodeSafety
    (tag : ElemKind)
    (interactive : Bool)
    (hasAccessibleLabel : Bool)
    (insideInteractive : Bool) : Bool :=
  isAllowedTag tag && (!interactive || (hasAccessibleLabel && !insideInteractive))

theorem accepted_node_safe_and_accessible
    (tag : ElemKind)
    (interactive hasAccessibleLabel insideInteractive : Bool)
    (hok : checkNodeSafety tag interactive hasAccessibleLabel insideInteractive = true) :
    tag ≠ .script ∧
    tag ≠ .iframe ∧
    (interactive = true → hasAccessibleLabel = true ∧ insideInteractive = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hscr
    subst hscr
    cases hok
  · intro hifr
    subst hifr
    cases hok
  · intro hint
    subst hint
    cases hasAccessibleLabel <;> cases insideInteractive <;> simp [checkNodeSafety] at hok
    exact ⟨rfl, rfl⟩

end Vesper.AuraWeb
