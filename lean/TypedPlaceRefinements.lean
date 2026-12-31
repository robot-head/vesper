import MetatheoryPlaces
import RefinementPlaces
import StrongUpdate

/-!
Connect snapshot refinements to the actual value writes of the mutable-place
calculus, including linear payloads. A lens is lawful only on initialized,
well-shaped roots and same-typed replacements. The separate resource balance
obligation requires returning/consuming the old payload; logical snapshots
never grant permission to duplicate or silently overwrite a linear owner.
This does not add dependent types to the source checker or cover partial
initialization as an initialized-value lens.
-/
namespace Vesper.TypedPlaceRefinements
open Vesper.Metatheory.Places
open Vesper.EffectPlaces

abbrev TypedValue (ty : Ty) := { value : Val // VT value ty }

theorem set_get_initialized : ∀ {path : Path} {value : Val} {root field : Ty},
    VT value root → root.at path = some field → value.set path (value.at path) = value
  | [], _, _, _, _, _ => by simp
  | head :: tail, value, root, field, typed, existsPath => by
      cases head <;> cases root <;> simp [Ty.at] at existsPath <;>
        cases value <;> simp [VT] at typed
      · simp only [Val.set, Val.at]
        rw [set_get_initialized typed.1 existsPath]
      · simp only [Val.set, Val.at]
        rw [set_get_initialized typed.2 existsPath]

theorem set_set_initialized : ∀ {path : Path} {value : Val} {root field : Ty},
    VT value root → root.at path = some field → ∀ first second,
      (value.set path first).set path second = value.set path second
  | [], _, _, _, _, _, _, _ => by simp
  | head :: tail, value, root, field, typed, existsPath, first, second => by
      cases head <;> cases root <;> simp [Ty.at] at existsPath <;>
        cases value <;> simp [VT] at typed
      · simp only [Val.set]
        rw [set_set_initialized typed.1 existsPath first second]
      · simp only [Val.set]
        rw [set_set_initialized typed.2 existsPath first second]

theorem disjoint_sets_commute : ∀ {p q : Path} (value first second : Val), ¬ Ovl p q →
    (value.set p first).set q second = (value.set q second).set p first
  | [], _, _, _, _, disjoint => absurd (.inl trivial) disjoint
  | _ :: _, [], _, _, _, disjoint => absurd (.inr trivial) disjoint
  | a :: p, b :: q, value, first, second, disjoint => by
      cases a <;> cases b <;> simp [Ovl, Pre] at disjoint <;>
        cases value <;> simp only [Val.set]
      all_goals first
        | rfl
        | exact congrArg (fun v => Val.pair v _) (disjoint_sets_commute (p := p) (q := q) _ first second (by simpa [Ovl] using disjoint))
        | exact congrArg (fun v => Val.pair _ v) (disjoint_sets_commute (p := p) (q := q) _ first second (by simpa [Ovl] using disjoint))

variable {root field : Ty}

def valueLens (path : Path) (valid : root.at path = some field) :
    Lens (TypedValue root) (TypedValue field) :=
  (fun value => ⟨value.val.at path, vt_at value.property valid⟩,
   fun value replacement => ⟨value.val.set path replacement.val,
     vt_replace value.property (vt_at value.property valid) replacement.property⟩)

theorem value_lens_lawful (path : Path) (valid : root.at path = some field) :
    Lawful (valueLens path valid) := by
  refine ⟨?_, ?_, ?_⟩
  · intro value replacement
    apply Subtype.ext
    exact at_set_same replacement.val (vt_valid value.property valid)
  · intro value
    apply Subtype.ext
    exact set_get_initialized value.property valid
  · intro value first second
    apply Subtype.ext
    exact set_set_initialized value.property valid first.val second.val

theorem value_lenses_disjoint (p q : Path)
    (validP : root.at p = some field) (validQ : root.at q = some other)
    (disjoint : ¬ Ovl p q) :
    RefinementPlaces.DisjointLenses (valueLens p validP) (valueLens q validQ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro value incoming
    apply Subtype.ext
    exact at_set_disj value.val incoming.val disjoint
  · intro value incoming
    apply Subtype.ext
    exact at_set_disj value.val incoming.val (fun overlap => disjoint (ovl_symm overlap))
  · intro value first second
    apply Subtype.ext
    exact (disjoint_sets_commute value.val first.val second.val disjoint).symm

def pairedLens (p q : Path) (validP : root.at p = some field) (validQ : root.at q = some field) :
    Lens (TypedValue root) (TypedValue field × TypedValue field) :=
  RefinementPlaces.together (valueLens p validP) (valueLens q validQ)

theorem paired_lens_lawful (p q : Path) (validP : root.at p = some field)
    (validQ : root.at q = some field) (disjoint : ¬ Ovl p q) :
    Lawful (pairedLens p q validP validQ) :=
  RefinementPlaces.together_lawful _ _ (value_lens_lawful p validP)
    (value_lens_lawful q validQ) (value_lenses_disjoint p q validP validQ disjoint)

def swapValues (p q : Path) (validP : root.at p = some field) (validQ : root.at q = some field)
    (before : TypedValue root) : TypedValue root :=
  (pairedLens p q validP validQ).2 before
    ((valueLens q validQ).1 before, (valueLens p validP).1 before)

theorem swap_snapshot (p q : Path) (validP : root.at p = some field)
    (validQ : root.at q = some field) (disjoint : ¬ Ovl p q)
    (P : TypedValue root → Prop) (before : TypedValue root) (pre : P before) :
    RefinementPlaces.Post (pairedLens p q validP validQ)
      (fun value => ((valueLens q validQ).1 value, (valueLens p validP).1 value)) P
      (swapValues p q validP validQ before) :=
  RefinementPlaces.patch_post _ (paired_lens_lawful p q validP validQ disjoint) _ P before pre

theorem swap_preserves_every_identity (p q : Path) (validP : root.at p = some field)
    (validQ : root.at q = some field) (disjoint : ¬ Ovl p q)
    (before : TypedValue root) (resource : Nat) :
    (swapValues p q validP validQ before).val.cnt resource = before.val.cnt resource := by
  have first := cnt_set resource (before.val.at q) (vt_valid before.property validP)
  have middleTyped := vt_replace before.property (vt_at before.property validP)
    (vt_at before.property validQ)
  have second := cnt_set resource (before.val.at p) (vt_valid middleTyped validQ)
  rw [at_set_disj before.val (before.val.at q) disjoint] at second
  change ((before.val.set p (before.val.at q)).set q (before.val.at p)).cnt resource = _
  omega

theorem swap_preserves_freshness (p q : Path) (validP : root.at p = some field)
    (validQ : root.at q = some field) (before : TypedValue root) (fresh : before.val.allLt next) :
    (swapValues p q validP validQ before).val.allLt next :=
  allLt_set q (allLt_set p fresh (allLt_at q fresh)) (allLt_at p fresh)

theorem swap_refinement_and_ownership (p q : Path) (validP : root.at p = some field)
    (validQ : root.at q = some field) (disjoint : ¬ Ovl p q)
    (P : TypedValue root → Prop) (before : TypedValue root) (pre : P before)
    (unique : ∀ resource, before.val.cnt resource ≤ 1) (fresh : before.val.allLt next) :
    RefinementPlaces.Post (pairedLens p q validP validQ)
      (fun value => ((valueLens q validQ).1 value, (valueLens p validP).1 value)) P
      (swapValues p q validP validQ before) ∧
      (∀ resource, (swapValues p q validP validQ before).val.cnt resource ≤ 1) ∧
      (swapValues p q validP validQ before).val.allLt next := by
  refine ⟨swap_snapshot p q validP validQ disjoint P before pre, ?_,
    swap_preserves_freshness p q validP validQ before fresh⟩
  intro resource
  rw [swap_preserves_every_identity p q validP validQ disjoint]
  exact unique resource

theorem typed_write_snapshot (path : Path) (valid : root.at path = some field)
    (rhs : TypedValue root → TypedValue field) (P : TypedValue root → Prop)
    (before : TypedValue root) (pre : P before) :
    RefinementPlaces.Post (valueLens path valid) rhs P
      ((valueLens path valid).2 before (rhs before)) :=
  RefinementPlaces.patch_post _ (value_lens_lawful path valid) rhs P before pre

theorem typed_snapshot_exact (path : Path) (valid : root.at path = some field)
    (rhs : TypedValue root → TypedValue field) (P : TypedValue root → Prop)
    (after : TypedValue root) :
    RefinementPlaces.Post (valueLens path valid) rhs P after ↔
      ∃ before, P before ∧ before.val.set path (rhs before).val = after.val := by
  rw [RefinementPlaces.post_iff_patch _ (value_lens_lawful path valid)]
  constructor
  · rintro ⟨before, pre, written⟩
    exact ⟨before, pre, congrArg Subtype.val written⟩
  · rintro ⟨before, pre, written⟩
    exact ⟨before, pre, Subtype.ext written⟩

-- This is the resource obligation that a purely logical lens law cannot supply.
-- Returning the old field alongside the updated root preserves every identity.
theorem exchange_resource_balance (path : Path) (valid : root.at path = some field)
    (before : TypedValue root) (incoming : TypedValue field) (resource : Nat) :
    ((valueLens path valid).2 before incoming).val.cnt resource +
      ((valueLens path valid).1 before).val.cnt resource =
      before.val.cnt resource + incoming.val.cnt resource :=
  cnt_set resource incoming.val (vt_valid before.property valid)

theorem exchange_preserves_unique_ownership (path : Path) (valid : root.at path = some field)
    (before : TypedValue root) (incoming : TypedValue field)
    (unique : ∀ resource, before.val.cnt resource + incoming.val.cnt resource ≤ 1) :
    ∀ resource, ((valueLens path valid).2 before incoming).val.cnt resource +
      ((valueLens path valid).1 before).val.cnt resource ≤ 1 := by
  intro resource
  rw [exchange_resource_balance]
  exact unique resource

theorem disjoint_projection_preserved (path other : Path) (valid : root.at path = some field)
    (before : TypedValue root) (incoming : TypedValue field) (disjoint : ¬ Ovl path other) :
    (((valueLens path valid).2 before incoming).val).at other = before.val.at other :=
  at_set_disj before.val incoming.val disjoint

-- The frame setter used by FStep.assign and FStep.swap uses precisely this
-- value update, rather than a distinct model of mutation.
theorem frame_write_matches_lens (frame : Frame) (localIndex : Nat) (path : Path)
    (valid : root.at path = some field) (before : TypedValue root) (incoming : TypedValue field)
    (atLocal : frame.get localIndex = before.val) :
    (frame.wr localIndex path incoming.val).get localIndex = ((valueLens path valid).2 before incoming).val := by
  have initialized : VT ((frame.get localIndex).at []) root := by simpa [atLocal] using before.property
  have inBounds := get_lt initialized
  simp [frame_wr_get, inBounds, atLocal, valueLens]

theorem frame_swap_matches_lens (frame : Frame) (localIndex : Nat) (p q : Path)
    (validP : root.at p = some field) (validQ : root.at q = some field)
    (before : TypedValue root) (atLocal : frame.get localIndex = before.val) :
    ((frame.wr localIndex p (before.val.at q)).wr localIndex q (before.val.at p)).get localIndex =
      (swapValues p q validP validQ before).val :=
  frame_write_matches_lens _ localIndex q validQ
    ((valueLens p validP).2 before ((valueLens q validQ).1 before))
    ((valueLens p validP).1 before)
    (frame_write_matches_lens frame localIndex p validP before ((valueLens q validQ).1 before) atLocal)

theorem own_swap_operational_step (program : Prog) (fiber : Fiber) (store : Store)
    (older : List Frame) (frame : Frame) (rest : List Stmt) (localIndex : Nat) (p q : Path)
    (running : fiber.susp = false) (stack : fiber.stack = older ++ [frame])
    (code : frame.code = .swap ⟨.own localIndex, p⟩ ⟨.own localIndex, q⟩ :: rest) :
    FStep program fiber store
      { fiber with stack := older ++ [
        (({ frame with code := rest } : Frame).wr localIndex p ((frame.get localIndex).at q)).wr
          localIndex q ((frame.get localIndex).at p)] } store [] :=
  .swap running stack code

theorem frame_write_refinement_and_resources (frame : Frame) (localIndex : Nat) (path : Path)
    (valid : root.at path = some field) (before : TypedValue root)
    (rhs : TypedValue root → TypedValue field) (P : TypedValue root → Prop)
    (atLocal : frame.get localIndex = before.val) (pre : P before) :
    ∃ after : TypedValue root,
      (frame.wr localIndex path (rhs before).val).get localIndex = after.val ∧
      RefinementPlaces.Post (valueLens path valid) rhs P after ∧
      (∀ resource, after.val.cnt resource + (before.val.at path).cnt resource =
        before.val.cnt resource + (rhs before).val.cnt resource) := by
  refine ⟨(valueLens path valid).2 before (rhs before),
    frame_write_matches_lens frame localIndex path valid before (rhs before) atLocal,
    typed_write_snapshot path valid rhs P before pre, ?_⟩
  intro resource
  exact exchange_resource_balance path valid before (rhs before) resource

def writeStack (stack : List Frame) (position localIndex : Nat) (path : Path) (value : Val) : List Frame :=
  stack.set position ((stack[position]?.getD default).wr localIndex path value)

theorem stack_write_matches_lens (stack : List Frame) (position localIndex : Nat) (path : Path)
    (valid : root.at path = some field) (before : TypedValue root) (incoming : TypedValue field)
    (atRoot : stGet stack position localIndex = before.val) :
    stGet (writeStack stack position localIndex path incoming.val) position localIndex =
      ((valueLens path valid).2 before incoming).val := by
  have initialized : VT ((stGet stack position localIndex).at path) field := by
    rw [atRoot]; exact vt_at before.property valid
  have inStack := stGet_lt initialized
  have inFrame := get_lt (by simpa only [stGet] using initialized)
  simp only [writeStack, stGet_set_wr stack position localIndex path incoming.val
    position localIndex inStack inFrame, and_self, ite_true]
  simp only [valueLens, atRoot]

-- Reuse the existing stack/borrow preservation theorem with its actual
-- overlap premise. The logical update does not waive exclusive-access rules.
theorem stack_write_keeps_borrows (program : Prog) (stack : List Frame)
    (position localIndex : Nat) (path : Path) (valid : root.at path = some field)
    (before : TypedValue root) (incoming : TypedValue field)
    (atRoot : stGet stack position localIndex = before.val) (well : StackOK program stack)
    (safe : ∀ i a location, slotAt stack i a = some location →
      location.pos = position → location.x = localIndex → Ovl location.path path →
        Pre location.path path) :
    StackOK program (writeStack stack position localIndex path incoming.val) := by
  have initialized : VT ((stGet stack position localIndex).at path) field := by
    rw [atRoot]; exact vt_at before.property valid
  exact ⟨write_stack well.frames initialized incoming.property safe,
    bs_congr (slotAt_set_wr stack position localIndex path incoming.val) well.sound⟩

theorem borrowed_alias_observes_write (stack : List Frame) (frame : Frame)
    (slot : Nat) (location : Loc) (suffix : Path)
    (bound : frame.slots[slot]? = some location)
    (valid : root.at (location.path ++ suffix) = some field)
    (before : TypedValue root) (incoming : TypedValue field)
    (atRoot : stGet stack location.pos location.x = before.val) :
    rd (writeStack stack location.pos location.x (location.path ++ suffix) incoming.val)
      frame ⟨.bor slot, suffix⟩ = incoming.val := by
  simp only [rd, bound]
  rw [stack_write_matches_lens stack location.pos location.x _ valid before incoming atRoot]
  exact at_set_same incoming.val (vt_valid before.property valid)

theorem stack_snapshot_and_borrow_soundness (program : Prog) (stack : List Frame)
    (position localIndex : Nat) (path : Path) (valid : root.at path = some field)
    (before : TypedValue root) (rhs : TypedValue root → TypedValue field)
    (P : TypedValue root → Prop) (pre : P before)
    (atRoot : stGet stack position localIndex = before.val) (well : StackOK program stack)
    (safe : ∀ i a location, slotAt stack i a = some location →
      location.pos = position → location.x = localIndex → Ovl location.path path →
        Pre location.path path) :
    ∃ after : TypedValue root,
      stGet (writeStack stack position localIndex path (rhs before).val) position localIndex = after.val ∧
      RefinementPlaces.Post (valueLens path valid) rhs P after ∧
      StackOK program (writeStack stack position localIndex path (rhs before).val) ∧
      (∀ resource, after.val.cnt resource + (before.val.at path).cnt resource =
        before.val.cnt resource + (rhs before).val.cnt resource) := by
  exact ⟨(valueLens path valid).2 before (rhs before),
    stack_write_matches_lens stack position localIndex path valid before (rhs before) atRoot,
    typed_write_snapshot path valid rhs P before pre,
    stack_write_keeps_borrows program stack position localIndex path valid before (rhs before) atRoot well safe,
    exchange_resource_balance path valid before (rhs before)⟩

theorem linear_assignment_rejected (context after : Pcg) (localIndex : Nat)
    (live : context.own[localIndex]? = some (.full .hdl)) :
    ¬ TyAsg context ⟨.own localIndex, []⟩ .hdl after := by
  intro assigned
  cases assigned with
  | own lookup path _ discard =>
      rw [live] at lookup
      cases lookup
      simp only [Sh.at_nil, Option.some.injEq] at path
      subst path
      contradiction

def twoHandles : TypedValue (.pair .hdl .hdl) := ⟨.pair (.hdl 0) (.hdl 1), ⟨trivial, trivial⟩⟩

theorem swap_two_linear_handles :
    (swapValues [false] [true] rfl rfl twoHandles).val = .pair (.hdl 1) (.hdl 0) ∧
      ∀ resource, (swapValues [false] [true] rfl rfl twoHandles).val.cnt resource =
        twoHandles.val.cnt resource :=
  ⟨rfl, swap_preserves_every_identity [false] [true] rfl rfl (by simp [Ovl, Pre]) twoHandles⟩

theorem overwriting_linear_payload_loses_identity :
    (Val.hdl 0).cnt 0 = 1 ∧ ((Val.hdl 0).set [] (.hdl 1)).cnt 0 = 0 := by decide

-- `ValidP` permits expansion of undef for output initialization. That alone
-- does not justify using a total lens: writing back its read changes shape.
theorem uninitialized_path_is_not_a_lawful_lens :
    ValidP .undef [false] ∧
      Val.undef.set [false] (Val.undef.at [false]) ≠ Val.undef := by
  constructor
  · trivial
  · decide

/-! Value-tree representation in `StrongUpdate.Graph.Store`, deriving node
    initializations (`initP`, `initQ`) from root representation and preserving
    them across heap-published swaps. -/

def pathIndices (p : Path) : List Nat :=
  p.map fun second => if second then 1 else 0

-- Reading a field of a fully initialized local uses the same path as
-- selecting a component of its product type.
private theorem read_full_path (root : Ty) (p : Path) :
    ((Sh.full root).at p).bind Sh.full? = root.at p := by
  induction p generalizing root with
  | nil => simp [Sh.at, Sh.full?]
  | cons head tail ih =>
    cases head <;> cases root <;> simp [Sh.at, Ty.at, ih]

theorem read_full_local {G : Pcg} {slot : Nat} {root : Ty}
    (full : G.own[slot]? = some (.full root)) (path : Path) :
    G.read ⟨.own slot, path⟩ = root.at path := by
  rw [← read_full_path]
  simp only [Pcg.read, full]
  cases (Sh.full root).at path <;> rfl

/-- Recover the common field type and separation from the typing derivation
of the source swap, without assuming either path is valid. -/
theorem typed_swap_paths {program : Prog} {G G' : Pcg} {slot : Nat}
    {p q : Path} {root : Ty}
    (full : G.own[slot]? = some (.full root))
    (typed : TyS program G (.swap ⟨.own slot, p⟩ ⟨.own slot, q⟩) G') :
    ∃ field, root.at p = some field ∧ root.at q = some field ∧ ¬ Ovl p q := by
  cases typed with
  | swap _ left right apart =>
    rw [read_full_local full] at left right
    exact ⟨_, left, right, apart.resolve_left (fun ne => ne rfl)⟩

/-- A heap graph `h` represents a typed value tree `v` rooted at `addr` when
    every node along the product tree stores `represent` of its subvalue and
    each pair's fields `0` and `1` point to the representations of its children. -/
def RepresentsVal (represent : Val → StrongUpdate.Graph.Node)
    (h : StrongUpdate.Graph.Store) : Nat → Val → Prop
  | addr, .pair a b =>
    ∃ leftAddr rightAddr,
      h addr = some (represent (.pair a b)) ∧
      (represent (.pair a b)).field 0 = some leftAddr ∧
      (represent (.pair a b)).field 1 = some rightAddr ∧
      RepresentsVal represent h leftAddr a ∧
      RepresentsVal represent h rightAddr b
  | addr, v => h addr = some (represent v)

theorem represents_root {represent : Val → StrongUpdate.Graph.Node}
    {h : StrongUpdate.Graph.Store} {addr : Nat} {v : Val}
    (rep : RepresentsVal represent h addr v) :
    h addr = some (represent v) := by
  cases v with
  | pair a b =>
    obtain ⟨_, _, atRoot, _, _, _, _⟩ := rep
    exact atRoot
  | nat _ | buf | hdl _ | undef => exact rep

theorem represents_at {represent : Val → StrongUpdate.Graph.Node}
    {h : StrongUpdate.Graph.Store} {root field : Ty} {v : Val} {p : Path}
    {rootAddr addr : Nat}
    (rep : RepresentsVal represent h rootAddr v)
    (typed : VT v root) (valid : root.at p = some field)
    (walk : StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices p) addr) :
    RepresentsVal represent h addr (v.at p) ∧ h addr = some (represent (v.at p)) := by
  induction p generalizing root v rootAddr with
  | nil =>
    cases walk
    simpa [Val.at] using And.intro rep (represents_root rep)
  | cons head tail ih =>
    cases head <;> cases root <;> simp [Ty.at] at valid <;>
      cases v <;> simp [VT] at typed
    · obtain ⟨leftAddr, _, atRoot, leftEdge, _, repLeft, _⟩ := rep
      cases walk with
      | step hNode hEdge restWalk =>
        rw [atRoot] at hNode
        cases hNode
        simp only [Bool.false_eq_true, ↓reduceIte] at hEdge
        rw [leftEdge] at hEdge
        cases hEdge
        simpa [Val.at] using ih repLeft typed.1 valid restWalk
    · obtain ⟨_, rightAddr, atRoot, _, rightEdge, _, repRight⟩ := rep
      cases walk with
      | step hNode hEdge restWalk =>
        rw [atRoot] at hNode
        cases hNode
        simp only [↓reduceIte] at hEdge
        rw [rightEdge] at hEdge
        cases hEdge
        simpa [Val.at] using ih repRight typed.2 valid restWalk

theorem represents_walk_exists {represent : Val → StrongUpdate.Graph.Node}
    {h : StrongUpdate.Graph.Store} {root field : Ty} {v : Val} {p : Path}
    {rootAddr : Nat}
    (rep : RepresentsVal represent h rootAddr v)
    (typed : VT v root) (valid : root.at p = some field) :
    ∃ addr, StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices p) addr ∧
      RepresentsVal represent h addr (v.at p) ∧ h addr = some (represent (v.at p)) := by
  induction p generalizing root v rootAddr with
  | nil =>
    exact ⟨rootAddr, .refl, by simpa [Val.at] using rep, by simpa [Val.at] using represents_root rep⟩
  | cons head tail ih =>
    cases head <;> cases root <;> simp [Ty.at] at valid <;>
      cases v <;> simp [VT] at typed
    · obtain ⟨leftAddr, _, atRoot, leftEdge, _, repLeft, _⟩ := rep
      obtain ⟨addr, restWalk, repSub, atSub⟩ := ih repLeft typed.1 valid
      exact ⟨addr, .step atRoot leftEdge restWalk, repSub, atSub⟩
    · obtain ⟨_, rightAddr, atRoot, _, rightEdge, _, repRight⟩ := rep
      obtain ⟨addr, restWalk, repSub, atSub⟩ := ih repRight typed.2 valid
      exact ⟨addr, .step atRoot rightEdge restWalk, repSub, atSub⟩

theorem represents_swap_preserved {represent : Val → StrongUpdate.Graph.Node}
    {h : StrongUpdate.Graph.Store} {root field : Ty}
    (p q : Path) (validP : root.at p = some field) (validQ : root.at q = some field)
    (disjoint : ¬ Ovl p q) (before : TypedValue root)
    {rootAddr i j : Nat} (rep : RepresentsVal represent h rootAddr before.val)
    (walkP : StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices p) i)
    (walkQ : StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices q) j)
    (distinct : i ≠ j) :
    let after := StrongUpdate.Graph.publish h
      [⟨i, some (represent (before.val.at q))⟩, ⟨j, some (represent (before.val.at p))⟩]
    let swapped := swapValues p q validP validQ before
    after i = some (represent (swapped.val.at p)) ∧
    after j = some (represent (swapped.val.at q)) ∧
    (∀ k, k ≠ i → k ≠ j → after k = h k) := by
  have _ := represents_at rep before.property validP walkP
  have _ := represents_at rep before.property validQ walkQ
  have pair := (paired_lens_lawful p q validP validQ disjoint).1 before
    ((valueLens q validQ).1 before, (valueLens p validP).1 before)
  have fst : (swapValues p q validP validQ before).val.at p = before.val.at q :=
    congrArg (fun x => x.1.val) pair
  have snd : (swapValues p q validP validQ before).val.at q = before.val.at p :=
    congrArg (fun x => x.2.val) pair
  refine ⟨?_, ?_, ?_⟩
  · simp [StrongUpdate.Graph.publish, fst]
  · simp [StrongUpdate.Graph.publish, distinct, snd]
  · intro k neI neJ
    simp [StrongUpdate.Graph.publish, neI.symm, neJ.symm]

/-- Dependent exchange combines path accuracy, value representation agreement
at both swapped locations, and frame preservation outside those two locations. -/
theorem dependent_exchange_accurate_and_represented
    {represent : Val → StrongUpdate.Graph.Node}
    {h : StrongUpdate.Graph.Store} {root field : Ty}
    (p q : Path) (validP : root.at p = some field) (validQ : root.at q = some field)
    (disjoint : ¬ Ovl p q) (before : TypedValue root)
    {rootAddr : Nat} (rep : RepresentsVal represent h rootAddr before.val) :
    ∃ i j,
      StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices p) i ∧
      StrongUpdate.Graph.StoreWalk h rootAddr (pathIndices q) j ∧
      (i ≠ j →
        let after := StrongUpdate.Graph.publish h
          [⟨i, some (represent (before.val.at q))⟩, ⟨j, some (represent (before.val.at p))⟩]
        let swapped := swapValues p q validP validQ before
        after i = some (represent (swapped.val.at p)) ∧
        after j = some (represent (swapped.val.at q)) ∧
        (∀ k, k ≠ i → k ≠ j → after k = h k)) := by
  obtain ⟨i, walkP, _, _⟩ := represents_walk_exists rep before.property validP
  obtain ⟨j, walkQ, _, _⟩ := represents_walk_exists rep before.property validQ
  exact ⟨i, j, walkP, walkQ, fun ne =>
    represents_swap_preserved p q validP validQ disjoint before rep walkP walkQ ne⟩

section
open StrongUpdate.Graph (OwnedTree StoreWalk TreeWalk owned_tree_walk_live owned_tree_walk_unique)
variable {Slot : Type} {h after : StrongUpdate.Graph.Store} {s : Slot} {base i j : Nat}

/-- Swapping two cells moves their outgoing edges with them. The local
roots and the incoming edges at the two addresses stay in place. -/
private theorem exchange_tree (tree : OwnedTree Slot h)
    (li : (∃ n, h i = some n) ∧ tree.parent i ≠ none)
    (lj : (∃ n, h j = some n) ∧ tree.parent j ≠ none)
    (left : after i = h j) (right : after j = h i)
    (other : ∀ k, k ≠ i → k ≠ j → after k = h k) :
    ∃ next : OwnedTree Slot after, next.root = tree.root := by
  let f (k : Nat) := if k = i then j else if k = j then i else k
  have twice (k) : f (f k) = k := by
    by_cases eq : i = j
    · subst j
      by_cases a : k = i <;> simp [f, a]
    by_cases a : k = i
    · simp [f, a, Ne.symm eq]
    by_cases b : k = j <;> simp [f, a, b, Ne.symm eq]
  have cells (k) : after k = h (f k) := by
    unfold f
    split
    · subst k; exact left
    split
    · subst k; exact right
    exact other k (by assumption) (by assumption)
  have live (k) (ok : ∃ n, h k = some n) : ∃ n, after k = some n := by
    rw [cells]
    unfold f
    split
    · exact lj.1
    split
    · exact li.1
    exact ok
  let move : Sum Slot (Nat × Nat) → Sum Slot (Nat × Nat)
    | .inl name => .inl name
    | .inr (addr, key) => .inr (f addr, key)
  let parent := fun k => (tree.parent k).map move
  refine ⟨⟨tree.root, parent, ?_, ?_⟩, rfl⟩
  · intro name k root
    have entry := tree.root_live name k root
    exact ⟨live k entry.1, by simp [parent, entry.2, move]⟩
  · intro k node key child owned hit edge
    have src : tree.parent (f k) ≠ none := by
      unfold f
      split
      · exact lj.2
      split
      · exact li.2
      exact fun eq => owned (by simp [parent, eq])
    obtain ⟨childLive, owner⟩ := tree.field_owned _ _ _ _ src ((cells k).symm.trans hit) edge
    exact ⟨live child childLive, by simp [parent, owner, move, twice]⟩

private theorem extend_walk {root : Slot → Option Nat} {p q : List Nat}
    (start : TreeWalk root h s p base) (steps : StoreWalk h base q i) :
    TreeWalk root h s (p ++ q) i := by
  induction steps generalizing p with
  | refl => simpa using start
  | step hit edge _ ih => simpa using ih (.field start hit edge)

private theorem preserve_walk {p : List Nat} (walk : StoreWalk h base p i)
    (kept : ∀ front k tail addr, p = front ++ k :: tail →
      StoreWalk h base front addr → after addr = h addr) :
    StoreWalk after base p i := by
  induction walk with
  | refl => exact .refl
  | @step a b target key n rest hit edge _ ih =>
    refine .step ((kept [] key rest a rfl .refl).trans hit) edge (ih ?_)
    intro front k tail addr eq shorter
    exact kept (key :: front) k tail addr (by simp [eq]) (.step hit edge shorter)

private theorem disjoint_walk (tree : OwnedTree Slot h) (root : tree.root s = some base)
    {p q : List Nat} (l : StoreWalk h base p i) (r : StoreWalk h base q j)
    (apart : ¬ q <+: p) (other : ∀ k, k ≠ i → k ≠ j → after k = h k) :
    StoreWalk after base p i := by
  apply preserve_walk l
  intro front k tail addr pieces start
  have fromRoot := extend_walk (.root root) start
  apply other
  · intro eq
    subst addr
    have same := (owned_tree_walk_unique tree fromRoot (extend_walk (.root root) l)).2
    simp only [List.nil_append] at same
    rw [← same] at pieces
    have longer := congrArg List.length pieces
    simp at longer
  · intro eq
    subst addr
    have same := (owned_tree_walk_unique tree fromRoot (extend_walk (.root root) r)).2
    simp only [List.nil_append] at same
    exact apart ⟨k :: tail, same ▸ pieces.symm⟩

private theorem index_prefix (p q : Path) : pathIndices p <+: pathIndices q ↔ Pre p q := by
  induction p generalizing q with
  | nil => simp [Pre, pathIndices]
  | cons x p ih =>
    cases q with
    | nil => simp [Pre, pathIndices]
    | cons y q =>
      cases x <;> cases y <;> simp [Pre, pathIndices] at ih ⊢ <;> exact ih q

/-- After exchanging non-overlapping projections, all roots remain usable.
Both paths resolve to the same addresses. Their endpoint *values* change. -/
theorem exchange_paths (tree : OwnedTree Slot h) (root : tree.root s = some base)
    {p q : Path} (l : StoreWalk h base (pathIndices p) i)
    (r : StoreWalk h base (pathIndices q) j) (apart : ¬ Ovl p q)
    (left : after i = h j) (right : after j = h i)
    (other : ∀ k, k ≠ i → k ≠ j → after k = h k) :
    ∃ next : OwnedTree Slot after, next.root = tree.root ∧
      StoreWalk after base (pathIndices p) i ∧ StoreWalk after base (pathIndices q) j := by
  have li := owned_tree_walk_live tree (extend_walk (.root root) l)
  have lj := owned_tree_walk_live tree (extend_walk (.root root) r)
  obtain ⟨next, same⟩ := exchange_tree tree li lj left right other
  refine ⟨next, same, disjoint_walk tree root l r ?_ other,
    disjoint_walk tree root r l ?_ (fun k a b => other k b a)⟩
  · exact fun pre => apart (.inr ((index_prefix q p).mp pre))
  · exact fun pre => apart (.inl ((index_prefix p q).mp pre))

/-- At a pair, reads follow the two field edges. At a leaf the node
must hold the value selected by the source path. A product can move
without materializing fresh copies of all its ancestors. -/
def LeafView (represent : Val → StrongUpdate.Graph.Node) (heap : StrongUpdate.Graph.Store)
    (addr : Nat) (value : TypedValue root) : Prop :=
  ∀ path leaf, root.at path = some leaf → (∀ bit rest, leaf.at (bit :: rest) = none) →
    ∃ target, StoreWalk heap addr (pathIndices path) target ∧
      heap target = some (represent (value.val.at path))

theorem represented_leaves {represent : Val → StrongUpdate.Graph.Node} {v : TypedValue root}
    (rep : RepresentsVal represent h base v.val) : LeafView represent h base v := by
  intro path leaf valid _
  obtain ⟨addr, walk, _, read⟩ := represents_walk_exists rep v.property valid
  exact ⟨addr, walk, read⟩

private theorem walk_append {p q : List Nat} (first : StoreWalk h base p i)
    (last : StoreWalk h i q j) : StoreWalk h base (p ++ q) j := by
  induction first with
  | refl => exact last
  | step hit edge _ ih => exact .step hit edge (ih last)

private theorem walk_suffix {p q : List Nat} (start : StoreWalk h base p i)
    (full : StoreWalk h base (p ++ q) j) : StoreWalk h i q j := by
  induction start with
  | refl => exact full
  | step hit edge _ ih =>
    cases full with
    | step other arc tail =>
      rw [hit] at other
      cases other
      rw [edge] at arc
      cases arc
      exact ih tail

-- A proper descendant of the source cannot be either exchanged node.
-- The first edge travels with the node. The suffix stays in place.
private theorem moved_read (tree : OwnedTree Slot h) (owner : tree.root s = some base)
    {p q rest : List Nat} {k : Nat}
    (src : StoreWalk h base p i) (dst : StoreWalk h base q j)
    (apart : ¬ p <+: q) (placed : StoreWalk after base q j)
    (moved : after j = h i) (frame : ∀ a, a ≠ i → a ≠ j → after a = h a)
    (read : StoreWalk h base (p ++ rest) k) :
    ∃ a, StoreWalk after base (q ++ rest) a ∧ after a = h k := by
  cases walk_suffix src read with
  | refl => exact ⟨j, by simpa using placed, moved⟩
  | @step _ child target key node tail hit edge down =>
    have kept {a suffix} (part : StoreWalk h child suffix a) : after a = h a := by
      have path := extend_walk (extend_walk (.root owner) src) (.step hit edge part)
      apply frame
      · intro eq
        subst a
        have loop := (owned_tree_walk_unique tree path (extend_walk (.root owner) src)).2
        have lengths := congrArg List.length loop
        simp at lengths
      · intro eq
        subst a
        have joined := (owned_tree_walk_unique tree path (extend_walk (.root owner) dst)).2
        simp only [List.nil_append] at joined
        exact apart ⟨key :: suffix, joined⟩
    exact ⟨_, walk_append placed (.step (moved.trans hit) edge
      (preserve_walk down (fun _ _ _ _ _ shorter => kept shorter))), kept down⟩

private theorem outside_leaf {path p : Path} {leaf : Ty}
    (atLeaf : root.at path = some leaf) (terminal : ∀ bit rest, leaf.at (bit :: rest) = none)
    (valid : root.at p = some field) (outside : ¬ Pre p path) : ¬ Ovl p path := by
  rintro (inside | parent)
  · exact outside inside
  obtain ⟨rest, rfl⟩ := pre_exists parent
  cases rest with
  | nil => exact outside (by simpa using pre_refl path)
  | cons b tail => simp [ty_at_append, atLeaf, terminal] at valid

/-- Every typed leaf still resolves after exchanging two disjoint fields.
For a product field this includes all of its descendants, even when the
two fields occur at different depths. -/
theorem exchange_leaves (tree : OwnedTree Slot h) (owner : tree.root s = some base)
    {p q : Path} (validP : root.at p = some field) (validQ : root.at q = some field)
    (apart : ¬ Ovl p q) (before : TypedValue root)
    {represent : Val → StrongUpdate.Graph.Node}
    (view : LeafView represent h base before)
    (l : StoreWalk h base (pathIndices p) i) (r : StoreWalk h base (pathIndices q) j)
    (left : after i = h j) (right : after j = h i)
    (other : ∀ k, k ≠ i → k ≠ j → after k = h k) :
    LeafView represent after base (swapValues p q validP validQ before) := by
  obtain ⟨_, _, lp, rq⟩ := exchange_paths tree owner l r apart left right other
  have pair := (paired_lens_lawful p q validP validQ apart).1 before
    ((valueLens q validQ).1 before, (valueLens p validP).1 before)
  let swapped := swapValues p q validP validQ before
  have fst : swapped.val.at p = before.val.at q := congrArg (fun z => z.1.val) pair
  have snd : swapped.val.at q = before.val.at p := congrArg (fun z => z.2.val) pair
  intro path leaf valid terminal
  change ∃ k, StoreWalk after base (pathIndices path) k ∧
    after k = some (represent (swapped.val.at path))
  by_cases underP : Pre p path
  · obtain ⟨rest, rfl⟩ := pre_exists underP
    have atQ : root.at (q ++ rest) = some leaf := by
      simpa [ty_at_append, validP, validQ] using valid
    obtain ⟨k, walk, old⟩ := view _ _ atQ terminal
    have disjoint : ¬ pathIndices q <+: pathIndices p :=
      fun pre => apart (.inr ((index_prefix q p).mp pre))
    rw [at_append, fst, ← at_append]
    simp only [pathIndices, List.map_append] at walk ⊢
    obtain ⟨a, steps, moved⟩ := moved_read tree owner r l disjoint lp left
      (fun k a b => other k b a) walk
    exact ⟨a, steps, moved.trans old⟩
  by_cases underQ : Pre q path
  · obtain ⟨rest, rfl⟩ := pre_exists underQ
    have atP : root.at (p ++ rest) = some leaf := by
      simpa [ty_at_append, validP, validQ] using valid
    obtain ⟨k, walk, old⟩ := view _ _ atP terminal
    have disjoint : ¬ pathIndices p <+: pathIndices q :=
      fun pre => apart (.inl ((index_prefix p q).mp pre))
    rw [at_append, snd, ← at_append]
    simp only [pathIndices, List.map_append] at walk ⊢
    obtain ⟨a, steps, moved⟩ := moved_read tree owner l r disjoint rq right other walk
    exact ⟨a, steps, moved.trans old⟩
  have outsideP := outside_leaf valid terminal validP underP
  have outsideQ := outside_leaf valid terminal validQ underQ
  obtain ⟨k, walk, old⟩ := view _ _ valid terminal
  have kept {front : List Nat} {a : Nat} (pre : front <+: pathIndices path)
      (here : StoreWalk h base front a) : after a = h a := by
    have ne {u : Path} {b : Nat} (different : ¬ Pre u path)
        (there : StoreWalk h base (pathIndices u) b) : a ≠ b := by
      intro eq
      subst b
      have same := (owned_tree_walk_unique tree (extend_walk (.root owner) here)
        (extend_walk (.root owner) there)).2
      simp only [List.nil_append] at same
      exact different ((index_prefix u path).mp (same ▸ pre))
    exact other a (ne underP l) (ne underQ r)
  refine ⟨k, preserve_walk walk ?_, ?_⟩
  · intro front key tail a parts here
    exact kept ⟨key :: tail, parts.symm⟩ here
  · rw [kept (List.prefix_refl _) walk, old]
    change _ = some (represent (((before.val.set p (before.val.at q)).set q
      (before.val.at p)).at path))
    rw [at_set_disj _ _ outsideQ, at_set_disj _ _ outsideP]

end

end Vesper.TypedPlaceRefinements

#print axioms Vesper.TypedPlaceRefinements.set_get_initialized
#print axioms Vesper.TypedPlaceRefinements.set_set_initialized
#print axioms Vesper.TypedPlaceRefinements.value_lens_lawful
#print axioms Vesper.TypedPlaceRefinements.typed_write_snapshot
#print axioms Vesper.TypedPlaceRefinements.typed_snapshot_exact
#print axioms Vesper.TypedPlaceRefinements.exchange_resource_balance
#print axioms Vesper.TypedPlaceRefinements.exchange_preserves_unique_ownership
#print axioms Vesper.TypedPlaceRefinements.disjoint_projection_preserved
#print axioms Vesper.TypedPlaceRefinements.frame_write_matches_lens
#print axioms Vesper.TypedPlaceRefinements.frame_write_refinement_and_resources
#print axioms Vesper.TypedPlaceRefinements.overwriting_linear_payload_loses_identity
#print axioms Vesper.TypedPlaceRefinements.uninitialized_path_is_not_a_lawful_lens

#print axioms Vesper.TypedPlaceRefinements.stack_write_matches_lens
#print axioms Vesper.TypedPlaceRefinements.stack_write_keeps_borrows
#print axioms Vesper.TypedPlaceRefinements.borrowed_alias_observes_write
#print axioms Vesper.TypedPlaceRefinements.stack_snapshot_and_borrow_soundness
#print axioms Vesper.TypedPlaceRefinements.linear_assignment_rejected
#print axioms Vesper.TypedPlaceRefinements.disjoint_sets_commute
#print axioms Vesper.TypedPlaceRefinements.value_lenses_disjoint
#print axioms Vesper.TypedPlaceRefinements.paired_lens_lawful
#print axioms Vesper.TypedPlaceRefinements.swap_snapshot
#print axioms Vesper.TypedPlaceRefinements.swap_preserves_every_identity
#print axioms Vesper.TypedPlaceRefinements.swap_preserves_freshness
#print axioms Vesper.TypedPlaceRefinements.swap_refinement_and_ownership
#print axioms Vesper.TypedPlaceRefinements.frame_swap_matches_lens
#print axioms Vesper.TypedPlaceRefinements.own_swap_operational_step
#print axioms Vesper.TypedPlaceRefinements.swap_two_linear_handles
#print axioms Vesper.TypedPlaceRefinements.typed_swap_paths
#print axioms Vesper.TypedPlaceRefinements.exchange_paths
#print axioms Vesper.TypedPlaceRefinements.represents_root
#print axioms Vesper.TypedPlaceRefinements.represents_at
#print axioms Vesper.TypedPlaceRefinements.represents_walk_exists
#print axioms Vesper.TypedPlaceRefinements.represents_swap_preserved
#print axioms Vesper.TypedPlaceRefinements.dependent_exchange_accurate_and_represented
#print axioms Vesper.TypedPlaceRefinements.represented_leaves
#print axioms Vesper.TypedPlaceRefinements.exchange_leaves
#print axioms Vesper.TypedPlaceRefinements.read_full_local
