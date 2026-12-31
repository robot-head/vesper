namespace Vesper.ModalCorrespondence
open TableEquations

abbrev SliceExpr := ReadExpr
abbrev SliceNumber := UInt32 → Option UInt64
abbrev SliceRange := ExprNode → Option ExprNode
abbrev SliceResume := Option UInt64 → UInt32 → Option UInt64 →
  SliceExpr → SliceNumber → SliceRange → SliceLocation

/-- The concrete chain followed by the cursor, including its first non-slice base. -/
inductive ParentPath (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange) :
    UInt32 → List (Option UInt64) → UInt32 → Prop where
  | stop {i} : rangeOf (read i) = none → ParentPath read num rangeOf i [] i
  | step {i bounds bases root} : rangeOf (read i) = some bounds →
      ParentPath read num rangeOf (read i).a bases root →
      ParentPath read num rangeOf i (num bounds.b :: bases) root

-- Unroll one test, addition and back edge, leaving every later block
-- unconstrained. The proof below works for any continuation at the cut.
def parentSteps : Nat → SliceResume → SliceResume
  | 0, k => k
  | n + 1, k =>
    «open_$block_slice_location_1»
      («open_$block_slice_location_4» («open_$block_slice_location_3» (parentSteps n k)))
      «open_$block_slice_location_5»

def parentFuel (depth : Nat) : Nat := 3 * depth + 2

theorem path_steps (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    {i bases root} (path : ParentPath read num rangeOf i bases root)
    (hi lo : Option UInt64) (k : SliceResume) (extra : Nat) :
    let out := SliceLocation.mk root (parentChain lo bases) (parentChain hi bases)
    parentSteps (bases.length + 1 + extra) k hi i lo read num rangeOf = out ∧
    «$block_slice_location_1$fuel» (m := Option) (parentFuel bases.length + extra)
      hi i lo read num rangeOf = some out := by
  induction path generalizing hi lo with
  | stop done =>
    simp only [List.length_nil, parentFuel, Nat.mul_zero, Nat.add_comm 1 extra,
      Nat.add_comm 2 extra, Nat.add_succ, Nat.add_zero, parentChain]
    simp [parentSteps, «open_$block_slice_location_1», «open_$block_slice_location_5»,
      «$block_slice_location_1$fuel», «$block_slice_location_5$fuel», apply_expr_at, apply_slice_range, Id.run, pure, done]
  | @step i bounds bases root found rest ih =>
    have depth : parentFuel (bases.length + 1) + extra = parentFuel bases.length + extra + 3 := by
      unfold parentFuel
      omega
    simp only [List.length_cons, depth, show bases.length + 1 + 1 + extra =
        bases.length + 1 + extra + 1 by omega, parentChain]
    rw [parentSteps, «$block_slice_location_1$fuel»]
    simp only [«$block_apply_expr_at_0», «$block_apply_number_0», «$block_apply_slice_range_0»,
      «open_$block_slice_location_1», apply_expr_at, apply_slice_range, Id.run, pure,
      found, «open_$block_slice_location_4», «open_$block_slice_location_3»,
      «$block_slice_location_4$fuel», «$block_slice_location_3$fuel», apply_number]
    exact ih (parent_bound (num bounds.b) hi) (parent_bound (num bounds.b) lo)

def locationSteps (n : Nat) (k : SliceResume) :=
  «open_slice_location» («open_$block_slice_location_0» (parentSteps n k))

theorem path_location (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    {i bases root} (path : ParentPath read num rangeOf i bases root)
    (bounds : ExprNode) (k : SliceResume) (extra : Nat) :
    let out := SliceLocation.mk root (parentChain (num bounds.b) bases)
      (parentChain (num bounds.c) bases)
    locationSteps (bases.length + 1 + extra) k read num rangeOf i bounds = out ∧
    «slice_location$fuel» (m := Option) (parentFuel bases.length + extra + 2)
      read num rangeOf i bounds = some out := by
  exact path_steps read num rangeOf path (num bounds.c) (num bounds.b) k extra

theorem path_separation (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    {i j left right root} (l : ParentPath read num rangeOf i left root)
    (r : ParentPath read num rangeOf j right root) (p q : ExprNode)
    (k : SliceResume) (fuel : Nat) (x y : ReapCapture) (missing : UInt32)
    (same : x.owner = y.owner) (exclusive : x.exclusive = true ∨ y.exclusive = true)
    (accepted : let a := locationSteps (left.length + 1 + fuel) k read num rangeOf i p
                let b := locationSteps (right.length + 1 + fuel) k read num rangeOf j q
                reap_conflict x y missing (reap_ranges a.lo a.hi b.lo b.hi) = false)
    (xs ys : List UInt64) (lx : BasesAllow left xs) (ry : BasesAllow right ys)
    (a b c d lo hi first last byte : UInt64)
    (al : BoundAllows (num p.b) a) (ah : BoundAllows (num p.c) b)
    (bl : BoundAllows (num q.b) c) (bh : BoundAllows (num q.c) d)
    (sl : lo.toNat = a.toNat + (xs.map UInt64.toNat).sum)
    (sh : hi.toNat = b.toNat + (xs.map UInt64.toNat).sum)
    (tl : first.toNat = c.toNat + (ys.map UInt64.toNat).sum)
    (th : last.toNat = d.toNat + (ys.map UInt64.toNat).sum)
    (hit : lo ≤ byte ∧ byte < hi) : ¬ (first ≤ byte ∧ byte < last) := by
  simp only [(path_location _ _ _ l p k fuel).1, (path_location _ _ _ r q k fuel).1] at accepted
  exact nested_reap_disjoint x y missing _ _ _ _ _ _ _ _ same exclusive accepted lx ry
    a b c d lo hi first last byte al ah bl bh sl sh tl th hit

open ScopedMemory (Op SliceByte)

/-- A concrete occurrence of a slice at the checker and at the memory
request. Bounds and parent starts may be dynamic. Only the known parts
of the AST constrain the values supplied by evaluation. -/
def LocatedByte {w : Nat} (base stride : BitVec w)
    (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    (id : UInt32) (loc : SliceLocation) (op : Op) : Prop :=
  ∃ bounds parents root extra xs a b,
    rangeOf (read id) = some bounds ∧
    ParentPath read num rangeOf (read id).a parents root ∧
    «slice_location$fuel» (m := Option) (parentFuel parents.length + extra + 2)
      read num rangeOf (read id).a bounds = some loc ∧
    BasesAllow parents xs ∧ BoundAllows (num bounds.b) a ∧ BoundAllows (num bounds.c) b ∧
    SliceByte base stride xs a b op

variable {w : Nat} {base stride : BitVec w}
    {read : SliceExpr} {num : SliceNumber} {rangeOf : SliceRange}
    {i j : UInt32} {u v : SliceLocation} {x y : Op}

theorem located_bytes
    (l : LocatedByte base stride read num rangeOf i u x)
    (r : LocatedByte base stride read num rangeOf j v y)
    (clear : reap_ranges u.lo u.hi v.lo v.hi = false) :
    x.address ≠ y.address := by
  obtain ⟨p, ps, _, m, xs, a, b, _, left, lc, lx, al, ah, firstByte⟩ := l
  obtain ⟨q, qs, _, n, ys, c, d, _, right, rc, ry, bl, bh, secondByte⟩ := r
  rw [(path_location _ _ _ left p (fun _ _ _ _ _ _ => u) m).2] at lc
  rw [(path_location _ _ _ right q (fun _ _ _ _ _ _ => v) n).2] at rc
  rw [← Option.some.inj lc, ← Option.some.inj rc] at clear
  apply SliceByte.apart firstByte secondByte
  intro lo hi first last index sl sh tl th hit other
  have both := (reap_dynamic_bounds _ _ _ _).mpr
    ⟨lo, hi, first, last, index,
      chain_allows _ _ lx _ _ _ al sl, chain_allows _ _ lx _ _ _ ah sh,
      chain_allows _ _ ry _ _ _ bl tl, chain_allows _ _ ry _ _ _ bh th,
      hit.1, hit.2, other⟩
  exact Bool.false_ne_true (clear.symm.trans both)

abbrev SliceInterval := ExprNode → Option Interval

/-- A result of the generated partial program is stable for every sufficiently
large fuel bound. No particular machine cutoff is part of the statement. -/
def Settles {α : Type} (run : Nat → Option α) (result : α) : Prop :=
  ∃ need, ∀ n ≥ need, run n = some result

/-- Equal paths from distinct expression occurrences. Source spans and
expression indices may differ at every node. -/
inductive SharedBase (read : SliceExpr) (interval : SliceInterval) : UInt32 → UInt32 → Prop where
  | name {i j : UInt32} : interval (read i) = none →
      (read i).kind = exprNameTag → (read j).kind = exprNameTag →
      (read i).a = (read j).a → SharedBase read interval i j
  | field {i j : UInt32} : interval (read i) = none →
      (read i).kind = exprFieldTag → (read j).kind = exprFieldTag →
      (read i).b = (read j).b → SharedBase read interval (read i).a (read j).a →
      SharedBase read interval i j
  | slice {i j : UInt32} {bounds : Interval} : interval (read i) = some bounds → interval (read j) = some bounds →
      SharedBase read interval (read i).a (read j).a → SharedBase read interval i j

variable {interval : SliceInterval}

private def samePathFuel : Nat := 16

theorem shared_base (path : SharedBase read interval i j) (num : SliceNumber)
    (rangeOf : SliceRange) :
    Settles (fun n => «same$fuel» (m := Option) n read num rangeOf interval i j) true := by
  induction path with
  | name absent left right id =>
    refine ⟨samePathFuel, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + samePathFuel := ⟨n - samePathFuel, by omega⟩
    simp [samePathFuel, «same$fuel», «$block_same_0$fuel», apply_expr_at,
      apply_interval, absent, «$block_same_3$fuel», «$block_same_1$fuel», left, right,
      «$block_same_14$fuel», exprNameTag, «$block_same_17$fuel», id, «$block_same_19$fuel»,
      «$block_same_20$fuel», «$block_same_22$fuel», «$block_same_16$fuel»]
  | field absent left right id _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + samePathFuel, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + samePathFuel := ⟨n - samePathFuel, by omega⟩
    simp [samePathFuel, «same$fuel», «$block_same_0$fuel», apply_expr_at,
      apply_interval, absent, «$block_same_3$fuel», «$block_same_1$fuel», left, right,
      «$block_same_14$fuel», exprFieldTag, «$block_same_18$fuel», id, «$block_same_19$fuel»,
      «$block_same_21$fuel», «$block_same_23$fuel», «$block_same_25$fuel»]
    rw [«$block_same_26$fuel»]
    have stable (extra : Nat) := hk (m + extra) (by omega)
    simp [stable, «$block_same_28$fuel», «$block_same_22$fuel»,
      «$block_same_16$fuel»]
  | slice left right _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + samePathFuel, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + samePathFuel := ⟨n - samePathFuel, by omega⟩
    simp [samePathFuel, «same$fuel», «$block_same_0$fuel», apply_expr_at,
      apply_interval, left, right, «$block_same_2$fuel», «$block_same_5$fuel»,
      «$block_same_7$fuel», «$block_same_9$fuel»]
    rw [«$block_same_10$fuel»]
    have stable (extra : Nat) := hk (m + extra) (by omega)
    simp [stable, «$block_same_12$fuel»]

theorem located_scan (l : LocatedByte base stride read num rangeOf i u x) :
    ∃ bounds, rangeOf (read i) = some bounds ∧
      Settles (fun n => «slice_location$fuel» (m := Option) n read num rangeOf
        (read i).a bounds) u := by
  obtain ⟨bounds, ps, _, m, _, _, _, slice, path, lc, _⟩ := l
  have result := fun extra => (path_location _ _ _ path bounds (fun _ _ _ _ _ _ => u) extra).2
  rw [result m] at lc
  refine ⟨bounds, slice, parentFuel ps.length + 2, ?_⟩
  intro n hn
  obtain ⟨extra, rfl⟩ : ∃ extra, n = parentFuel ps.length + extra + 2 :=
    ⟨n - (parentFuel ps.length + 2), by omega⟩
  exact (result extra).trans lc

private def prefixFuel : Nat := 6

theorem prefix_ranges (l : LocatedByte base stride read num rangeOf i u x)
    (r : LocatedByte base stride read num rangeOf j v y)
    (path : SharedBase read interval u.base v.base) :
    Settles (fun n => «prefix$fuel» (m := Option) n read num rangeOf interval i j)
      (reap_ranges u.lo u.hi v.lo v.hi) := by
  obtain ⟨p, left, a, first⟩ := located_scan l
  obtain ⟨q, right, b, second⟩ := located_scan r
  obtain ⟨c, eq⟩ := shared_base path num rangeOf
  refine ⟨max (max a b) c + prefixFuel, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + prefixFuel := ⟨n - prefixFuel, by omega⟩
  have scanL (extra : Nat) := first (m + extra) (by omega)
  have scanR (extra : Nat) := second (m + extra) (by omega)
  have shared (extra : Nat) := eq (m + extra) (by omega)
  simp [prefixFuel, «prefix$fuel», «$block_prefix_0$fuel», apply_expr_at,
    apply_slice_range, left, right, «$block_prefix_2$fuel», «$block_prefix_5$fuel»,
    scanL, scanR, shared, «$block_prefix_7$fuel», «$block_prefix_9$fuel»]

private def reapPlaceFuel : Nat := 8

/-- Coverage of the forward test is sufficient even when the reverse
direction is short-circuited. Missing captures follow a separate rule. -/
theorem reap_bytes (current prior : ReapCapture) (missing : UInt32)
    (l : LocatedByte base stride read num rangeOf current.place u x)
    (r : LocatedByte base stride read num rangeOf prior.place v y)
    (owner : current.owner = prior.owner)
    (exclusive : current.exclusive = true ∨ prior.exclusive = true)
    (path : SharedBase read interval u.base v.base) (overlap : Bool)
    (tested : Settles (fun n => «reap_places$fuel» (m := Option) n read num rangeOf
      interval missing current.place prior.place) overlap)
    (accepted : reap_conflict current prior missing overlap = false) :
    x.address ≠ y.address := by
  obtain ⟨first, second, no⟩ := (reap_separation _ _ _ _ exclusive accepted).2 owner
  obtain ⟨a, prefixTest⟩ := prefix_ranges l r path
  obtain ⟨b, result⟩ := tested
  apply located_bytes l r
  cases hit : reap_ranges u.lo u.hi v.lo v.hi
  · rfl
  let m := max a b
  have forward (extra : Nat) := prefixTest (m + extra) (by unfold m; omega)
  have out := result (m + reapPlaceFuel) (by unfold m; omega)
  simp [reapPlaceFuel, «reap_places$fuel», «$block_reap_places_0$fuel», first, second,
    «$block_reap_places_2$fuel», «$block_reap_places_3$fuel», «$block_reap_places_5$fuel»,
    «$block_reap_places_6$fuel», forward, hit, «$block_reap_places_8$fuel»,
    «$block_reap_places_10$fuel», no] at out

/-- The driver evaluates the two directions with short-circuit disjunction. -/
def DirectResult (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    (interval : SliceInterval) (i j : UInt32) (out : Bool) : Prop :=
  Settles (fun n => do
    let forward ← «prefix$fuel» (m := Option) n read num rangeOf interval i j
    if forward then pure true else «prefix$fuel» n read num rangeOf interval j i) out

/-- A join can select any recorded origin of the result, even when the
chosen expression and the outstanding loan use distinct AST nodes. -/
theorem branch_bytes (arms : Array ViewOrigin) (direct : UInt32 → Bool)
    (source : UInt32) (fits : arms.size < UInt64.size)
    (accepted : branchOverlap arms direct source = false)
    (arm : Fin arms.size) (chosen : arms[arm].result = source)
    (l : LocatedByte base stride read num rangeOf i u x)
    (r : LocatedByte base stride read num rangeOf arms[arm].place v y)
    (path : SharedBase read interval u.base v.base)
    (tested : DirectResult read num rangeOf interval i arms[arm].place (direct arms[arm].place)) :
    x.address ≠ y.address := by
  have no := ((escrow_branch_exact arms direct source fits).mp accepted).2 arm chosen
  obtain ⟨a, prefixTest⟩ := prefix_ranges l r path
  obtain ⟨b, result⟩ := tested
  apply located_bytes l r
  cases hit : reap_ranges u.lo u.hi v.lo v.hi
  · rfl
  have out := result (max a b) (by omega)
  have forward := prefixTest (max a b) (by omega)
  dsimp only at out forward
  rw [forward, hit, no] at out
  exact Option.some.inj out

/-- A name, field or fixed slice under the run of dynamic parent slices.
The same key can be read from different occurrences in the expression
arena. No equality of their node numbers or source spans is required. -/
inductive SliceStem where
  | name (id : UInt32)
  | field (parent : SliceStem) (id : UInt32)
  | slice (parent : SliceStem) (bounds : Interval)

inductive ReadsStem (read : SliceExpr) (interval : SliceInterval) :
    UInt32 → SliceStem → Prop where
  | name {i id} : interval (read i) = none → (read i).kind = exprNameTag →
      (read i).a = id → ReadsStem read interval i (.name id)
  | field {i parent id} : interval (read i) = none → (read i).kind = exprFieldTag →
      (read i).b = id → ReadsStem read interval (read i).a parent →
      ReadsStem read interval i (.field parent id)
  | slice {i parent bounds} : interval (read i) = some bounds →
      ReadsStem read interval (read i).a parent → ReadsStem read interval i (.slice parent bounds)

theorem common_stem {stem : SliceStem}
    (left : ReadsStem read interval i stem) (right : ReadsStem read interval j stem) :
    SharedBase read interval i j := by
  induction left generalizing j with
  | name noneLeft kind key =>
    cases right with
    | name _ kind' key' => exact .name noneLeft kind kind' (key.trans key'.symm)
  | field noneLeft kind key _ ih =>
    cases right with
    | field _ kind' key' parent => exact .field noneLeft kind kind' (key.trans key'.symm) (ih parent)
  | slice bounds _ ih =>
    cases right with
    | slice bounds' parent => exact .slice bounds bounds' (ih parent)

variable {arms : Array ViewOrigin} {stem : SliceStem}

/-- The request can use any recorded origin of a worker's binding. Its
bounds and parent offsets are those supplied by the backend's SliceByte
witness. Only statically known endpoints must match a number in the AST. -/
def OriginAccess (base stride : BitVec w) (read : SliceExpr) (num : SliceNumber)
    (rangeOf : SliceRange) (interval : SliceInterval) (arms : Array ViewOrigin)
    (stem : SliceStem) (source : UInt32) (mutable : Bool) (op : Op) : Prop :=
  (op.writes = true → mutable = true) ∧
  ∃ (arm : Fin arms.size), arms[arm].result = source ∧
    ∃ bounds parents root offsets first last,
      rangeOf (read arms[arm].place) = some bounds ∧
      ParentPath read num rangeOf (read arms[arm].place).a parents root ∧
      ReadsStem read interval root stem ∧ BasesAllow parents offsets ∧
      BoundAllows (num bounds.b) first ∧ BoundAllows (num bounds.c) last ∧
      SliceByte base stride offsets first last op

theorem origin_location {source : UInt32} {mutable : Bool}
    (access : OriginAccess base stride read num rangeOf interval arms stem source mutable x) :
    x.address < 2 ^ w ∧ ∃ arm : Fin arms.size, arms[arm].result = source ∧
      ∃ loc, LocatedByte base stride read num rangeOf arms[arm].place loc x ∧
        ReadsStem read interval loc.base stem := by
  obtain ⟨_, arm, result, bounds, parents, root, offsets, first, last,
    atNode, path, named, starts, lo, hi, byte⟩ := access
  have fits : x.address < 2 ^ w := by
    obtain ⟨_, _, _, _, _, index, offset, _, _, _, address⟩ := byte
    rw [address]
    exact BitVec.isLt _
  let loc : SliceLocation := ⟨root, parentChain (num bounds.b) parents,
    parentChain (num bounds.c) parents⟩
  have hit := (path_location _ _ _ path bounds (fun _ _ _ _ _ _ => loc) 0).2
  exact ⟨fits, arm, result, loc,
    ⟨bounds, parents, root, 0, offsets, first, last, atNode, path, hit, starts, lo, hi, byte⟩,
    named⟩

/-- For each possible left origin the checker must test the entire right
join. The supplied direct decisions are results of the extracted two-way
prefix comparison. Two readers need no such test. -/
def CheckedOrigins (read : SliceExpr) (num : SliceNumber) (rangeOf : SliceRange)
    (interval : SliceInterval) (arms : Array ViewOrigin) (left right : UInt32) : Prop :=
  ∀ a : Fin arms.size, arms[a].result = left →
    ∃ direct, branchOverlap arms direct right = false ∧
      ∀ b : Fin arms.size, arms[b].result = right →
        DirectResult read num rangeOf interval arms[a].place arms[b].place (direct arms[b].place)

theorem joined_independent {left right : UInt32} {writeL writeR : Bool}
    (fits : arms.size < UInt64.size)
    (checked : writeL = true ∨ writeR = true →
      CheckedOrigins read num rangeOf interval arms left right)
    (l : OriginAccess base stride read num rangeOf interval arms stem left writeL x)
    (r : OriginAccess base stride read num rangeOf interval arms stem right writeR y) :
    ScopedMemory.Independent x y := by
  by_cases writes : x.writes = true ∨ y.writes = true
  · obtain ⟨_, a, first, loc, lx, named⟩ := origin_location l
    obtain ⟨_, b, second, loc', ry, named'⟩ := origin_location r
    obtain ⟨direct, clear, evaluated⟩ := checked (writes.imp l.1 r.1) a first
    exact .inl (branch_bytes arms direct right fits clear b second lx ry
      (common_stem named named') (evaluated b second))
  · exact .inr (by simpa using writes)

open ScopedMemory.Workers in
theorem reschedule_origins {ι L : Type} [DecidableEq ι] {code : Code ι L}
    {xs ys : List ι} {s t : World ι L} {source : ι → UInt32} {mutable : ι → Bool}
    (fits : arms.size < UInt64.size)
    (checked : ∀ i j, i ≠ j → mutable i = true ∨ mutable j = true →
      CheckedOrigins read num rangeOf interval arms (source i) (source j))
    (perm : xs.Perm ys)
    (run : AccessRun code (fun i => OriginAccess base stride read num rangeOf interval
      arms stem (source i) (mutable i)) xs s t) :
    AccessRun code (fun i => OriginAccess base stride read num rangeOf interval
      arms stem (source i) (mutable i)) ys s t := by
  apply reschedule_access code _ perm run
  exact fun i j diff _ l _ r => joined_independent fits (checked i j diff) l r

end Vesper.ModalCorrespondence
