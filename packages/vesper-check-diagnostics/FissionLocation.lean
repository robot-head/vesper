namespace Vesper.ModalCorrespondence
open TableEquations

abbrev SliceExpr := UInt32 → ExprNode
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

/-- For two same-owner captures, one exclusive, the forward prefix test
suffices. The other direction may contribute any result. -/
theorem reap_bytes (current prior : ReapCapture) (missing : UInt32)
    (l : LocatedByte base stride read num rangeOf current.place u x)
    (r : LocatedByte base stride read num rangeOf prior.place v y)
    (owner : current.owner = prior.owner)
    (exclusive : current.exclusive = true ∨ prior.exclusive = true)
    (reverse : Bool)
    (accepted : reap_conflict current prior missing
      (reap_ranges u.lo u.hi v.lo v.hi || reverse) = false) :
    x.address ≠ y.address := by
  have no := ((reap_separation _ _ _ _ exclusive accepted).2 owner).2.2
  exact located_bytes l r (Bool.or_eq_false_iff.mp no).1

/-- A join can select any recorded origin of the result. The direct
test at that place uses the two prefix directions, with both slices
resolved against the same backing place. -/
theorem branch_bytes (arms : Array ViewOrigin) (direct : UInt32 → Bool)
    (source : UInt32) (fits : arms.size < UInt64.size)
    (accepted : branchOverlap arms direct source = false)
    (arm : Fin arms.size) (chosen : arms[arm].result = source)
    (l : LocatedByte base stride read num rangeOf i u x)
    (r : LocatedByte base stride read num rangeOf arms[arm].place v y)
    (reverse : Bool)
    (tested : direct arms[arm].place = (reap_ranges u.lo u.hi v.lo v.hi || reverse)) :
    x.address ≠ y.address := by
  have no := ((escrow_branch_exact arms direct source fits).mp accepted).2 arm chosen
  rw [tested] at no
  exact located_bytes l r (Bool.or_eq_false_iff.mp no).1

end Vesper.ModalCorrespondence
