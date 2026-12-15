import CutExtracted
import ScopedMemory

/-!
The four decisions are extracted from cut_transfer.ves. The surrounding
walk is transcribed at resolved binding indices. Stabilization assumes
the write summary covers every update, including calls. The AST lookup,
write discovery and the array representation of the queue are separate
implementation obligations.
-/

namespace Vesper.CutCorrespondence
open ScopedMemory

abbrev Slot := UInt64
abbrev Edge := Slot × Slot
abbrev Env := Slot → UInt64

inductive Comparison where
  | eq | ne | lt | le | gt | ge

def Comparison.code : Comparison → UInt8
  | .eq => 0
  | .ne => 1
  | .lt => 2
  | .le => 3
  | .gt => 4
  | .ge => 5

def Comparison.test (x y : UInt64) : Comparison → Bool
  | .eq => x == y
  | .ne => x != y
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)

theorem comparisons (op : Comparison) (x y : UInt64) :
    let pair := cut_edges op.code (Comparison.test x y op)
    (pair.1 = true → x.toNat ≤ y.toNat) ∧ (pair.2 = true → y.toNat ≤ x.toNat) := by
  cases op <;> simp [Comparison.test, Comparison.code, cut_edges, Id.run, pure,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] <;> omega

theorem both_truths (andOp left right : Bool) :
    let truth := if andOp then left && right else left || right
    both_tests andOp (!andOp) truth = true → left = truth ∧ right = truth := by
  cases andOp <;> cases left <;> cases right <;> decide

theorem continuation (yesReturns noReturns truth : Bool)
    (reaches : (if truth then yesReturns else noReturns) = false)
    (known : (remaining_arm yesReturns noReturns).1 = true) :
    (remaining_arm yesReturns noReturns).2 = truth := by
  cases yesReturns <;> cases noReturns <;> cases truth <;>
    simp_all [remaining_arm, Id.run, pure]

inductive Guard where
  | atom (op : Comparison) (left right : Slot)
  | combine (andOp : Bool) (left right : Guard)
  | neg (inner : Guard)
  | opaque (truth : Bool)

def Guard.eval (env : Env) : Guard → Bool
  | .atom op i j => Comparison.test (env i) (env j) op
  | .combine andOp l r => if andOp then l.eval env && r.eval env else l.eval env || r.eval env
  | .neg inner => !inner.eval env
  | .opaque truth => truth

def Guard.edges (written : Slot → Bool) (truth : Bool) : Guard → List Edge
  | .atom op i j =>
    if written i || written j then [] else
    let pair := cut_edges op.code truth
    (if pair.1 then [(i,j)] else []) ++ (if pair.2 then [(j,i)] else [])
  | .combine andOp l r =>
    if both_tests andOp (!andOp) truth then
      l.edges written truth ++ r.edges written truth
    else []
  | .neg inner => inner.edges written (!truth)
  | .opaque _ => []

def UsedAt (env : Env) (facts : List Edge) : Prop :=
  ∀ edge ∈ facts, (env edge.1).toNat ≤ (env edge.2).toNat

theorem guard_valid (before after : Env) (written : Slot → Bool)
    (stable : ∀ i, written i = false → after i = before i)
    (guard : Guard) (truth : Bool) (tested : guard.eval before = truth) :
    UsedAt after (guard.edges written truth) := by
  induction guard generalizing truth with
  | «opaque» => simp [Guard.edges, UsedAt]
  | neg inner ih =>
    rw [Guard.edges]
    exact ih _ (by simp [← tested, Guard.eval])
  | combine andOp l r il ir =>
    rw [Guard.edges]
    split
    next taken =>
      rw [Guard.eval] at tested
      have ok := both_truths andOp (l.eval before) (r.eval before)
      dsimp only at ok
      rw [tested] at ok
      specialize ok taken
      intro e mem
      exact (List.mem_append.mp mem).elim (il _ ok.1 e) (ir _ ok.2 e)
    · simp [UsedAt]
  | atom op i j =>
    subst truth
    rw [Guard.edges, Guard.eval]
    split
    · simp [UsedAt]
    next unchanged =>
      simp at unchanged
      have yes := comparisons op (before i) (before j)
      intro edge mem
      rcases List.mem_append.mp mem with l | r
      · split at l
        next take =>
          obtain rfl := List.mem_singleton.mp l
          simpa [stable i unchanged.1, stable j unchanged.2] using yes.1 take
        · contradiction
      · split at r
        next take =>
          obtain rfl := List.mem_singleton.mp r
          simpa [stable i unchanged.1, stable j unchanged.2] using yes.2 take
        · contradiction

def graph (facts : List Edge) : Facts :=
  fun i j => ∃ e ∈ facts, e.1.toNat = i ∧ e.2.toNat = j

def values (env : Env) (i : Nat) := (env (UInt64.ofNat i)).toNat

theorem graph_valid {facts : List Edge} {env : Env} (ok : UsedAt env facts) :
    Holds (graph facts) (values env) := by
  rintro _ _ ⟨edge, atEdge, rfl, rfl⟩
  simpa [values] using ok edge atEdge

theorem follow_exact (current goal i j : Slot) (seen : Bool) :
    follow_cut current goal i j seen =
    if current = i then (if j = goal then 1 else if seen then 0 else 2) else 0 := by
  by_cases e : current = i <;> by_cases h : j = goal <;> cases seen <;>
    simp [follow_cut, Id.run, pure, e, h]

/-- The `pending` array contains every slot enqueued so far, including
those already visited. Therefore its membership is the value of `seen`.
An immediate hit ends the search without scanning further edges. -/
def scan (current goal : Slot) (queue : List Slot) : List Edge → Option (List Slot)
  | [] => some queue
  | (i,j) :: more =>
    let step := follow_cut current goal i j (queue.contains j)
    if step = 1 then none
    else scan current goal (if step = 2 then queue ++ [j] else queue) more

structure QueueOK (facts : List Edge) (root : Slot) (slots : Nat) (q : List Slot) : Prop where
  unique : q.Nodup
  valid : ∀ i ∈ q, i.toNat < slots
  reached : ∀ i ∈ q, Path (graph facts) root.toNat i.toNat

variable {facts remaining : List Edge} {root current goal : Slot} {slots : Nat}
  {queue : List Slot}

def Bounded (slots : Nat) (facts : List Edge) : Prop :=
  ∀ e ∈ facts, e.1.toNat < slots ∧ e.2.toNat < slots

theorem QueueOK.size (ok : QueueOK facts root slots queue) : queue.length ≤ slots := by
  have noDup : (queue.map UInt64.toNat).Nodup :=
    ok.unique.map UInt64.toNat (fun _ _ different same => different (UInt64.toNat_inj.mp same))
  have sub : queue.map UInt64.toNat ⊆ List.range slots := by
    intro i mem
    obtain ⟨k, seen, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (ok.valid _ seen)
  simpa using noDup.length_le_of_subset sub

theorem scan_safe (limits : Bounded slots facts)
    (here : Path (graph facts) root.toNat current.toNat)
    (ok : QueueOK facts root slots queue) (subset : remaining ⊆ facts) :
    match scan current goal queue remaining with
    | none => Path (graph facts) root.toNat goal.toNat
    | some next => QueueOK facts root slots next := by
  induction remaining generalizing queue with
  | nil => exact ok
  | cons e rest ih =>
    obtain ⟨i,j⟩ := e
    have edge : (i,j) ∈ facts := subset (by simp)
    have sub : rest ⊆ facts := fun _ h => subset (by simp [h])
    by_cases eq : current = i
    · subst i
      have reach : Path (graph facts) root.toNat j.toNat :=
        .next here ⟨_, edge, rfl, rfl⟩
      by_cases hit : j = goal
      · subst j
        simpa [scan, follow_exact] using reach
      by_cases seen : j ∈ queue
      · simpa [scan, follow_exact, hit, seen] using ih ok sub
      have next : QueueOK facts root slots (queue ++ [j]) := by
        refine ⟨?_, ?_, ?_⟩
        · simp [List.nodup_append, ok.unique]
          exact fun _ mem eq => seen (eq ▸ mem)
        · intro i mem
          simp at mem
          rcases mem with member | rfl
          · exact ok.valid _ member
          · exact (limits _ edge).2
        · intro i mem
          simp at mem
          rcases mem with member | rfl
          · exact ok.reached _ member
          · exact reach
      simpa [scan, follow_exact, hit, seen] using ih next sub
    · simpa [scan, follow_exact, eq] using ih ok sub

/-- Fuel only bounds the number of dequeues. A missing answer signals
an exhausted proof bound; search_total shows this case is unreachable. -/
def search (facts : List Edge) (goal : Slot) (queue : List Slot) (head : Nat) :
    Nat → Option Bool
  | 0 => if head < queue.length then none else some false
  | fuel+1 =>
    match queue[head]? with
    | none => some false
    | some i =>
      match scan i goal queue facts with
      | none => some true
      | some next => search facts goal next (head+1) fuel

theorem search_total (limits : Bounded slots facts) (ok : QueueOK facts root slots queue)
    {head fuel : Nat} (enough : slots ≤ head + fuel) :
    ∃ answer, search facts goal queue head fuel = some answer ∧
      (answer = true → Path (graph facts) root.toNat goal.toNat) := by
  induction fuel generalizing queue head with
  | zero =>
    have exhausted : ¬head < queue.length := by have := ok.size; omega
    exact ⟨false, by simp [search, exhausted], by simp⟩
  | succ fuel ih =>
    rw [search]
    cases pick : queue[head]? with
    | none => exact ⟨false, rfl, by simp⟩
    | some current =>
      have here := ok.reached _ (List.mem_of_getElem? pick)
      have safe := scan_safe (goal := goal) limits here ok (List.Subset.refl facts)
      dsimp only
      cases step : scan current goal queue facts with
      | none => exact ⟨true, rfl, fun _ => by simpa [step] using safe⟩
      | some next =>
        rw [step] at safe
        exact ih (head := head + 1) safe (by omega)

def ordered (slots : Nat) (facts : List Edge) (i j : Slot) : Option Bool :=
  if i = j then some true else search facts j [i] 0 slots

theorem ordered_sound (limits : Bounded slots facts) (bound : root.toNat < slots) :
    ∃ answer, ordered slots facts root goal = some answer ∧
      (answer = true → Path (graph facts) root.toNat goal.toNat) := by
  unfold ordered
  split
  next same =>
    subst goal
    exact ⟨true, rfl, fun _ => .refl _⟩
  · have initial : QueueOK facts root slots [root] :=
      ⟨by simp, by simpa using bound, by simp; exact .refl _⟩
    exact search_total limits initial (by simp)

/-- An active list is extended only inside an arm, or after a guard
whose other arm unconditionally returns. Scope exit truncates it at the
saved size. Assignments and callee writes may occur at arbitrary times.
Only the write summary has to cover every actual store. -/
inductive Walk (written : Slot → Bool) : Env → List Edge → Prop where
  | start {env} : Walk written env []
  | arm {env facts} (guard : Guard) (truth : Bool) :
    Walk written env facts → guard.eval env = truth →
    Walk written env (facts ++ guard.edges written truth)
  | afterReturn {env facts} (guard : Guard) (yesReturns noReturns : Bool) :
    Walk written env facts →
    (if guard.eval env then yesReturns else noReturns) = false →
    (remaining_arm yesReturns noReturns).1 = true →
    Walk written env (facts ++ guard.edges written (remaining_arm yesReturns noReturns).2)
  | leave {env facts} (mark : Nat) :
    Walk written env facts → Walk written env (facts.take mark)
  | write {env facts} (i value : UInt64) :
    Walk written env facts → written i = true →
    Walk written (fun j => if j = i then value else env j) facts

variable {written : Slot → Bool} {env : Env}

theorem walk_valid (run : Walk written env facts) (after : Env)
    (stable : ∀ i, written i = false → after i = env i) :
    UsedAt after facts := by
  induction run with
  | start => simp [UsedAt]
  | @arm before facts guard truth _ tested ih =>
    intro e mem
    exact (List.mem_append.mp mem).elim (ih stable e)
      (guard_valid before after written stable guard truth tested e)
  | @afterReturn before facts guard yes no _ reaches known ih =>
    have tested := (continuation yes no (guard.eval before) reaches known).symm
    intro e mem
    exact (List.mem_append.mp mem).elim (ih stable e)
      (guard_valid before after written stable guard _ tested e)
  | leave mark _ ih =>
    exact fun e mem => ih stable _ (List.mem_of_mem_take mem)
  | write i value _ changed ih =>
    apply ih
    intro j stableJ
    have distinct : j ≠ i := fun eq => by subst j; simp [changed] at stableJ
    simpa [distinct] using stable j stableJ

theorem walk_holds (run : Walk written env facts) : Holds (graph facts) (values env) :=
  graph_valid (walk_valid run env (fun _ _ => rfl))

theorem accepted_path (limits : Bounded slots facts) (bound : root.toNat < slots)
    (checked : ordered slots facts root goal = some true) :
    Path (graph facts) root.toNat goal.toNat := by
  obtain ⟨answer, complete, sound⟩ := ordered_sound (goal := goal) limits bound
  rw [checked] at complete
  exact sound (Option.some.inj complete.symm)

theorem loan_order (run : Walk written env facts)
    (limits : Bounded slots facts) (bound : root.toNat < slots)
    (checked : ordered slots facts root goal = some true) :
    (env root).toNat ≤ (env goal).toNat := by
  have := path_order (walk_holds run) (accepted_path limits bound checked)
  simpa [values] using this

variable {width : Nat} {base stride : BitVec width} {lo hi : Nat}

/-- Two actual machine accesses using a common layout. This uses the
checked branch path together with the exact address bound, including the
case that the exclusive upper bound is one past the last machine byte. -/
theorem accepted_access (run : Walk written env facts)
    (limits : Bounded slots facts) (bound : root.toNat < slots)
    (checked : ordered slots facts root goal = some true)
    (upper : (env goal).toNat ≤ hi)
    (fits : base.toNat + hi * stride.toNat ≤ 2 ^ width) {left right : Op}
    (x : InSlice base stride lo (env root).toNat left)
    (y : InSlice base stride (env goal).toNat hi right) : Independent left right := by
  have cuts := loan_order run limits bound checked
  have limit := Nat.mul_le_mul_right stride.toNat (Nat.le_trans cuts upper)
  have fitLeft : base.toNat + (env root).toNat * stride.toNat ≤ 2 ^ width := by omega
  have order := accepted_path limits bound checked
  refine split_access (walk_holds run) order base.toNat stride.toNat lo hi ?_ ?_
  · simpa [values] using byte_covered fitLeft x
  · simpa [values] using byte_covered fits y

/-- The checked paths can use different intermediate endpoints on every
incoming edge. Only the path actually executed has to describe the final
store. This includes the single active fact list used after truncation. -/
theorem joined_serializable (run : Walk written env facts)
    (incoming : List (List Edge)) (taken : facts ∈ incoming)
    (limits : ∀ branch ∈ incoming, Bounded slots branch)
    (bound : root.toNat < slots)
    (checked : ∀ branch ∈ incoming, ordered slots branch root goal = some true)
    (upper : (env goal).toNat ≤ hi)
    (fits : base.toNat + hi * stride.toNat ≤ 2 ^ width)
    {xs ys : List Op} {s t : State}
    (left : ∀ x ∈ xs, InSlice base stride lo (env root).toNat x)
    (right : ∀ y ∈ ys, InSlice base stride (env goal).toNat hi y)
    (trace : Schedule xs ys s t) : t = ScopedMemory.run false ys (ScopedMemory.run true xs s) := by
  have entry : ∃ branch ∈ incoming.map graph, Holds branch (values env) :=
    ⟨graph facts, List.mem_map.mpr ⟨_, taken, rfl⟩, walk_holds run⟩
  have cuts : Common (incoming.map graph) root.toNat goal.toNat := by
    intro branch member
    obtain ⟨edgeList, mem, rfl⟩ := List.mem_map.mp member
    exact accepted_path (limits _ mem) bound (checked _ mem)
  refine machine_serializable (hi := hi) (lo := lo) entry cuts ?_ fits ?_ ?_ trace
  · simpa [values] using upper
  · simpa [values] using left
  · simpa [values] using right

/-- Resolved endpoints are binding indices, with a potentially different
chain of comparisons on every incoming path. -/
def CheckedOrder (slots : Nat) (incoming : List (List Edge)) (lo hi : Nat) : Prop :=
  ∃ i j : Slot, i.toNat = lo ∧ j.toNat = hi ∧ lo < slots ∧ hi < slots ∧
    ∀ branch ∈ incoming, ordered slots branch i j = some true

theorem checked_common {incoming : List (List Edge)}
    (limits : ∀ branch ∈ incoming, Bounded slots branch)
    {lo hi : Nat} (checked : CheckedOrder slots incoming lo hi) :
    Common (incoming.map graph) lo hi := by
  obtain ⟨i, j, rfl, rfl, bound, _, yes⟩ := checked
  intro branch member
  obtain ⟨edges, mem, rfl⟩ := List.mem_map.mp member
  exact accepted_path (limits _ mem) bound (yes _ mem)

/-- The interface to the Wasm layout proof in ElementCorrespondence.
Read-only siblings may overlap. A writer requires an accepted ordering
in one of the two directions for each pair of intervals. -/
theorem sibling_acceptance {ι : Type} {sections : ι → Workers.Section → Prop}
    (run : Walk written env facts) (incoming : List (List Edge)) (taken : facts ∈ incoming)
    (limits : ∀ branch ∈ incoming, Bounded slots branch)
    (checks : ∀ i j, i ≠ j → ∀ l, sections i l → ∀ r, sections j r →
      CheckedOrder slots incoming l.hi r.lo ∨ CheckedOrder slots incoming r.hi l.lo ∨
        (l.mutable = false ∧ r.mutable = false)) :
    (∃ branch ∈ incoming.map graph, Holds branch (values env)) ∧
    Workers.Accepted (incoming.map graph) sections := by
  refine ⟨⟨graph facts, List.mem_map.mpr ⟨_, taken, rfl⟩, walk_holds run⟩, ?_⟩
  intro i j diff l left r right
  rcases checks i j diff l left r right with forward | reverse | readers
  · exact .inl (checked_common limits forward)
  · exact .inr (.inl (checked_common limits reverse))
  · exact .inr (.inr readers)

end Vesper.CutCorrespondence
