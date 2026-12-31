import LinearExtracted
import MetatheoryUnified
import LinearExhaustionBridge
import FunctionalBehavior

/-!
Stage 2 calls the functions in linear_transfer.ves from linear.ves.
This module uses their freshly emitted definitions. The arena operations
and traversal of already resolved record paths are from FieldMoves.
The type and name lookups, translation from surface syntax to these
paths, and machine code generation remain outside this correspondence.

The last section ties the same decisions to the destination hole rules
(§4.4). A hole is a linear value and each hole operation consumes one, so
a walk that asks `use_whole` for every operation and `state_debt` at the
end of every block accepts exactly the traces that the model of the rules
in FunctionalBehavior accepts.
-/

namespace Vesper.LinearCorrespondence

open Vesper.MetatheoryUnified.FieldMoves
open Vesper.Metatheory.Polymorphism (Ty)
open Vesper.UnifiedTypeTheory (ModeVec UsageMode)

def selected (f : Field) : Bool :=
  tracked_field (UInt8.ofNat (modality f)) (f.modal.ty.kind == .linear)

theorem tracked_exact (f : Field) : selected f = tracked f := by
  cases e : f.explicitFloor <;> cases h : f.modal.floor.usage <;>
    simp [tracked, selected, modality, e, h, UsageMode.rank, tracked_field]

theorem debt_exact (arena : Arena) (i : UInt64) :
    state_debt i (((arena[i.toNat - firstSplit]?).map Part.debt).getD true) =
      cachedOwed arena i.toNat := by
  simp [state_debt, cachedOwed, firstSplit, live, UInt64.lt_iff_toNat_lt]
  by_cases h : i.toNat < 3
  · simp [h, Id.run, pure]
    apply Bool.eq_iff_iff.mpr
    simp [← UInt64.toNat_inj]
  · simp [h]

theorem whole_exact (i : UInt64) (moving : Bool) :
    use_whole i moving =
      if i.toNat = unknown then (i, false)
      else if i.toNat = live then (if moving then 1 else 0, false)
      else (2, true) := by
  simp [use_whole, unknown, live]
  simp only [← UInt64.toNat_inj]
  cases moving <;> simp <;> grind

theorem exit_exact (old now : UInt64) :
    incompatible_exit old now = true ↔ old.toNat ≠ unknown ∧ old.toNat ≠ now.toNat := by
  simp [incompatible_exit, unknown]
  split <;> simp_all [Id.run, pure, ← UInt64.toNat_inj]

def joined (a b : UInt64) (stream tracked : Bool) : Option (Option Nat) :=
  let (out, bad) := join_states a b stream true tracked
  if bad then none else some (some out.toNat)

theorem join_exact (a b : UInt64) (stream tracked : Bool) :
    joined a b stream tracked = merge (some a.toNat) (some b.toNat) := by
  simp [joined, join_states, merge, unknown]
  by_cases eq : a = b <;> by_cases ua : a = 2 <;> by_cases ub : b = 2 <;>
    simp_all [Id.run, pure, ← UInt64.toNat_inj]

/-- Stage 2 visits the fields in reverse declaration order. The call to
tracked_field is applied after type argument substitution. -/
def rebuildParts (which index : Nat) (descend : Field → Arena → Nat → Arena × Nat)
    (arena : Arena) : List Field → Arena × Nat
  | [] => (arena, moved)
  | f :: fs =>
    let rest := rebuildParts which index descend arena fs
    if !selected f then rest else
    if rest.2 = unknown then rest else
    let child := fieldIndex rest.1 f.name index
    if f.name = which then
      let next := descend f rest.1 child
      if next.2 = unknown then next else prependPart next.1 f.name next.2 rest.2
    else prependPart rest.1 f.name child rest.2

def move (world : Ty → List Field) (ty : Ty) (arena : Arena) (index : Nat) :
    List Nat → Arena × Nat
  | [] => (arena, moved)
  | key :: path =>
    let fields := world ty
    let out := rebuildParts key index (fun f a i => move world f.modal.ty a i path) arena fields
    if fields.any (fun f => selected f && f.name == key) then out else (out.1, unknown)

theorem move_exact (world : Ty → List Field) (ty : Ty) (arena : Arena)
    (index : Nat) (path : List Nat) :
    move world ty arena index path = moveIndex world ty arena index path := by
  have reassemble (key index : Nat) (descend : Field → Arena → Nat → Arena × Nat)
      (a : Arena) (fields : List Field) :
      rebuildParts key index descend a fields = rebuildIndex key index descend a fields := by
    induction fields with
    | nil => rfl
    | cons f fs ih => simp only [rebuildParts, tracked_exact, ih, rebuildIndex]
  induction path generalizing ty arena index with
  | nil => rfl
  | cons key path ih => simp only [move, moveIndex, tracked_exact, reassemble, ih]

def combine (stream tracked : Bool) : Option UInt64 → Option UInt64 → Option (Option Nat)
  | none, r => some (r.map UInt64.toNat)
  | l, none => some (l.map UInt64.toNat)
  | some l, some r => joined l r stream tracked

/-- A trace records exactly the snapshots that the checker can represent.
Indices are UInt64 values. The equation in take records the result of
interning in the parts arena without assuming that truncation is injective.
Dead arms have no snapshot, including when both arms stop. -/
inductive Checks (world : Ty → List Field) (ty : Ty) :
    Flow → Arena → UInt64 → Arena → Option UInt64 → Prop where
  | stay {a i} : Checks world ty .stay a i a (some i)
  | stop {a i} : Checks world ty .stop a i a none
  | take {a b i j key rest} :
    pathIndex a i.toNat (key :: rest) = live →
    move world ty a i.toNat (key :: rest) = (b, j.toNat) →
    j.toNat ≠ unknown →
    Checks world ty (.take key rest) a i b (some j)
  | seq {x y a b c i j k} :
    Checks world ty x a i b (some j) → Checks world ty y b j c k →
    Checks world ty (.seq x y) a i c k
  | seqStop {x y a b i} :
    Checks world ty x a i b none → Checks world ty (.seq x y) a i b none
  | branch {x y a b c i l r k stream tracked} :
    Checks world ty x a i b l → Checks world ty y b i c r →
    combine stream tracked l r = some (k.map UInt64.toNat) →
    Checks world ty (.branch x y) a i c k

variable {world : Ty → List Field} {ty : Ty} {flow : Flow} {a b : Arena}
    {i last : UInt64} {k : Option UInt64} {name : Nat} {rest : List Nat}

theorem checks_exact (ok : Checks world ty flow a i b k) :
    run world ty flow a i.toNat = some (b, k.map UInt64.toNat) := by
  induction ok with
  | stay | stop => rfl
  | take ready step known =>
    rw [move_exact] at step
    simp [run, project, ready, step, known]
  | seq _ _ ix iy => simp [run, ix, iy]
  | seqStop _ ix => simp [run, ix]
  | @branch _ _ _ _ _ _ l r k stream tracked _ _ join ix iy =>
    have joined' : merge (l.map UInt64.toNat) (r.map UInt64.toNat) =
        some (k.map UInt64.toNat) := by
      cases l <;> cases r <;> simpa [combine, join_exact, merge] using join
    simp [run, ix, iy, joined']

def owes (arena : Arena) (i : UInt64) : Bool :=
  state_debt i (((arena[i.toNat - firstSplit]?).map Part.debt).getD true)

theorem projected_rejected (declared : ModeVec)
    (route : LinearPath world ty (name :: rest)) (apart : avoids (name :: rest) flow)
    (valid : Valid a) (ok : Checks world ty flow a 0 b (some last)) :
    (MetatheoryUnified.aggregateMode declared [(world ty).map Field.modal]).usage = .linear ∧
    owes b last = true := by
  have rejected := projected_floor_cannot_exit declared route apart valid (checks_exact ok)
  simpa [checkLive, owes, debt_exact] using rejected

/-- The recorded value starts at Unknown (no exceptional edge observed).
After the first known state the checker may stop at a diagnostic, but a
later caught failure cannot silently replace that state. -/
def collect (saved : UInt64) : List UInt64 → Option UInt64
  | [] => some saved
  | current :: more =>
    if incompatible_exit saved current then none else collect current more

def caught (saved : UInt64) (normal : Option UInt64) : Option UInt64 :=
  match normal with
  | none => some saved
  | some current => if incompatible_exit saved current then none else some current

theorem known_failures (events : List UInt64) (known : i.toNat ≠ unknown) :
    collect i events = some last ↔ last = i ∧ ∀ x ∈ events, x = i := by
  induction events generalizing i with
  | nil => simp [collect, eq_comm]
  | cons x xs ih =>
    by_cases eq : x = i
    · subst x
      simp [collect, exit_exact, ih known]
    · have diff : i.toNat ≠ x.toNat := fun h => eq (UInt64.toNat_inj.mp h.symm)
      simp [collect, exit_exact, known, diff, eq]

theorem observed_failure {saved : UInt64} {events : List UInt64} (seen : i ∈ events)
    (known : i.toNat ≠ unknown) (ok : collect saved events = some last) : last = i := by
  induction events generalizing saved with
  | nil => cases seen
  | cons x xs ih =>
    rw [collect] at ok
    split at ok
    · contradiction
    · rcases List.mem_cons.mp seen with rfl | later
      · exact ((known_failures xs known).mp ok).1
      · exact ih later ok

/-- A caught failure sees the state *after* all argument moves. Once a
known state is seen, an accepted path out of the handler (whether from
normal control or only from a failure clause) has that state. -/
theorem failure_accounting (events : List UInt64) (normal : Option UInt64)
    (seen : i ∈ events) (known : i.toNat ≠ unknown)
    (ok : (collect 2 events >>= fun saved => caught saved normal) = some last) :
    last = i ∧ ∀ current, normal = some current → current = i := by
  obtain ⟨saved, recorded, finished⟩ := Option.bind_eq_some_iff.mp ok
  have same := observed_failure seen known recorded
  subst saved
  cases normal with
  | none => simp [caught] at finished; simp [finished]
  | some current =>
    rw [caught] at finished
    split at finished
    · contradiction
    next accepted =>
      simp [exit_exact, known] at accepted
      have eq := UInt64.toNat_inj.mp accepted
      simp [eq] at finished ⊢
      exact finished.symm

/-- Catching a failure may skip subsequent moves. An untouched sibling
at *any* known exceptional edge forces debt at an accepted join, even
if checking later paths interns more records in the shared arena. -/
theorem projected_failure_rejected (declared : ModeVec)
    (route : LinearPath world ty (name :: rest)) (apart : avoids (name :: rest) flow)
    (valid : Valid a) (observed : Checks world ty flow a 0 b (some i))
    (events : List UInt64) (normal : Option UInt64) (seen : i ∈ events)
    (ok : (collect 2 events >>= fun saved => caught saved normal) = some last) :
    (MetatheoryUnified.aggregateMode declared [(world ty).map Field.modal]).usage = .linear ∧
    ∀ finalArena, Extends b finalArena → owes finalArena last = true := by
  have debt := projected_rejected declared route apart valid observed
  have known : i.toNat ≠ unknown := by
    intro h
    have contradiction := debt.2
    rw [owes, debt_exact, h] at contradiction
    contradiction
  refine ⟨debt.1, ?_⟩
  intro finalArena extendsArena
  have start : Obligation a live (name :: rest) := ⟨.live, .live, owedAt_live _⟩
  have untouched := (run_retains route apart valid start (checks_exact observed)).2.2 i.toNat rfl
  rw [(failure_accounting events normal seen known ok).1, owes, debt_exact]
  exact (untouched.extend extendsArena).debt.1

def liveWord : UInt64 := UInt64.ofNat live
def movedWord : UInt64 := UInt64.ofNat moved

/-- For a tracked owned binding, false borrows and true consumes. The
first reuse fault ends the successful prefix. -/
def uses (i : UInt64) : List Bool → Option UInt64
  | [] => some i
  | moving :: more =>
    let (next, fault) := use_whole i moving
    if fault then none else uses next more

theorem split_reused {key : Nat} {child tail : State}
    (r : Represents a i.toNat (.split key child tail)) (moving : Bool) :
    (use_whole i moving).2 = true := by
  have big : firstSplit ≤ i.toNat := by
    generalize i.toNat = index at *
    cases r
    omega
  have a : i.toNat ≠ unknown := by unfold firstSplit at big; unfold unknown; omega
  have b : i.toNat ≠ live := by unfold firstSplit at big; unfold live; omega
  simp [whole_exact, a, b]

theorem uses_moved (events : List Bool) :
    uses movedWord events = if events = [] then some movedWord else none := by
  cases events with
  | nil => rfl
  | cons next more =>
    simp [uses, whole_exact, movedWord, moved, unknown, live]

theorem uses_exact (events : List Bool) :
    uses liveWord events = some i ↔
      (i = liveWord ∧ ∀ x ∈ events, x = false) ∨
      (i = movedWord ∧ ∃ borrows, events = List.replicate borrows false ++ [true]) := by
  induction events with
  | nil =>
    rw [uses]
    simp
    exact eq_comm
  | cons next more ih =>
    cases next
    · have one : uses liveWord (false :: more) = uses liveWord more := rfl
      rw [one, ih]
      have steps : (∃ n, false :: more = List.replicate n false ++ [true]) ↔
          (∃ n, more = List.replicate n false ++ [true]) := by
        constructor
        · rintro ⟨_ | n, same⟩
          · simp at same
          · exact ⟨n, by simpa [List.replicate_succ] using same⟩
        · rintro ⟨n, rfl⟩
          exact ⟨n + 1, by simp [List.replicate_succ]⟩
      simp [steps]
    · have one : uses liveWord (true :: more) = uses movedWord more := rfl
      rw [one, uses_moved]
      have steps : (∃ n, true :: more = List.replicate n false ++ [true]) ↔ more = [] := by
        constructor
        · rintro ⟨_ | n, same⟩
          · simpa using same
          · simp [List.replicate_succ] at same
        · rintro rfl
          exact ⟨0, rfl⟩
      simp [steps]
      rw [and_comm, eq_comm (a := movedWord)]

/-- Exact exhaustion for an arbitrary sequence of whole uses between
binding and scope exit. Neither a missing consume nor any subsequent
access can discharge the linear binding. -/
theorem whole_exhaustion (events : List Bool) :
    (∃ i, uses liveWord events = some i ∧ owes a i = false) ↔
      ∃ n, events = List.replicate n false ++ [true] := by
  have liveDebt : owes a liveWord = true := rfl
  have movedDebt : owes a movedWord = false := rfl
  constructor
  · rintro ⟨i, valid, discharged⟩
    rcases (uses_exact events).mp valid with ⟨rfl, _⟩ | ⟨_, moved⟩
    · rw [liveDebt] at discharged
      contradiction
    · exact moved
  · intro moved
    exact ⟨movedWord, (uses_exact events).mpr (.inr ⟨rfl, moved⟩), movedDebt⟩

/-!
For one tracked, owned, whole binding, the two modes differ at a join.
A move on just one arm is legal for an affine owner, but both arms
must then give up all further access. Only continuing paths are inputs.
-/
inductive UseFlow where
  | skip
  | access (moving : Bool)
  | seq (left right : UseFlow)
  | branch (left right : UseFlow)

/-- Choose one arm at each branch. A suffix after a join is shared. -/
def follows : UseFlow → List Bool → Prop
  | .skip, xs => xs = []
  | .access moving, xs => xs = [moving]
  | .seq l r, xs => ∃ a b, follows l a ∧ follows r b ∧ xs = a ++ b
  | .branch l r, xs => follows l xs ∨ follows r xs

private def bitWord (moved : Bool) := if moved then movedWord else liveWord

private def accessStep (s : Option Bool) (moving : Bool) : Option Bool := do
  let (next, bad) := use_whole (bitWord (← s)) moving
  if bad then none else some (next == movedWord)

private def mergeStep (linear : Bool) (l r : Option Bool) : Option Bool := do
  let (next, bad) := join_states (bitWord (← l)) (bitWord (← r)) false linear true
  if bad then none else some (next == movedWord)

/-- None means rejection. A successful result says whether the binding
has moved on some continuing path. -/
def scanUses (linear : Bool) : UseFlow → Option Bool → Option Bool
  | .skip, s => s
  | .access moving, s => accessStep s moving
  | .seq a b, s => scanUses linear b (scanUses linear a s)
  | .branch a b, s => mergeStep linear (scanUses linear a s) (scanUses linear b s)

/-- At a scope boundary Stage 2 rejects a live debt for required owners.
Whole states ignore the cached debt used by split records. -/
def closes (linear : Bool) : Option Bool → Bool
  | none => false
  | some moved => !(linear && state_debt (bitWord moved) true)

private def permits (linear : Bool) (s : Option Bool) (suffix : List Bool) : Prop :=
  match s with
  | none => False
  | some moved =>
    let out := uses (bitWord moved) suffix
    out = some movedWord ∨ (linear = false ∧ out = some liveWord)

private theorem end_ok (linear : Bool) (s : Option Bool) :
    permits linear s [] ↔ closes linear s := by
  rcases s with _ | (_ | _) <;> cases linear <;>
    simp [closes, permits, bitWord, uses, state_debt, movedWord, liveWord, moved, live]

private theorem permits_cons (linear : Bool) (s : Option Bool) (moving : Bool)
    (suffix : List Bool) :
    permits linear s (moving :: suffix) ↔
      s = some false ∧ permits linear (some moving) suffix := by
  rcases s with _ | (_ | _)
  · simp [permits]
  · simp only [true_and]
    cases moving <;> rfl
  · simp [permits, bitWord, uses_moved]

private theorem access_suffix (linear : Bool) (s : Option Bool) (moving : Bool)
    (suffix : List Bool) :
    permits linear (accessStep s moving) suffix ↔ permits linear s (moving :: suffix) := by
  have step : accessStep s moving = if s = some false then some moving else none := by
    rcases s with _ | (_ | _) <;> cases moving <;> decide
  rw [step, permits_cons]
  split <;> simp_all [permits]

private theorem merge_suffix (linear : Bool) (l r : Option Bool) (suffix : List Bool) :
    permits linear (mergeStep linear l r) suffix ↔
      permits linear l suffix ∧ permits linear r suffix := by
  cases suffix with
  | nil =>
    simp only [end_ok]
    rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> cases linear <;> decide
  | cons moving rest =>
    have live : mergeStep linear l r = some false ↔ l = some false ∧ r = some false := by
      rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> cases linear <;> decide
    simp only [permits_cons, live]
    grind

/-- The same suffix must be safe on every path. Quantifying over suffixes
makes this property compositional for sequences. -/
private theorem scan_suffix (linear : Bool) (p : UseFlow) (s : Option Bool)
    (suffix : List Bool) :
    permits linear (scanUses linear p s) suffix ↔
      ∀ xs, follows p xs → permits linear s (xs ++ suffix) := by
  induction p generalizing s suffix with
  | skip => simp [follows, scanUses]
  | access moving => simp [follows, scanUses, access_suffix]
  | branch l r ihl ihr =>
    rw [scanUses, merge_suffix, ihl, ihr]
    simp only [follows]
    grind
  | seq l r ihl ihr =>
    rw [scanUses, ihr]
    simp only [ihl, follows]
    constructor
    · rintro ok _ ⟨a, b, ha, hb, rfl⟩
      simpa using ok b hb a ha
    · intro ok b hb a ha
      simpa using ok (a ++ b) ⟨a, b, ha, hb, rfl⟩

/-- Acceptance is equivalent to any number of loans followed by a single
final move on every path. Only an affine binding permits a path consisting
entirely of loans, including the empty path. -/
theorem branch_uses_exact (linear : Bool) (p : UseFlow) :
    closes linear (scanUses linear p (some false)) ↔
      ∀ xs, follows p xs →
        (∃ n, xs = List.replicate n false ++ [true]) ∨
        (linear = false ∧ ∀ x ∈ xs, x = false) := by
  rw [← end_ok, scan_suffix]
  have distinct : movedWord ≠ liveWord := by decide
  simp [permits, bitWord, uses_exact, distinct, Ne.symm distinct]

/-! A fixed collection of tracked linear fields or elements. Each element
has a distinct resource ID. Interleaved accesses may be in any order.
The access trace, resolved IDs and disjointness test for indexed moves
are inputs. The reuse and debt decisions use the extracted functions.
-/
open Vesper.LinearExhaustionBridge
open Vesper.Metatheory.Polymorphism (Act)

def registered (ids : List Nat) : FrameAction → Prop
  | .borrow i | .consume i | .fieldMove _ i | .containerConsume i _ => i ∈ ids
  | .latentEffect _ | .abort | .returnVal => True
  | .mint _ | .containerMint _ => False

def elementWord (debt : List Nat) (i : Nat) : UInt64 :=
  if i ∈ debt then liveWord else movedWord

def useElement (i : Nat) (word : UInt64) (j : Nat) (moving : Bool) : Option UInt64 :=
  if i = j then
    let (next, reused) := use_whole word moving
    if reused then none else some next
  else some word

def elementStep (i : Nat) (word : UInt64) : FrameAction → Option UInt64
  | .borrow j => useElement i word j false
  | .consume j | .fieldMove _ j => useElement i word j true
  | .containerConsume j disjoint => if disjoint then useElement i word j true else none
  | .latentEffect false => some word
  | .latentEffect true | .abort | .returnVal =>
    if state_debt word true then none else some word
  | .mint _ | .containerMint _ => none

def elementScan (i : Nat) (word : UInt64) : List FrameAction → Bool
  | [] => !state_debt word true
  | a :: tail => (elementStep i word a).any fun next => elementScan i next tail

def scanAll (ids debt : List Nat) (trace : List FrameAction) : Prop :=
  ∀ i ∈ ids, elementScan i (elementWord debt i) trace = true

private theorem use_element_step (i j : Nat) {debt : List Nat} (unique : debt.Nodup)
    (moving : Bool) :
    useElement i (elementWord debt i) j moving =
      if i = j ∧ j ∉ debt then none
      else some (elementWord (if moving then debt.erase j else debt) i) := by
  by_cases same : i = j
  · subst i
    by_cases mem : j ∈ debt <;> cases moving <;>
      simp [useElement, elementWord, unique.not_mem_erase, mem, whole_exact, liveWord,
        movedWord, moved, live, unknown]
  · cases moving <;> simp [useElement, elementWord, same]

private theorem scan_use {ids debt : List Nat} {j : Nat} (member : j ∈ ids)
    (unique : debt.Nodup) (moving : Bool) (tail : List FrameAction) :
    (∀ i ∈ ids, (useElement i (elementWord debt i) j moving).any
      (fun next => elementScan i next tail) = true) ↔
      j ∈ debt ∧ scanAll ids (if moving then debt.erase j else debt) tail := by
  simp only [use_element_step _ _ unique]
  by_cases owed : j ∈ debt
  · simp [owed, scanAll]
  · exact iff_of_false (fun ok => by simpa [owed] using ok j member)
      (fun ok => owed ok.1)

private theorem element_debt (debt : List Nat) (i : Nat) :
    state_debt (elementWord debt i) true = true ↔ i ∈ debt := by
  by_cases mem : i ∈ debt <;> simp [elementWord, mem, state_debt, liveWord, movedWord,
    live, moved]

private theorem scan_boundary {ids debt : List Nat} (included : debt ⊆ ids)
    (tail : List FrameAction) :
    (∀ i ∈ ids, (if state_debt (elementWord debt i) true then none
      else some (elementWord debt i)).any (fun next => elementScan i next tail) = true) ↔
    debt = [] ∧ scanAll ids debt tail := by
  cases debt with
  | nil => simp [element_debt, scanAll]
  | cons j rest =>
    exact iff_of_false (fun ok => by
      have hit := ok j (included (by simp))
      rw [ite_eq_left ((element_debt _ _).mpr (by simp))] at hit
      contradiction) (by simp)

/-- The extracted ownership decisions, applied to every element at each
access and possible exit, agree with the frame model in both directions. -/
theorem element_scan_exact {ids debt : List Nat} (included : debt ⊆ ids)
    (unique : debt.Nodup) (trace : List FrameAction)
    (known : ∀ a ∈ trace, registered ids a) :
    scanAll ids debt trace ↔ liveDebt debt trace = some [] := by
  induction trace generalizing debt with
  | nil =>
    cases debt with
    | nil => simp [scanAll, elementScan, liveDebt, Bool.eq_false_iff, element_debt]
    | cons j rest =>
      exact iff_of_false (fun ok => by
        have hit := ok j (included (by simp))
        simp [elementScan, (element_debt _ j).mpr (by simp : j ∈ j :: rest)] at hit)
        (by simp [liveDebt])
  | cons a tail ih =>
    have reg := known a (by simp)
    have more := fun b (mem : b ∈ tail) => known b (List.mem_cons_of_mem a mem)
    have next := ih included unique more
    have paid (j : Nat) := ih (List.Subset.trans (List.erase_subset (a := j)) included)
      (unique.erase j) more
    cases a with
    | mint | containerMint => contradiction
    | consume j | fieldMove _ j =>
      simp only [scanAll, elementScan, elementStep, liveDebt]
      rw [scan_use reg unique true]
      by_cases owed : j ∈ debt <;> simp [owed, paid]
    | borrow j =>
      simp only [scanAll, elementScan, elementStep, liveDebt]
      rw [scan_use reg unique false]
      by_cases owed : j ∈ debt <;> simp [owed, next]
    | containerConsume j disjoint =>
      cases disjoint with
      | false =>
        exact iff_of_false (fun ok => by simpa [elementScan, elementStep] using ok j reg)
          (by simp [liveDebt])
      | true =>
        simp only [scanAll, elementScan, elementStep, liveDebt, ↓reduceIte]
        rw [scan_use reg unique true]
        by_cases owed : j ∈ debt <;> simp [owed, paid]
    | latentEffect mayAbort =>
      cases mayAbort with
      | false => simpa [scanAll, elementScan, elementStep, liveDebt] using next
      | true =>
        simp only [scanAll, elementScan, elementStep, liveDebt]
        rw [scan_boundary included tail, next]
        cases debt <;> simp
    | abort | returnVal =>
      simp only [scanAll, elementScan, elementStep, liveDebt]
      rw [scan_boundary included tail, next]
      cases debt <;> simp

theorem elements_exhausted {ids : List Nat} (distinct : ids.Nodup)
    (trace : List FrameAction) (known : ∀ a ∈ trace, registered ids a)
    (accepted : ∀ i ∈ ids, elementScan i liveWord trace = true) :
    FrameChecked (.containerMint ids :: trace) ∧
    (∀ i ∈ ids, (frameToActs trace).count (.consume i) = 1) ∧
    ∀ pre a post, trace = pre ++ a :: post →
      (a = .latentEffect true ∨ a = .abort ∨ a = .returnVal) →
      liveDebt ids pre = some [] := by
  have ok : liveDebt ids trace = some [] := by
    apply (element_scan_exact (List.Subset.refl ids) distinct trace known).mp
    intro i mem
    simpa [elementWord, mem] using accepted i mem
  have checked : FrameChecked (.containerMint ids :: trace) := by
    simp [FrameChecked, liveDebt, distinct, ok]
  have noMint (i : Nat) : (frameToActs trace).count (.mint i) = 0 := by
    clear accepted ok checked
    induction trace with
    | nil => rfl
    | cons a tail ih =>
      have reg := known a (by simp)
      have rest := ih (fun b mem => known b (List.mem_cons_of_mem a mem))
      cases a <;> first | contradiction | simp [frameToActs, rest]
  refine ⟨checked, ?_, ?_⟩
  · intro i mem
    have count := liveDebt_balance ok i
    simpa [noMint, List.nodup_iff_count_of_mem.mp distinct i mem] using count.symm
  · rintro pre a post rfl exit
    have empty := (boundary_empty (pre := .containerMint ids :: pre) exit checked).1
    simpa [liveDebt, distinct] using empty

end Vesper.LinearCorrespondence

/-!
## Destination holes

`walkStep` is what the ownership decisions make of each hole operation. It
states by hand which bindings an operation consumes and introduces, as the
generated declarations of `open_hole`, `fill_ctor`, `fill_leaf` and
`abandon` do. A hole is one owned linear binding. Abandoning it consumes it
and leaves a token to be returned, which only a failing block does. A block
ends when nothing of its scope is owed. The walk has no scope ages: a leaf
value carries no hole, so it has age 0.
-/

namespace Vesper.HoleCorrespondence

open Vesper.FunctionalBehavior
open Vesper.LinearCorrespondence (liveWord movedWord whole_exact)

/-- A hole binding and the token its abandonment went into. `scope` is the
block the binding belongs to; `token` is `movedWord` when none is owed. -/
structure Binding where
  scope : Nat
  sort : HoleSort
  own : UInt64
  token : UInt64

structure Walk where
  bindings : List Binding
  depth : Nat

def bind (scope : Nat) (sort : HoleSort) : Binding := ⟨scope, sort, liveWord, movedWord⟩

/-- A `sink` use of a whole binding; a second one faults. -/
def consume (own : UInt64) : Option UInt64 :=
  if (use_whole own true).2 then none else some (use_whole own true).1

/-- What a scope exit asks of one whole binding. -/
def owed (own : UInt64) : Bool := state_debt own true

def walkStep (w : Walk) : HoleOp → Option Walk
  | .openScope sort => some ⟨w.bindings ++ [bind (w.depth + 1) sort], w.depth + 1⟩
  | .closeScope =>
    if 0 < w.depth ∧ w.bindings.all (fun b =>
        (!owed b.own && !owed b.token) || decide (b.scope ≠ w.depth)) then
      some ⟨w.bindings, w.depth - 1⟩
    else none
  | .fillCtor id sort n childSort =>
    match w.bindings[id]? with
    | none => none
    | some b =>
      if b.sort = sort then
        (consume b.own).map fun own =>
          ⟨w.bindings.set id { b with own := own } ++ List.replicate n (bind b.scope childSort),
            w.depth⟩
      else none
  | .fillLeaf id sort _ =>
    match w.bindings[id]? with
    | none => none
    | some b =>
      if b.sort = sort then
        (consume b.own).map fun own => ⟨w.bindings.set id { b with own := own }, w.depth⟩
      else none
  | .giveUp id =>
    match w.bindings[id]? with
    | none => none
    | some b =>
      (consume b.own).map fun own =>
        ⟨w.bindings.set id { b with own := own, token := liveWord }, w.depth⟩
  | .failScope =>
    if 0 < w.depth ∧ w.bindings.all (fun b => !owed b.own || decide (b.scope ≠ w.depth)) then
      some ⟨w.bindings.map (fun b =>
        if b.scope = w.depth then { b with token := movedWord } else b), w.depth - 1⟩
    else none

def walkRun (w : Walk) : List HoleOp → Option Walk
  | [] => some w
  | op :: ops =>
    match walkStep w op with
    | none => none
    | some w' => walkRun w' ops

/-- No leaf written by `fill_leaf` carries a hole. -/
def LeafFree : HoleOp → Prop
  | .fillLeaf _ _ valueAge => valueAge = 0
  | _ => True

/-- The bindings that stand for one hole of the model. -/
def binding (h : Hole) : Binding :=
  ⟨h.age, h.sort,
    if h.filled = false ∧ h.gave = .no then liveWord else movedWord,
    if h.filled = false ∧ h.gave = .holding then liveWord else movedWord⟩

def walkOf (s : Ctx) : Walk := ⟨s.holes.map binding, s.depth⟩

theorem consume_live : consume liveWord = some movedWord := by
  simp [consume, whole_exact, liveWord, movedWord, Vesper.MetatheoryUnified.FieldMoves.live,
    Vesper.MetatheoryUnified.FieldMoves.moved, Vesper.MetatheoryUnified.FieldMoves.unknown]

theorem consume_moved : consume movedWord = none := by
  simp [consume, whole_exact, movedWord, Vesper.MetatheoryUnified.FieldMoves.live,
    Vesper.MetatheoryUnified.FieldMoves.moved, Vesper.MetatheoryUnified.FieldMoves.unknown]

theorem owed_live : owed liveWord = true := rfl

theorem owed_moved : owed movedWord = false := rfl

/-- The walk is the model of the rules seen through its bindings: on every
operation it refuses exactly what the rules refuse, and otherwise reaches the
bindings of the state the rules reach. -/
theorem walkStep_exact (s : Ctx) (op : HoleOp) (leaf : LeafFree op) :
    walkStep (walkOf s) op = (step s op).map walkOf := by
  cases op with
  | openScope sort =>
    simp [walkStep, walkOf, step, binding, bind]
  | closeScope =>
    obtain ⟨holes, depth⟩ := s
    have same : (fun h : Hole =>
          (!owed (binding h).own && !owed (binding h).token) ||
            decide ((binding h).scope ≠ depth)) =
        fun h => h.filled || decide (h.gave = .released) || decide (h.age ≠ depth) := by
      funext ⟨age, sort, filled, gave⟩
      cases filled <;> cases gave <;> simp [binding, owed_live, owed_moved]
    have all : (holes.map binding).all (fun b =>
          (!owed b.own && !owed b.token) || decide (b.scope ≠ depth)) =
        holes.all fun h => h.filled || decide (h.gave = .released) || decide (h.age ≠ depth) := by
      rw [List.all_map, ← same]
      rfl
    rw [show walkOf ⟨holes, depth⟩ = ⟨holes.map binding, depth⟩ from rfl]
    dsimp only [walkStep, step]
    rw [all]
    by_cases done : 0 < depth ∧
        (holes.all fun h => h.filled || decide (h.gave = .released) || decide (h.age ≠ depth)) = true
    · rw [ite_eq_left done, ite_eq_left done]
      rfl
    · rw [ite_eq_right done, ite_eq_right done]
      rfl
  | fillCtor id sort n childSort =>
    simp only [walkStep, walkOf, step, List.getElem?_map]
    cases s.holes[id]? with
    | none => rfl
    | some h =>
      obtain ⟨age, holeSort, filled, gave⟩ := h
      cases filled <;> cases gave <;> by_cases same : holeSort = sort <;>
        simp [walkOf, binding, bind, same, consume_live, consume_moved, List.map_set]
  | fillLeaf id sort valueAge =>
    change valueAge = 0 at leaf
    subst leaf
    simp only [walkStep, walkOf, step, List.getElem?_map]
    cases s.holes[id]? with
    | none => rfl
    | some h =>
      obtain ⟨age, holeSort, filled, gave⟩ := h
      cases filled <;> cases gave <;> by_cases same : holeSort = sort <;>
        simp [walkOf, binding, same, consume_live, consume_moved, List.map_set]
  | giveUp id =>
    simp only [walkStep, walkOf, step, List.getElem?_map]
    cases s.holes[id]? with
    | none => rfl
    | some h =>
      obtain ⟨age, holeSort, filled, gave⟩ := h
      cases filled <;> cases gave <;>
        simp [walkOf, binding, consume_live, consume_moved, List.map_set]
  | failScope =>
    obtain ⟨holes, depth⟩ := s
    have same : (fun h : Hole =>
          !owed (binding h).own || decide ((binding h).scope ≠ depth)) =
        fun h => h.filled || decide (h.gave ≠ .no) || decide (h.age ≠ depth) := by
      funext ⟨age, sort, filled, gave⟩
      cases filled <;> cases gave <;> simp [binding, owed_live, owed_moved]
    have all : (holes.map binding).all (fun b => !owed b.own || decide (b.scope ≠ depth)) =
        holes.all fun h => h.filled || decide (h.gave ≠ .no) || decide (h.age ≠ depth) := by
      rw [List.all_map, ← same]
      rfl
    rw [show walkOf ⟨holes, depth⟩ = ⟨holes.map binding, depth⟩ from rfl]
    dsimp only [walkStep, step]
    rw [all]
    by_cases done : 0 < depth ∧
        (holes.all fun h => h.filled || decide (h.gave ≠ .no) || decide (h.age ≠ depth)) = true
    · rw [ite_eq_left done, ite_eq_left done]
      refine congrArg (fun bindings => some (⟨bindings, depth - 1⟩ : Walk)) ?_
      change (holes.map binding).map _ = (holes.map (Hole.release depth)).map binding
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun h member => ?_
      have consumed := List.all_eq_true.mp done.2 h member
      obtain ⟨age, sort, filled, gave⟩ := h
      by_cases here : age = depth
      · cases filled <;> cases gave <;> simp [binding, Hole.release, here] at consumed ⊢
      · simp [binding, Hole.release, here]
    · rw [ite_eq_right done, ite_eq_right done]
      rfl

theorem walkRun_exact (s : Ctx) (ops : List HoleOp) (leaf : ∀ op ∈ ops, LeafFree op) :
    walkRun (walkOf s) ops = (run s ops).map walkOf := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [walkRun, run, walkStep_exact s op (leaf op (by simp))]
    cases step s op with
    | none => rfl
    | some t => exact ih t fun o member => leaf o (by simp [member])

/-- The walk accepts exactly the leaf-free traces that the rules accept. -/
theorem accepts_iff (ops : List HoleOp) (leaf : ∀ op ∈ ops, LeafFree op) :
    (walkRun ⟨[], 0⟩ ops).isSome = (run ⟨[], 0⟩ ops).isSome := by
  have exact := walkRun_exact ⟨[], 0⟩ ops leaf
  change walkRun ⟨[], 0⟩ ops = _ at exact
  rw [exact, Option.isSome_map]

/-- A trace the walk accepts is one the rules accept, reaching the same
bindings. -/
theorem accepted_by_rules (ops : List HoleOp) (leaf : ∀ op ∈ ops, LeafFree op) (w : Walk)
    (accepted : walkRun ⟨[], 0⟩ ops = some w) :
    ∃ s, run ⟨[], 0⟩ ops = some s ∧ walkOf s = w := by
  have exact := walkRun_exact ⟨[], 0⟩ ops leaf
  change walkRun ⟨[], 0⟩ ops = _ at exact
  rw [accepted] at exact
  exact Option.map_eq_some_iff.mp exact.symm

/-- When the walk lets a block return its value, every hole of that block which
was not dropped with a failed block reads back whole. -/
theorem accepted_block_reads (ops : List HoleOp) (leaf : ∀ op ∈ ops, LeafFree op)
    (w w' : Walk) (accepted : walkRun ⟨[], 0⟩ ops = some w)
    (closes : walkStep w .closeScope = some w') :
    ∃ s, run ⟨[], 0⟩ ops = some s ∧ ∀ (i : Nat) (h : Hole), s.holes[i]? = some h →
      h.age = s.depth → h.gave ≠ .released →
      ∃ v, readBack (exec [] ops) (s.holes.length + 1) i = some v ∧ v.AllLe s.depth := by
  obtain ⟨s, ran, rfl⟩ := accepted_by_rules ops leaf w accepted
  refine ⟨s, ran, fun i h found here kept => ?_⟩
  rw [walkStep_exact s .closeScope trivial] at closes
  obtain ⟨s', closed, _⟩ := Option.map_eq_some_iff.mp closes
  exact closed_block_reads ops s s' i h ran closed found here kept

/-- After the outermost block no hole binding is owed, wherever the program
carried the hole. -/
theorem accepted_owes_nothing (ops : List HoleOp) (leaf : ∀ op ∈ ops, LeafFree op)
    (w : Walk) (accepted : walkRun ⟨[], 0⟩ ops = some w) (outside : w.depth = 0) :
    ∀ b ∈ w.bindings, 0 < b.scope → owed b.own = false := by
  obtain ⟨s, ran, rfl⟩ := accepted_by_rules ops leaf w accepted
  intro b member inner
  obtain ⟨h, held, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, found⟩ := List.getElem?_of_mem held
  have done := no_hole_outlives_its_block ops s ran outside i h found inner
  obtain ⟨age, sort, filled, gave⟩ := h
  cases filled <;> cases gave <;> simp [binding, owed_moved] at done ⊢

end Vesper.HoleCorrespondence
