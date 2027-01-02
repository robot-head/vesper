import GhostExtracted

/-!
The module `GhostExtracted` extracts the call-target and slot decisions,
call recording, local-receiver and reachability checks, body screening,
arbitrary-depth call-graph totality walk, wrapper/transfer stripping, and AST
runtime projections from `vesper-check-diagnostics`. The proofs below connect
those extracted definitions to the call-tree budget, expansion termination,
runtime-argument relevance, and trace/stream preservation theorems. Surface
parsing, type-annotation synthesis, and machine code generation remain outside
this correspondence.
-/
namespace Vesper.GhostCorrespondence

structure Site where
  owner : UInt32
  erased : Bool
  named : Bool
  shadowed : Bool
  target : UInt32
  aliasId : UInt32
  intrinsic : Bool
  method : Bool

def classify (s : Site) (absent : UInt32) :=
  proof_target s.named s.shadowed s.target s.aliasId absent s.intrinsic s.method

def Builtin (s : Site) (absent : UInt32) : Prop :=
  s.named = true ∧ s.shadowed = false ∧ s.target = absent ∧ s.intrinsic = true

def Resolved (s : Site) (absent : UInt32) : Prop :=
  s.target ≠ absent ∧
    ((s.named = true ∧ (s.shadowed = false ∨ s.aliasId = s.target)) ∨
      (s.named = false ∧ s.method = true))

theorem emitted_target (s : Site) (absent : UInt32) :
    (classify s absent = .CheckedIntrinsic ↔ Builtin s absent) ∧
    (classify s absent = .CheckedCallee ↔ Resolved s absent) := by
  simp [classify, proof_target, Builtin, Resolved, Id.run, pure]
  grind

theorem shadowed_call (s : Site) (absent : UInt32) (named : s.named = true)
    (shadow : s.shadowed = true) (checked : classify s absent ≠ .UnprovedCall) :
    s.aliasId = s.target ∧ s.target ≠ absent := by
  obtain ⟨hb, hc⟩ := emitted_target s absent
  cases h : classify s absent with
  | CheckedIntrinsic => exact absurd (hb.mp h).2.1 (by simp [shadow])
  | CheckedCallee => simp [Resolved, named, shadow] at hc; exact (hc.mp h).symm
  | UnprovedCall => exact absurd h checked

structure Header where
  body : UInt32
  tail : UInt32
  effects : UInt64

def Header.pureRow (h : Header) (absent : UInt32) : Prop :=
  h.body ≠ absent ∧ h.tail = absent ∧ h.effects = 0

def enter (active : List UInt32) (id absent : UInt32) (h : Header) :=
  proof_step (active.contains id) (proof_header h.body absent h.tail h.effects)

theorem emitted_entry (active : List UInt32) (id absent : UInt32) (h : Header) :
    enter active id absent h = true ↔ id ∉ active ∧ h.pureRow absent := by
  simp [enter, proof_step, proof_header, Header.pureRow, Id.run, pure,
    «$block_proof_step_2», «$block_proof_header_2», «$block_proof_header_5»]
  grind


structure Program where
  absent : UInt32
  headers : UInt32 → Option Header
  calls : List Site

def children (p : Program) (id : UInt32) := p.calls.filter (fun s => s.owner == id)

def roots (p : Program) := p.calls.filter Site.erased

/-- A successful depth-first check. The memo table grows only after the
whole child list has been checked. A failed signature or an unknown target
cannot complete the transition. Other compiler gates may also reject a body. -/
inductive Walk (p : Program) : List UInt32 → List UInt32 → List Site → List UInt32 → Prop where
  | done : Walk p active memo [] memo
  | builtin : classify s p.absent = .CheckedIntrinsic →
      Walk p active memo rest out → Walk p active memo (s :: rest) out
  | cached : classify s p.absent = .CheckedCallee → s.target ∈ memo →
      Walk p active memo rest out → Walk p active memo (s :: rest) out
  | fresh : classify s p.absent = .CheckedCallee → s.target ∉ memo →
      p.headers s.target = some h → enter active s.target p.absent h = true →
      Walk p (s.target :: active) memo (children p s.target) mid →
      Walk p active (s.target :: mid) rest out → Walk p active memo (s :: rest) out

/-- The size of the fully expanded call tree. All calls in untaken
branches are counted too. Repeated invocations of a shared callee each
charge for its expansion even though the checker memoizes that callee. -/
inductive Budget (p : Program) : List Site → Nat → Prop where
  | nil : Budget p [] 0
  | builtin : Builtin s p.absent → Budget p rest n → Budget p (s :: rest) (n+1)
  | call : Resolved s p.absent → p.headers s.target = some h → h.pureRow p.absent →
      Budget p (children p s.target) m → Budget p rest n → Budget p (s :: rest) (m+n+1)

def Valid (p : Program) (memo : List UInt32) : Prop :=
  ∀ id ∈ memo, ∃ h m, p.headers id = some h ∧ h.pureRow p.absent ∧ Budget p (children p id) m

theorem memo_sound (w : Walk p active memo pending out) (v : Valid p memo) :
    Valid p out ∧ ∃ n, Budget p pending n := by
  induction w with
  | done => exact ⟨v, 0, .nil⟩
  | builtin selected _ ih =>
    obtain ⟨valid, n, rest⟩ := ih v
    exact ⟨valid, _, .builtin ((emitted_target ..).1.mp selected) rest⟩
  | cached selected known _ ih =>
    obtain ⟨h, m, present, pureRow, body⟩ := v _ known
    obtain ⟨valid, n, rest⟩ := ih v
    exact ⟨valid, _, .call ((emitted_target ..).2.mp selected) present pureRow body rest⟩
  | fresh selected _ present entry _ _ ihBody ihRest =>
    have pureRow := ((emitted_entry ..).mp entry).2
    obtain ⟨valid, m, body⟩ := ihBody v
    obtain ⟨ready, n, rest⟩ := ihRest (by
      intro id mem
      rcases List.mem_cons.mp mem with e | old
      · subst id
        exact ⟨_, m, present, pureRow, body⟩
      · exact valid id old)
    exact ⟨ready, _, .call ((emitted_target ..).2.mp selected) present pureRow body rest⟩

theorem checked_budget (w : Walk p [] [] (roots p) out) : ∃ n, Budget p (roots p) n :=
  (memo_sound w (by simp [Valid])).2

theorem append_budget (a : Budget p xs m) (b : Budget p ys n) :
    Budget p (xs ++ ys) (m+n) := by
  induction a with
  | nil => simpa using b
  | builtin ok _ ih =>
    rw [List.cons_append, Nat.succ_add]
    exact .builtin ok ih
  | call ok present pureRow body _ _ ih =>
    rw [List.cons_append, Nat.succ_add, Nat.add_assoc]
    exact .call ok present pureRow body ih

theorem sublist_budget (b : Budget p xs n) (sub : List.Sublist ys xs) :
    ∃ m, m ≤ n ∧ Budget p ys m := by
  induction sub generalizing n with
  | slnil => exact ⟨0, Nat.zero_le _, .nil⟩
  | cons _ _ ih =>
    cases b with
    | builtin _ rest | call _ _ _ _ rest =>
      obtain ⟨m, h, bm⟩ := ih rest
      exact ⟨m, by omega, bm⟩
  | cons_cons _ _ ih =>
    cases b with
    | builtin ok rest =>
      obtain ⟨m, h, bm⟩ := ih rest
      exact ⟨m+1, by omega, .builtin ok bm⟩
    | call ok present pureRow body rest =>
      obtain ⟨m, h, bm⟩ := ih rest
      refine ⟨_, ?_, .call ok present pureRow body bm⟩
      omega


theorem perm_budget (perm : List.Perm xs ys) (b : Budget p xs n) : Budget p ys n := by
  induction perm generalizing n with
  | nil => exact b
  | cons _ _ ih =>
    cases b with
    | builtin hb rest => exact .builtin hb (ih rest)
    | call hc header pureRow body rest => exact .call hc header pureRow body (ih rest)
  | swap =>
    cases b with
    | builtin hb rest =>
      cases rest with
      | builtin hb' tail => exact .builtin hb' (.builtin hb tail)
      | call hc header pureRow body tail =>
        have swapped := Budget.call hc header pureRow body (.builtin hb tail)
        exact swapped
    | call hc header pureRow body rest =>
      cases rest with
      | builtin hb tail => exact .builtin hb (.call hc header pureRow body tail)
      | call hc' header' pureRow' body' tail =>
        have swap := Budget.call hc' header' pureRow' body' (.call hc header pureRow body tail)
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using swap
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ b)

/-- One ghost call expansion. A branch can omit calls and operand evaluation
can reorder the selected calls. Occurrences, including duplicates, are
tracked separately. No assumption of termination is part of this relation. -/
inductive Expand (p : Program) : List Site → List Site → Prop where
  | builtin : Builtin s p.absent → Expand p rest (s :: rest)
  | call : Resolved s p.absent → List.Sublist selected (children p s.target) →
      List.Perm selected actual → Expand p (actual ++ rest) (s :: rest)

theorem expand_decreases (step : Expand p next pending) (b : Budget p pending n) :
    ∃ m, m < n ∧ Budget p next m := by
  cases step with
  | builtin built =>
    cases b with
    | builtin _ rest => exact ⟨_, Nat.lt_succ_self _, rest⟩
    | call ok _ _ _ _ => exact absurd built.2.2.1 ok.1
  | call ok sub perm =>
    cases b with
    | builtin built _ => exact absurd built.2.2.1 ok.1
    | call _ _ _ body rest =>
      obtain ⟨k, h, small⟩ := sublist_budget body sub
      refine ⟨_, ?_, append_budget (perm_budget perm small) rest⟩
      omega

theorem budget_accessible (b : Budget p pending n) : Acc (Expand p) pending := by
  induction n using Nat.strongRecOn generalizing pending with
  | ind _ ih =>
    constructor
    intro next step
    obtain ⟨m, smaller, b'⟩ := expand_decreases step b
    exact ih m smaller b'

theorem checked_termination (w : Walk p [] [] (roots p) out)
    (sub : List.Sublist selected (roots p)) (perm : List.Perm selected actual) :
    Acc (Expand p) actual := by
  obtain ⟨_, b⟩ := checked_budget w
  obtain ⟨_, _, small⟩ := sublist_budget b sub
  exact budget_accessible (perm_budget perm small)


/-- A runtime loop or several visits to a shared expression may schedule a
root more than once. The bound applies to any finite such schedule. -/
theorem scheduled_budget (w : Walk p [] [] (roots p) out)
    (selected : ∀ s ∈ pending, s ∈ roots p) : ∃ n, Budget p pending n := by
  obtain ⟨_, b⟩ := checked_budget w
  induction pending with
  | nil => exact ⟨0, .nil⟩
  | cons s rest ih =>
    obtain ⟨_, _, one⟩ := sublist_budget b (List.singleton_sublist.mpr (selected s (by simp)))
    obtain ⟨_, tail⟩ := ih (fun t ht => selected t (List.mem_cons_of_mem _ ht))
    exact ⟨_, append_budget one tail⟩

theorem expand_progress (b : Budget p (s :: rest) n) :
    ∃ next, Expand p next (s :: rest) := by
  cases b with
  | builtin ok _ => exact ⟨_, .builtin ok⟩
  | call ok _ _ _ _ => exact ⟨_, .call ok (List.Sublist.refl _) (List.Perm.refl _)⟩

structure Slot (K : Type) where
  key : K
  actual : Bool
  formal : Bool

def checkedSlot (ghost : K → Bool) (s : Slot K) : Bool :=
  proof_argument s.actual s.formal && !runtime_leak s.actual (ghost s.key)

theorem emitted_slot (ghost : K → Bool) (s : Slot K) :
    checkedSlot ghost s = true ↔
      s.actual = s.formal ∧ (s.actual = false → ghost s.key = false) := by
  simp [checkedSlot, proof_argument, runtime_leak, Id.run, pure, «$block_runtime_leak_2»]

theorem keep_slot (b : Bool) : runtime_slot b = true ↔ b = false := by
  cases b <;> decide

def project (slots : List (Slot K)) :=
  slots.filter (fun s => runtime_slot s.actual)

/-- Independently filtering the formal list and the actual list preserves
the precise correspondence of every retained argument, including duplicates. -/
theorem aligned (slots : List (Slot K)) (ok : slots.all (checkedSlot ghost) = true) :
    project slots = slots.filter (fun s => runtime_slot s.formal) := by
  apply List.filter_congr
  intro s hs
  rw [((emitted_slot ghost s).mp (List.all_eq_true.mp ok s hs)).1]

/-- Reading only retained bindings gives the same ordered arguments as
the source call. Erased bindings have no runtime value at all. -/
def loadRuntime (ghost : K → Bool) (read : K → V) (s : Slot K) :=
  if ghost s.key then Option.none else some (read s.key)

theorem relevance (slots : List (Slot K)) (ok : slots.all (checkedSlot ghost) = true)
    (read : K → V) :
    (project slots).map (loadRuntime ghost read) =
      (slots.filter (fun s => runtime_slot s.formal)).map (fun s => some (read s.key)) := by
  rw [← aligned slots ok]
  apply List.map_congr_left
  intro s hs
  obtain ⟨mem, keep⟩ := List.mem_filter.mp hs
  have present := ((emitted_slot ghost s).mp (List.all_eq_true.mp ok s mem)).2
    ((keep_slot s.actual).mp keep)
  simp [loadRuntime, present]


/-!
Trace correspondence at the call boundary. The transition relation can be
nondeterministic or recursive. Its state S is runtime control and storage.
Ghost bindings are in the separate read environment. This interface models
the effect of the two projections on calls, without implementing primitive
expression evaluation, the ownership checker or a backend here.
-/
structure Machine (S K V A : Type) where
  slots : S → List (Slot K)
  ghost : S → K → Bool
  read : S → K → V
  schedule : S → List Site
  step : S → List (Option V) → A → S → Prop

variable {S K V A : Type} {p : Program} {m : Machine S K V A}

def sourceArgs (m : Machine S K V A) (s : S) :=
  ((m.slots s).filter (fun a => runtime_slot a.formal)).map (fun a => some (m.read s a.key))

def runtimeArgs (m : Machine S K V A) (s : S) :=
  (project (m.slots s)).map (loadRuntime (m.ghost s) (m.read s))

structure Checked (p : Program) (m : Machine S K V A) : Prop where
  walk : ∃ out, Walk p [] [] (roots p) out
  slots : ∀ s, (m.slots s).all (checkedSlot (m.ghost s)) = true
  scheduled : ∀ s, ∀ site ∈ m.schedule s, site ∈ roots p

inductive Source (p : Program) (m : Machine S K V A) : S → List Site → List A → S → Prop where
  | done : Source p m s [] [] s
  | ghost : Expand p next pending → Source p m s next actions t → Source p m s pending actions t
  | call : m.step s (sourceArgs m s) a mid → Source p m mid (m.schedule mid) actions t →
      Source p m s [] (a :: actions) t

inductive Runtime (m : Machine S K V A) : S → List A → S → Prop where
  | done : Runtime m s [] s
  | call : m.step s (runtimeArgs m s) a mid → Runtime m mid actions t →
      Runtime m s (a :: actions) t

theorem arguments (c : Checked p m) (s : S) : runtimeArgs m s = sourceArgs m s :=
  relevance _ (c.slots s) _

theorem drain (b : Budget p pending n) (run : Source p m s [] actions t) :
    Source p m s pending actions t := by
  induction n using Nat.strongRecOn generalizing pending with
  | ind _ ih =>
    cases pending with
    | nil => exact run
    | cons head rest =>
      obtain ⟨_, step⟩ := expand_progress b
      obtain ⟨k, lt, b'⟩ := expand_decreases step b
      exact .ghost step (ih k lt b')

theorem no_silent_divergence (c : Checked p m) (s : S) :
    Acc (Expand p) (m.schedule s) := by
  obtain ⟨_, walk⟩ := c.walk
  obtain ⟨_, b⟩ := scheduled_budget walk (c.scheduled s)
  exact budget_accessible b

theorem trace_equivalence (c : Checked p m) (s t : S) (actions : List A) :
    Source p m s (m.schedule s) actions t ↔ Runtime m s actions t := by
  have erase {state pending trace last} (run : Source p m state pending trace last) :
      Runtime m state trace last := by
    induction run with
    | done => exact .done
    | ghost _ _ ih => exact ih
    | call step _ ih => exact .call (by rwa [arguments c]) ih
  refine ⟨erase, ?_⟩
  obtain ⟨_, walk⟩ := c.walk
  have lift (state : S) {trace last} (run : Source p m state [] trace last) :
      Source p m state (m.schedule state) trace last := by
    obtain ⟨_, b⟩ := scheduled_budget walk (c.scheduled state)
    exact drain b run
  intro run
  induction run with
  | done => exact lift _ .done
  | call step _ ih => exact lift _ (.call (by rwa [← arguments c]) ih)

/-! ## Changing proof inputs

A runtime call retains an ordered list of keys. It can read the same key
more than once. We compare two checked programs even when their proof
arguments, call graphs and schedules have different sizes. -/

/-- The actual keys, with repetitions, that survive the extracted filter. -/
def retained (m : Machine S K V A) (s : S) : List K :=
  (project (m.slots s)).map Slot.key

theorem retained_arguments (c : Checked p m) (s : S) :
    runtimeArgs m s = (retained m s).map (fun k => some (m.read s k)) := by
  rw [arguments c]
  simp [retained, sourceArgs, aligned _ (c.slots s)]

/-- Only the selected inputs must agree. Both executions use the same
observable step relation. Its internal choice may be nondeterministic. -/
structure SameRuntime (m r : Machine S K V A) : Prop where
  keys : ∀ s, retained m s = retained r s
  inputs : ∀ s, ∀ key ∈ retained m s, m.read s key = r.read s key
  step : ∀ s args a t, m.step s args a t ↔ r.step s args a t

variable {r : Machine S K V A} {q : Program}

theorem same_arguments (left : Checked p m) (right : Checked q r)
    (same : SameRuntime m r) (s : S) : runtimeArgs m s = runtimeArgs r s := by
  rw [retained_arguments left, retained_arguments right, ← same.keys s]
  exact List.map_congr_left fun key h => congrArg some (same.inputs s key h)

/-- Changing erased inputs and scheduled proofs preserves every finite
trace and its final state in both directions, including the empty trace. -/
theorem same_traces (left : Checked p m) (right : Checked q r)
    (same : SameRuntime m r) (s t : S) (actions : List A) :
    Source p m s (m.schedule s) actions t ↔ Source q r s (r.schedule s) actions t := by
  rw [trace_equivalence left, trace_equivalence right]
  constructor
  · intro run
    induction run with
    | done => exact .done
    | call step _ ih =>
      rw [same_arguments left right same] at step
      exact .call ((same.step _ _ _ _).mp step) ih
  · intro run
    induction run with
    | done => exact .done
    | call step _ ih =>
      rw [← same_arguments left right same] at step
      exact .call ((same.step _ _ _ _).mpr step) ih

/-- A finite prefix of the proof work at one call boundary. -/
inductive Expansions (p : Program) : List Site → Nat → List Site → Prop where
  | done : Expansions p pending 0 pending
  | next : Expand p mid pending → Expansions p mid k rest →
      Expansions p pending (k + 1) rest

theorem prefix_budget (steps : Expansions p pending used rest) (b : Budget p pending n) :
    ∃ remaining, Budget p rest remaining ∧ used + remaining ≤ n := by
  induction steps generalizing n with
  | done => exact ⟨n, b, by omega⟩
  | next step _ ih =>
    obtain ⟨_, _, budget⟩ := expand_decreases step b
    obtain ⟨_, valid, _⟩ := ih budget
    exact ⟨_, valid, by omega⟩

theorem finish_expansions (b : Budget p pending n) :
    ∃ used, Expansions p pending used [] ∧ used ≤ n := by
  induction n using Nat.strongRecOn generalizing pending with
  | ind _ ih =>
    cases pending with
    | nil => exact ⟨0, .done, Nat.zero_le _⟩
    | cons head rest =>
      obtain ⟨_, step⟩ := expand_progress b
      obtain ⟨k, lt, budget⟩ := expand_decreases step b
      obtain ⟨used, run, _⟩ := ih k lt budget
      exact ⟨used + 1, .next step run, by omega⟩

/-- The bound at a given state works for every choice of expansion order,
even after following an arbitrary prefix of the proof work. -/
theorem bounded_schedule (c : Checked p m) (s : S) :
    ∃ bound, ∀ {used rest}, Expansions p (m.schedule s) used rest →
      ∃ more, Expansions p rest more [] ∧ used + more ≤ bound := by
  obtain ⟨_, walk⟩ := c.walk
  obtain ⟨n, b⟩ := scheduled_budget walk (c.scheduled s)
  refine ⟨n, ?_⟩
  intro used rest steps
  obtain ⟨_, remaining, _⟩ := prefix_budget steps b
  obtain ⟨more, run, _⟩ := finish_expansions remaining
  exact ⟨more, run, by omega⟩

/-- A single infinite execution with the given states and observations.
Each gap between observations can take a different amount of proof work.
No common bound on the entire stream is assumed. -/
def SourceStream (p : Program) (m : Machine S K V A) (states : Nat → S) (events : Nat → A) : Prop :=
  ∃ cost : Nat → Nat, ∀ i,
    Expansions p (m.schedule (states i)) (cost i) [] ∧
    m.step (states i) (sourceArgs m (states i)) (events i) (states (i + 1))

theorem stream_equivalence (c : Checked p m) (states : Nat → S) (events : Nat → A) :
    SourceStream p m states events ↔
      ∀ i, m.step (states i) (runtimeArgs m (states i)) (events i) (states (i + 1)) := by
  constructor
  · rintro ⟨cost, run⟩ i
    rw [arguments c]
    exact (run i).2
  · intro run
    have finish (i : Nat) : ∃ k, Expansions p (m.schedule (states i)) k [] := by
      obtain ⟨_, bound⟩ := bounded_schedule c (states i)
      obtain ⟨k, steps, _⟩ := bound .done
      exact ⟨k, steps⟩
    exact ⟨fun i => Classical.choose (finish i), fun i =>
      ⟨Classical.choose_spec (finish i), by rw [← arguments c]; exact run i⟩⟩

theorem same_streams (left : Checked p m) (right : Checked q r)
    (same : SameRuntime m r) (states : Nat → S) (events : Nat → A) :
    SourceStream p m states events ↔ SourceStream q r states events := by
  rw [stream_equivalence left, stream_equivalence right]
  exact forall_congr' fun i => by
    rw [same_arguments left right same]
    exact same.step _ _ _ _

/-! ## Source-extracted ghost analysis and runtime projections -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

def widenIndex (id : UInt32) : Nat := (UInt64.ofInt (Int.ofNat id.toNat)).toNat

private theorem widenIndex_eq (id : UInt32) : widenIndex id = id.toNat := by
  have hi := id.toNat_lt
  simp [widenIndex, UInt64.ofInt]
  omega

private theorem uint64_add_one_toNat {i bound : UInt64} (hlt : i < bound) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.lt_iff_toNat_lt] at hlt
  have hb := bound.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
  · simp [UInt64.toNat_one]
  · simp [UInt64.toNat_one]; omega

private theorem uint64_toNat_ofNat_eq {n : Nat} (h : n < 2^64) :
    (Nat.toUInt64 n).toNat = n := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt h]

private theorem uint64_mul_two_toNat {j : UInt64} (h : j.toNat < 2^31) :
    (j * 2).toNat = 2 * j.toNat := by
  rw [UInt64.toNat_mul]
  change (j.toNat * 2) % 2^64 = 2 * j.toNat
  omega

private theorem list_len_lt (a : Ast) (list : UInt32) : (list_len a list).toNat < 2^32 := by
  simp only [list_len, «$block_list_len_0», «$block_list_len_1», «$block_list_len_2»,
    «$block_list_len_3», Id.run, pure]
  cases h : a.lists[(UInt64.ofInt (Int.ofNat list.toNat)).toNat]? with
  | none => decide
  | some r =>
    have hr := r.len.toNat_lt
    simp [UInt64.ofInt]
    omega

private theorem div_two_toNat (x : UInt64) : (x / 2).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_div]
  rfl

private theorem proof_step_eq (active pure : Bool) :
    proof_step active pure = (!active && pure) := by
  cases active <;> cases pure <;> rfl

private theorem runtime_slot_eq (b : Bool) : runtime_slot b = !b := by
  cases b <;> decide

private theorem bind_some_eq {α β : Type} (x : α) (f : α → Option β) :
    (do let y ← (some x : Option α); f y) = f x := rfl

private theorem option_bind_some_inv {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_diverge_none {α : Type} :
    (VesperDiverge.diverge : Option α) = Option.none := rfl

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.toNat_inj.mp h

private theorem n32_toNat_eq {i : UInt64} (h : i.toNat < 2^32) :
    (n32 i).toNat = i.toNat := by
  simp only [n32, «$block_n32_0», Id.run, pure, UInt32.ofInt, UInt32.toNat_ofNat]
  have hlt : i.toNat < 4294967296 := h
  have hmod : (Int.ofNat i.toNat % (2^32 : Int)) = Int.ofNat i.toNat := by
    rw [show (2^32 : Int) = Int.ofNat 4294967296 by decide]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
  rw [hmod]
  simpa [Int.toNat_natCast] using Nat.mod_eq_of_lt hlt

def siteOfCall (c : ProofCall) : Site :=
  match c.kind with
  | .CheckedIntrinsic => ⟨c.owner, c.erased, true, false, Vesper.none, Vesper.none, true, false⟩
  | .CheckedCallee => ⟨c.owner, c.erased, true, false, c.target, c.target, false, false⟩
  | .UnprovedCall => ⟨c.owner, c.erased, false, false, Vesper.none, Vesper.none, false, false⟩

private theorem classify_siteOfCall_intrinsic (c : ProofCall) (hk : c.kind = .CheckedIntrinsic) :
    classify (siteOfCall c) Vesper.none = .CheckedIntrinsic := by
  simp [siteOfCall, hk, classify, proof_target, Id.run, pure]

private theorem classify_siteOfCall_callee (c : ProofCall) (hk : c.kind = .CheckedCallee)
    (hne : c.target ≠ Vesper.none) :
    classify (siteOfCall c) Vesper.none = .CheckedCallee := by
  have hb : (c.target != Vesper.none) = true := bne_iff_ne.mpr hne
  simp [siteOfCall, hk, classify, proof_target, Id.run, pure, hb]

def astHeader (a : Ast) (id : UInt32) : Header :=
  let f := fn_node a id
  match a.effects[widenIndex f.effects]? with
  | some row => ⟨f.body, row.tail, list_len a row.instances⟩
  | Option.none => ⟨f.body, Vesper.none, 0⟩

def astProgram (a : Ast) (calls : Array ProofCall) : Program where
  absent := Vesper.none
  headers id := if widenIndex id < a.fns.size then some (astHeader a id) else Option.none
  calls := calls.toList.map siteOfCall

theorem pure_signature_exact (a : Ast) (id : UInt32) :
    pure_signature a id =
      proof_header (astHeader a id).body Vesper.none (astHeader a id).tail (astHeader a id).effects ∧
    (pure_signature a id = true ↔ (astHeader a id).pureRow Vesper.none) := by
  have h1 : pure_signature a id =
      proof_header (astHeader a id).body Vesper.none (astHeader a id).tail (astHeader a id).effects := by
    simp only [pure_signature, «$block_pure_signature_0», «$block_pure_signature_1»,
      «$block_pure_signature_2», «$block_pure_signature_3», astHeader, widenIndex, Id.run, pure]
    cases a.effects[(UInt64.ofInt (Int.ofNat (fn_node a id).effects.toNat)).toNat]? with
    | none => rfl
    | some row => rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [proof_header, Header.pureRow, «$block_proof_header_0», «$block_proof_header_1»,
    «$block_proof_header_2», «$block_proof_header_3», «$block_proof_header_4»,
    «$block_proof_header_5», «$block_proof_header_6», Id.run, pure]
  grind

def fieldChain (a : Ast) : Nat → ExprNode → Option ExprNode
  | 0, x => if x.kind == ex_field then Option.none else some x
  | d + 1, x => if x.kind == ex_field then fieldChain a d (expr_at a x.a) else some x

private theorem fieldChain_loop (a : Ast) (d extra : Nat) (x leaf : ExprNode)
    (h : fieldChain a d x = some leaf) :
    «$block_receiver_root_1$fuel» (m := Option) (extra + 5 + 4 * d) x a =
      some (if leaf.kind == ex_name then leaf.a else Vesper.none) := by
  induction d generalizing x extra with
  | zero =>
    simp only [fieldChain] at h
    cases hk : (x.kind == ex_field) <;> simp [hk] at h
    subst leaf
    rw [show extra + 5 + 4 * 0 = extra + 5 by omega]
    simp only [«$block_receiver_root_1$fuel», «$block_receiver_root_4$fuel»,
      «$block_receiver_root_2$fuel»]
    simp only [ex_field, «$block_ex_field_0», Id.run, pure] at hk
    simp only [hk, Bool.false_eq_true, ite_false]
    cases hk2 : (x.kind == ex_name) <;>
      (simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hk2;
       simp [«$block_receiver_root_7$fuel», «$block_receiver_root_8$fuel»,
         «$block_receiver_root_9$fuel», hk2, pure])
  | succ d ih =>
    simp only [fieldChain] at h
    cases hk : (x.kind == ex_field)
    · simp [hk] at h
      subst leaf
      rw [show extra + 5 + 4 * (d + 1) = (extra + 4 * d + 4) + 5 by omega]
      simp only [«$block_receiver_root_1$fuel», «$block_receiver_root_4$fuel»,
        «$block_receiver_root_2$fuel»]
      simp only [ex_field, «$block_ex_field_0», Id.run, pure] at hk
      simp only [hk, Bool.false_eq_true, ite_false]
      cases hk2 : (x.kind == ex_name) <;>
        (simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hk2;
         simp [«$block_receiver_root_7$fuel», «$block_receiver_root_8$fuel»,
           «$block_receiver_root_9$fuel», hk2, pure])
    · simp [hk] at h
      rw [show extra + 5 + 4 * (d + 1) = (extra + 1) + 5 + 4 * d + 3 by omega]
      simp only [«$block_receiver_root_1$fuel», «$block_receiver_root_3$fuel»,
        «$block_receiver_root_5$fuel»]
      simp only [ex_field, «$block_ex_field_0», Id.run, pure] at hk
      simp only [hk, ite_true]
      exact ih (extra + 1) (expr_at a x.a) h

theorem receiver_root_exact (a : Ast) (receiver : UInt32) (d extra : Nat) (leaf : ExprNode)
    (h : fieldChain a d (expr_at a receiver) = some leaf) :
    «receiver_root$fuel» (m := Option) (extra + 7 + 4 * d) a receiver =
      some (if leaf.kind == ex_name then leaf.a else Vesper.none) := by
  rw [show extra + 7 + 4 * d = (extra + 5 + 4 * d) + 2 by omega]
  simp only [«receiver_root$fuel», «$block_receiver_root_0$fuel»]
  exact fieldChain_loop a d extra (expr_at a receiver) leaf h

def paramScanName (a : Ast) (f : FnNode) (root : UInt32) (i : UInt64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    if (param_node a (list_at a f.params i)).name == root then false
    else paramScanName a f root (i + 1) n

private theorem local_receiver_scan (a : Ast) (f : FnNode) (root : UInt32)
    (i bound : UInt64) (n extra : Nat) (h : i.toNat + n = bound.toNat) :
    «$block_local_receiver_5$fuel» (m := Option) (extra + 3 + 5 * n) i bound f root a =
      some (paramScanName a f root i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [paramScanName, «$block_local_receiver_5$fuel», «$block_local_receiver_7$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 3 + 5 * (n + 1) = (extra + 3 + 5 * n) + 5 by omega]
    simp only [«$block_local_receiver_5$fuel», «$block_local_receiver_6$fuel»,
      «$block_local_receiver_8$fuel», «$block_local_receiver_9$fuel»,
      «$block_local_receiver_10$fuel», «$block_local_receiver_12$fuel»,
      hlt, decide_true, ite_true, paramScanName, pure]
    split
    · rfl
    · exact ih (i + 1) (by rw [hadd]; omega)

theorem local_receiver_exact (a : Ast) (owner receiver : UInt32) (d extra : Nat) (leaf : ExprNode)
    (h : fieldChain a d (expr_at a receiver) = some leaf) :
    «local_receiver$fuel» (m := Option)
      (extra + 14 + 4 * d + 5 * (list_len a (fn_node a owner).params).toNat) a owner receiver =
      some (if leaf.kind == ex_name && leaf.a != Vesper.none
        then paramScanName a (fn_node a owner) leaf.a 0 (list_len a (fn_node a owner).params).toNat
        else false) := by
  let np := (list_len a (fn_node a owner).params).toNat
  rw [show extra + 14 + 4 * d + 5 * np = ((extra + 5 * np + 5) + 7 + 4 * d) + 2 by omega]
  simp only [«local_receiver$fuel», «$block_local_receiver_0$fuel»]
  rw [receiver_root_exact a receiver d (extra + 5 * np + 5) leaf h]
  simp only [bind, Option.bind]
  cases hk : (leaf.kind == ex_name)
  · rw [show extra + 5 * np + 5 + 7 + 4 * d = (extra + 5 * np + 4 * d + 11) + 1 by omega]
    simp [hk, «$block_local_receiver_1$fuel», pure]
  · simp only [hk, ite_true, Bool.true_and]
    cases hne : (leaf.a == Vesper.none)
    · have hb : (leaf.a != Vesper.none) = true := by simp [bne, hne]
      simp only [hb, ite_true, Bool.false_eq_true, ite_false]
      rw [show extra + 5 * np + 5 + 7 + 4 * d = ((extra + 4 * d + 7) + 3 + 5 * np) + 2 by omega]
      simp only [«$block_local_receiver_2$fuel», «$block_local_receiver_3$fuel»]
      exact local_receiver_scan a (fn_node a owner) leaf.a 0 (list_len a (fn_node a owner).params)
        np (extra + 4 * d + 7) (by simp [np])
    · have hb : (leaf.a != Vesper.none) = false := by simp [bne, hne]
      rw [show extra + 5 * np + 5 + 7 + 4 * d = (extra + 5 * np + 4 * d + 11) + 1 by omega]
      simp [hb, «$block_local_receiver_1$fuel», pure]

private theorem receiver_loop_mono (f g : Nat) (a : Ast) (x : ExprNode) (res : UInt32)
    (hle : f ≤ g)
    (h : «$block_receiver_root_1$fuel» (m := Option) f x a = some res) :
    «$block_receiver_root_1$fuel» (m := Option) g x a = some res := by
  induction f using Nat.strongRecOn generalizing g x with
  | ind f ih =>
    cases f with
    | zero => simp [«$block_receiver_root_1$fuel», option_diverge_none] at h
    | succ f1 =>
      cases g with
      | zero => omega
      | succ g1 =>
        simp only [«$block_receiver_root_1$fuel»] at h ⊢
        cases hk : (x.kind == ex_field) <;>
          simp only [ex_field, «$block_ex_field_0», Id.run, pure] at hk
        · simp only [hk, Bool.false_eq_true, ite_false] at h ⊢
          cases f1 with
          | zero => simp [«$block_receiver_root_4$fuel», option_diverge_none] at h
          | succ f2 =>
            cases g1 with
            | zero => omega
            | succ g2 =>
              simp only [«$block_receiver_root_4$fuel»] at h ⊢
              cases f2 with
              | zero => simp [«$block_receiver_root_2$fuel», option_diverge_none] at h
              | succ f3 =>
                cases g2 with
                | zero => omega
                | succ g3 =>
                  simp only [«$block_receiver_root_2$fuel»] at h ⊢
                  cases hk2 : (x.kind == ex_name) <;>
                    simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hk2
                  · simp only [hk2, Bool.false_eq_true, ite_false] at h ⊢
                    cases f3 with
                    | zero => simp [«$block_receiver_root_8$fuel», option_diverge_none] at h
                    | succ f4 =>
                      cases g3 with
                      | zero => omega
                      | succ g4 =>
                        simp only [«$block_receiver_root_8$fuel»] at h ⊢
                        cases f4 with
                        | zero => simp [«$block_receiver_root_9$fuel», option_diverge_none] at h
                        | succ f5 =>
                          cases g4 with
                          | zero => omega
                          | succ g5 => simpa [«$block_receiver_root_9$fuel»] using h
                  · simp only [hk2, ite_true] at h ⊢
                    cases f3 with
                    | zero => simp [«$block_receiver_root_7$fuel», option_diverge_none] at h
                    | succ f4 =>
                      cases g3 with
                      | zero => omega
                      | succ g4 =>
                        simp only [«$block_receiver_root_7$fuel»] at h ⊢
                        cases f4 with
                        | zero => simp [«$block_receiver_root_9$fuel», option_diverge_none] at h
                        | succ f5 =>
                          cases g4 with
                          | zero => omega
                          | succ g5 => simpa [«$block_receiver_root_9$fuel»] using h
        · simp only [hk, ite_true] at h ⊢
          cases f1 with
          | zero => simp [«$block_receiver_root_3$fuel», option_diverge_none] at h
          | succ f2 =>
            cases g1 with
            | zero => omega
            | succ g2 =>
              simp only [«$block_receiver_root_3$fuel»] at h ⊢
              cases f2 with
              | zero => simp [«$block_receiver_root_5$fuel», option_diverge_none] at h
              | succ f3 =>
                cases g2 with
                | zero => omega
                | succ g3 =>
                  simp only [«$block_receiver_root_5$fuel»] at h ⊢
                  exact ih f3 (by omega) g3 (expr_at a x.a) (by omega) h

private theorem local_receiver_scan_mono (f g : Nat) (i bound : UInt64) (fn : FnNode)
    (root : UInt32) (a : Ast) (res : Bool) (hle : f ≤ g)
    (h : «$block_local_receiver_5$fuel» (m := Option) f i bound fn root a = some res) :
    «$block_local_receiver_5$fuel» (m := Option) g i bound fn root a = some res := by
  induction f using Nat.strongRecOn generalizing g i with
  | ind f ih =>
    cases f with
    | zero => simp [«$block_local_receiver_5$fuel», option_diverge_none] at h
    | succ f1 =>
      cases g with
      | zero => omega
      | succ g1 =>
        simp only [«$block_local_receiver_5$fuel»] at h ⊢
        by_cases hlt : i < bound
        · simp only [hlt, decide_true, ite_true] at h ⊢
          cases f1 with
          | zero => simp [«$block_local_receiver_6$fuel», option_diverge_none] at h
          | succ f2 =>
            cases g1 with
            | zero => omega
            | succ g2 =>
              simp only [«$block_local_receiver_6$fuel»] at h ⊢
              split at h
              · rename_i hnm; simp only [hnm, ite_true]
                cases f2 with
                | zero => simp [«$block_local_receiver_8$fuel», option_diverge_none] at h
                | succ f3 =>
                  cases g2 with
                  | zero => omega
                  | succ g3 => simpa [«$block_local_receiver_8$fuel»] using h
              · rename_i hnm; simp only [hnm, ite_false]
                cases f2 with
                | zero => simp [«$block_local_receiver_9$fuel», option_diverge_none] at h
                | succ f3 =>
                  cases g2 with
                  | zero => omega
                  | succ g3 =>
                    simp only [«$block_local_receiver_9$fuel»] at h ⊢
                    cases f3 with
                    | zero => simp [«$block_local_receiver_10$fuel», option_diverge_none] at h
                    | succ f4 =>
                      cases g3 with
                      | zero => omega
                      | succ g4 =>
                        simp only [«$block_local_receiver_10$fuel»] at h ⊢
                        cases f4 with
                        | zero => simp [«$block_local_receiver_12$fuel», option_diverge_none] at h
                        | succ f5 =>
                          cases g4 with
                          | zero => omega
                          | succ g5 =>
                            simp only [«$block_local_receiver_12$fuel»] at h ⊢
                            exact ih f5 (by omega) g5 (i + 1) (by omega) h
        · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at h ⊢
          cases f1 with
          | zero => simp [«$block_local_receiver_7$fuel», option_diverge_none] at h
          | succ f2 =>
            cases g1 with
            | zero => omega
            | succ g2 => simpa [«$block_local_receiver_7$fuel»] using h

private theorem local_receiver_mono {f g : Nat} {a : Ast} {owner recv : UInt32} {res : Bool}
    (hle : f ≤ g)
    (h : «local_receiver$fuel» (m := Option) f a owner recv = some res) :
    «local_receiver$fuel» (m := Option) g a owner recv = some res := by
  cases f with
  | zero => simp [«local_receiver$fuel», option_diverge_none] at h
  | succ f1 =>
    cases g with
    | zero => omega
    | succ g1 =>
      simp only [«local_receiver$fuel»] at h ⊢
      cases f1 with
      | zero => simp [«$block_local_receiver_0$fuel», option_diverge_none] at h
      | succ f2 =>
        cases g1 with
        | zero => omega
        | succ g2 =>
          simp only [«$block_local_receiver_0$fuel»] at h ⊢
          obtain ⟨root, hroot, hrest⟩ := option_bind_some_inv h
          have hroot' : «receiver_root$fuel» (m := Option) g2 a recv = some root := by
            cases f2 with
            | zero => simp [«receiver_root$fuel», option_diverge_none] at hroot
            | succ f3 =>
              cases g2 with
              | zero => omega
              | succ g3 =>
                simp only [«receiver_root$fuel»] at hroot ⊢
                cases f3 with
                | zero => simp [«$block_receiver_root_0$fuel», option_diverge_none] at hroot
                | succ f4 =>
                  cases g3 with
                  | zero => omega
                  | succ g4 =>
                    simp only [«$block_receiver_root_0$fuel»] at hroot ⊢
                    exact receiver_loop_mono f4 g4 a (expr_at a recv) root (by omega) hroot
          rw [hroot', bind_some_eq]
          cases hnone : (root == Vesper.none)
          · simp only [hnone, Bool.false_eq_true, ite_false] at hrest ⊢
            cases f2 with
            | zero => simp [«$block_local_receiver_2$fuel», option_diverge_none] at hrest
            | succ f3 =>
              cases g2 with
              | zero => omega
              | succ g3 =>
                simp only [«$block_local_receiver_2$fuel»] at hrest ⊢
                cases f3 with
                | zero => simp [«$block_local_receiver_3$fuel», option_diverge_none] at hrest
                | succ f4 =>
                  cases g3 with
                  | zero => omega
                  | succ g4 =>
                    simp only [«$block_local_receiver_3$fuel»] at hrest ⊢
                    exact local_receiver_scan_mono f4 g4 0 (list_len a (fn_node a owner).params)
                      (fn_node a owner) root a res (by omega) hrest
          · simp only [hnone, ite_true] at hrest ⊢
            cases f2 with
            | zero => simp [«$block_local_receiver_1$fuel», option_diverge_none] at hrest
            | succ f3 =>
              cases g2 with
              | zero => omega
              | succ g3 => simpa [«$block_local_receiver_1$fuel»] using hrest

theorem emitted_record_call (a : Ast) (owner site : UInt32) (target : ExprNode)
    (name : UInt32) (local_bound : Bool) (id alias : UInt32) (receiver : UInt64)
    (is_intrinsic is_mutator root_is_ghost is_pure_method is_ctor ghost : Bool)
    (proof_calls : Array ProofCall) (lfuel extra : Nat) (isLocal : Bool)
    (hlocal : «local_receiver$fuel» (m := Option) lfuel a owner target.a = some isLocal) :
    let method := if target.kind == ex_field then target.b else Vesper.none
    let ownedWrite := (method != Vesper.none) && is_mutator && isLocal && (!ghost || root_is_ghost)
    let baseKind := proof_target (target.kind == ex_name) local_bound id alias Vesper.none is_intrinsic (receiver != 0)
    let expectedKind := if id == Vesper.none && (is_pure_method || ownedWrite || is_ctor)
      then .CheckedIntrinsic else baseKind
    «record_proof_call$fuel» (m := Option) (lfuel + extra + 20)
      a owner site target name local_bound id alias receiver
      is_intrinsic is_mutator root_is_ghost is_pure_method is_ctor ghost proof_calls =
      some ((), proof_calls.push ⟨owner, site, id, expectedKind, ghost⟩) := by
  dsimp only
  have hloc' : «local_receiver$fuel» (m := Option) (lfuel + extra + 13) a owner target.a = some isLocal :=
    local_receiver_mono (by omega) hlocal
  simp only [«record_proof_call$fuel», «$block_record_proof_call_0$fuel»,
    «$block_record_proof_call_1$fuel», «$block_record_proof_call_2$fuel»,
    «$block_record_proof_call_3$fuel», «$block_record_proof_call_4$fuel»,
    «$block_record_proof_call_5$fuel», «$block_record_proof_call_6$fuel»,
    «$block_record_proof_call_7$fuel», «$block_record_proof_call_8$fuel»,
    «$block_record_proof_call_9$fuel», «$block_record_proof_call_10$fuel»,
    «$block_record_proof_call_11$fuel», «$block_record_proof_call_12$fuel»,
    «$block_record_proof_call_13$fuel», «$block_record_proof_call_14$fuel»,
    «$block_record_proof_call_15$fuel», «$block_record_proof_call_16$fuel»,
    «$block_record_proof_call_17$fuel», «$block_record_proof_call_18$fuel»,
    «$block_record_proof_call_19$fuel», «$block_record_proof_call_20$fuel»,
    «$block_record_proof_call_21$fuel», «$block_record_proof_call_22$fuel»,
    «$block_record_proof_call_23$fuel», «$block_record_proof_call_24$fuel»,
    «$block_record_proof_call_25$fuel», «$block_record_proof_call_26$fuel»,
    «$block_record_proof_call_27$fuel»]
  cases hk7 : (target.kind == ex_field) <;> cases hmut : is_mutator <;> cases hb : (target.b != Vesper.none)
  all_goals simp only [ex_field, «$block_ex_field_0», Id.run, pure] at hk7
  all_goals simp only [hk7, hmut, hb, ex_name, «$block_ex_name_0», Id.run, Bool.false_eq_true, ite_false, ite_true,
    show (Vesper.none != Vesper.none) = false by decide, hloc', bind_some_eq, pure]
  all_goals cases hghost : ghost <;> cases hroot : root_is_ghost <;>
    cases hpm : is_pure_method <;> cases hctor : is_ctor <;>
    cases hid : (id == Vesper.none) <;> cases hloc : isLocal <;>
    simp [hghost, hroot, hpm, hctor, hid, hloc]

def hasRuntimeMutParam (a : Ast) (f : FnNode) (i : UInt64) : Nat → Bool
  | 0 => false
  | n + 1 =>
    let p := param_node a (list_at a f.params i)
    if (p.pass == pass_inout || p.pass == pass_out) && !erased a p.ty then true
    else hasRuntimeMutParam a f (i + 1) n

private theorem ghost_result_scan (a : Ast) (f : FnNode) (i bound : UInt64) (n extra : Nat)
    (h : i.toNat + n = bound.toNat) :
    «$block_ghost_result_of_runtime_12$fuel» (m := Option) (extra + 3 + 9 * n) i bound f a =
      some (hasRuntimeMutParam a f i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [hasRuntimeMutParam, «$block_ghost_result_of_runtime_12$fuel»,
      «$block_ghost_result_of_runtime_14$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 3 + 9 * (n + 1) = (extra + 3 + 9 * n) + 9 by omega]
    simp only [«$block_ghost_result_of_runtime_12$fuel», «$block_ghost_result_of_runtime_13$fuel»,
      «$block_ghost_result_of_runtime_15$fuel», «$block_ghost_result_of_runtime_16$fuel»,
      «$block_ghost_result_of_runtime_17$fuel», «$block_ghost_result_of_runtime_18$fuel»,
      «$block_ghost_result_of_runtime_19$fuel», «$block_ghost_result_of_runtime_20$fuel»,
      «$block_ghost_result_of_runtime_21$fuel», «$block_ghost_result_of_runtime_22$fuel»,
      «$block_ghost_result_of_runtime_23$fuel», «$block_ghost_result_of_runtime_25$fuel»,
      hlt, decide_true, ite_true, hasRuntimeMutParam, pure]
    cases hp1 : ((param_node a (list_at a f.params i)).pass == pass_inout) <;>
      cases hp3 : ((param_node a (list_at a f.params i)).pass == pass_out) <;>
      cases her : erased a (param_node a (list_at a f.params i)).ty
    all_goals simp only [pass_inout, «$block_pass_inout_0», pass_out, «$block_pass_out_0», Id.run, pure] at hp1 hp3
    all_goals simp only [hp1, hp3, her, Bool.true_or, Bool.false_or, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    all_goals try exact ih (i + 1) (by rw [hadd]; omega)

theorem ghost_result_runtime_exact (a : Ast) (id : UInt32) (extra : Nat) :
    let f := fn_node a id
    «ghost_result_of_runtime$fuel» (m := Option)
      (extra + 14 + 9 * (list_len a f.params).toNat) a id =
      some (if f.body == Vesper.none || !erased a f.result then false
        else if !pure_signature a id then true
        else hasRuntimeMutParam a f 0 (list_len a f.params).toNat) := by
  dsimp only
  let np := (list_len a (fn_node a id).params).toNat
  rw [show extra + 14 + 9 * np = (extra + 9 * np + 3) + 11 by omega]
  simp only [«ghost_result_of_runtime$fuel», «$block_ghost_result_of_runtime_0$fuel»,
    «$block_ghost_result_of_runtime_1$fuel», «$block_ghost_result_of_runtime_2$fuel»,
    «$block_ghost_result_of_runtime_3$fuel», «$block_ghost_result_of_runtime_4$fuel»,
    «$block_ghost_result_of_runtime_5$fuel», «$block_ghost_result_of_runtime_6$fuel»,
    «$block_ghost_result_of_runtime_8$fuel», «$block_ghost_result_of_runtime_9$fuel»,
    «$block_ghost_result_of_runtime_10$fuel», pure]
  cases hbody : ((fn_node a id).body == Vesper.none) <;>
    cases her : erased a (fn_node a id).result <;>
    cases hpure : pure_signature a id
  all_goals simp only [hbody, her, hpure, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  rw [show extra + 9 * np + 6 = (extra + 3) + 3 + 9 * np by omega]
  exact ghost_result_scan a (fn_node a id) 0 (list_len a (fn_node a id).params) np (extra + 3) (by simp [np])

theorem reach_step_exact (seen : Array Bool) (reached : Array UInt32) (id : UInt32) :
    reach_one seen reached id =
      if seen[widenIndex id]? == some false
      then ((), seen.setIfInBounds (widenIndex id) true, reached.push id)
      else ((), seen, reached) := by
  simp only [reach_one, «$block_reach_one_0», «$block_reach_one_1», «$block_reach_one_2»,
    «$block_reach_one_3», widenIndex, Id.run, pure]
  by_cases h : (seen[(UInt64.ofInt (Int.ofNat id.toNat)).toNat]? == some false) = true
  · simp only [h, ite_true]
  · have hf : (seen[(UInt64.ofInt (Int.ofNat id.toNat)).toNat]? == some false) = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ite_false]

inductive ProofReachable (a : Ast) (calls : List ProofCall) : UInt32 → Prop where
  | root : c ∈ calls → c.erased = true → c.kind = .CheckedCallee →
      c.target.toNat < a.fns.size → ProofReachable a calls c.target
  | step : ProofReachable a calls owner → c ∈ calls → c.owner = owner →
      c.kind = .CheckedCallee → c.target.toNat < a.fns.size → ProofReachable a calls c.target

private theorem list_count_set_false_true (l : List Bool) (i : Nat) (hi : i < l.length)
    (hf : l[i] = false) :
    (l.set i true).count true = l.count true + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp at hf; subst hf
      simp [List.set, List.count_cons]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hf
      simp only [List.set, List.count_cons, ih i hi hf]
      omega

private theorem count_true_le_length (l : List Bool) : l.count true ≤ l.length :=
  List.count_le_length

private structure ReachInv (a : Ast) (calls : Array ProofCall)
    (seen : Array Bool) (reached : Array UInt32) : Prop where
  seen_size : seen.size = a.fns.size
  seen_count : seen.toList.count true = reached.size
  seen_iff : ∀ id : UInt32, seen[id.toNat]? = some true ↔ id ∈ reached.toList
  reached_sound : ∀ id ∈ reached.toList, ProofReachable a calls.toList id
  reached_lt : ∀ id ∈ reached.toList, id.toNat < a.fns.size

private theorem reach_inv_size_le {a : Ast} {calls : Array ProofCall}
    {seen : Array Bool} {reached : Array UInt32} (inv : ReachInv a calls seen reached) :
    reached.size ≤ a.fns.size := by
  have := count_true_le_length seen.toList
  simp [inv.seen_count, inv.seen_size] at this
  exact this

private theorem reach_one_inv {a : Ast} {calls : Array ProofCall}
    {seen : Array Bool} {reached : Array UInt32} {id : UInt32}
    (inv : ReachInv a calls seen reached) (hr : ProofReachable a calls.toList id) :
    let r := reach_one seen reached id
    ReachInv a calls r.2.1 r.2.2 ∧
      (∀ (k : Nat) (o : UInt32), reached[k]? = some o → r.2.2[k]? = some o) ∧
      (∀ x ∈ reached.toList, x ∈ r.2.2.toList) ∧
      (id.toNat < a.fns.size → id ∈ r.2.2.toList) := by
  rw [reach_step_exact, widenIndex_eq id]
  cases hget : seen[id.toNat]? with
  | none =>
    simp only [hget, show (Option.none == some false) = false by decide, Bool.false_eq_true, ite_false]
    refine ⟨inv, fun _ _ h => h, fun _ h => h, ?_⟩
    intro hlt
    have : id.toNat < seen.size := by rw [inv.seen_size]; exact hlt
    simp [this] at hget
  | some b =>
    cases b with
    | true =>
      simp only [hget, show (some true == some false) = false by decide, Bool.false_eq_true, ite_false]
      exact ⟨inv, fun _ _ h => h, fun _ h => h, fun _ => (inv.seen_iff id).mp hget⟩
    | false =>
      simp only [hget, show (some false == some false) = true by decide, ite_true]
      have hlt : id.toNat < seen.size := by
        apply Classical.byContradiction; intro hge
        have := Array.getElem?_eq_none (Nat.le_of_not_lt hge) (xs := seen)
        simp [this] at hget
      have hlen : id.toNat < seen.toList.length := by simpa using hlt
      have hfalse : seen.toList[id.toNat] = false := by
        rw [Array.getElem?_eq_getElem hlt] at hget
        simpa using Option.some.inj hget
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [inv.seen_size], ?_, ?_, ?_, ?_⟩
        · rw [Array.toList_setIfInBounds, Array.size_push, ← inv.seen_count]
          exact list_count_set_false_true seen.toList id.toNat hlen hfalse
        · intro x
          rw [Array.toList_push, List.mem_append, List.mem_singleton, ← inv.seen_iff x]
          by_cases hx : x.toNat = id.toNat
          · have hxeq : x = id := u32_eq_of_toNat_eq hx
            subst hxeq
            simp [Array.getElem?_setIfInBounds, hlt]
          · have hxne : x ≠ id := fun e => hx (congrArg UInt32.toNat e)
            have hsym : id.toNat ≠ x.toNat := fun e => hx e.symm
            simp [Array.getElem?_setIfInBounds, hx, hxne, hsym]
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with old | rfl
          · exact inv.reached_sound x old
          · exact hr
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with old | rfl
          · exact inv.reached_lt x old
          · rw [← inv.seen_size]; exact hlt
      · intro k o ho
        have hkl : k < reached.size := by
          apply Classical.byContradiction; intro hge
          have := Array.getElem?_eq_none (Nat.le_of_not_lt hge) (xs := reached)
          simp [this] at ho
        have hkne : k ≠ reached.size := by omega
        simp [Array.getElem?_push, hkne] at ho ⊢; exact ho
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inl hx
      · intro _
        rw [Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr rfl

private theorem proof_reach_bfs_inv (a : Ast) (calls : Array ProofCall)
    (hfns : a.fns.size < 2^64) (hcalls : calls.size < 2^64)
    (ff : Nat) (next : UInt64) (s : Array Bool) (r reached' : Array UInt32)
    (invr : ReachInv a calls s r)
    (hdone : ∀ (k : Nat), k < next.toNat → ∀ ow, r[k]? = some ow →
      ∀ d ∈ calls.toList, d.owner = ow → d.kind = .CheckedCallee →
        d.target.toNat < a.fns.size → d.target ∈ r.toList)
    (hbfs : «$block_proof_reach_14$fuel» (m := Option) ff s next r a calls = some reached') :
    (∀ id ∈ reached'.toList, ProofReachable a calls.toList id) ∧
    reached'.size ≤ a.fns.size ∧
    (∀ id ∈ r.toList, id ∈ reached'.toList) ∧
    (∀ ow ∈ reached'.toList, ∀ d ∈ calls.toList, d.owner = ow →
      d.kind = .CheckedCallee → d.target.toNat < a.fns.size → d.target ∈ reached'.toList) := by
  induction ff using Nat.strongRecOn generalizing next s r with
  | ind ff ihb =>
    cases ff with
    | zero => simp [«$block_proof_reach_14$fuel», option_diverge_none] at hbfs
    | succ ff1 =>
      simp only [«$block_proof_reach_14$fuel»] at hbfs
      have hrsize_lt : r.size < 2^64 := by have := reach_inv_size_le invr; omega
      by_cases hnx : next < Nat.toUInt64 r.size
      · simp only [hnx, decide_true, ite_true] at hbfs
        cases ff1 with
        | zero => simp [«$block_proof_reach_16$fuel», option_diverge_none] at hbfs
        | succ ff2 =>
          simp only [«$block_proof_reach_16$fuel»] at hbfs
          have hnx_lt : next.toNat < r.size := by
            have := UInt64.lt_iff_toNat_lt.mp hnx
            rw [uint64_toNat_ofNat_eq hrsize_lt] at this; exact this
          have hget_ow : r[next.toNat]? = some r[next.toNat] := by simp [hnx_lt]
          simp only [hget_ow, «Option::unwrap_or», «$block_Option::unwrap_or_0»,
            «$block_Option::unwrap_or_1», «$block_Option::unwrap_or_2», Id.run, pure] at hbfs
          have how_mem : r[next.toNat] ∈ r.toList :=
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget_ow)
          have hpow := invr.reached_sound r[next.toNat] how_mem
          have hnxadd := uint64_add_one_toNat hnx
          let ow := r[next.toNat]
          have scan : ∀ (fi : Nat), fi < ff2.succ →
              ∀ (j : UInt64) (s0 : Array Bool) (r0 : Array UInt32),
              ReachInv a calls s0 r0 →
              (∀ (k : Nat) (o : UInt32), r[k]? = some o → r0[k]? = some o) →
              (∀ x ∈ r.toList, x ∈ r0.toList) →
              (∀ (k : Nat), k < next.toNat → ∀ (o : UInt32), r0[k]? = some o →
                ∀ d ∈ calls.toList, d.owner = o → d.kind = .CheckedCallee →
                  d.target.toNat < a.fns.size → d.target ∈ r0.toList) →
              (∀ (k : Nat) (d : ProofCall), k < j.toNat → calls[k]? = some d →
                d.owner = ow → d.kind = .CheckedCallee → d.target.toNat < a.fns.size →
                  d.target ∈ r0.toList) →
              «$block_proof_reach_19$fuel» (m := Option) fi j (Nat.toUInt64 calls.size)
                s0 (next + 1) ow r0 a calls = some reached' →
              (∀ id ∈ reached'.toList, ProofReachable a calls.toList id) ∧
              reached'.size ≤ a.fns.size ∧
              (∀ id ∈ r.toList, id ∈ reached'.toList) ∧
              (∀ o ∈ reached'.toList, ∀ d ∈ calls.toList, d.owner = o →
                d.kind = .CheckedCallee → d.target.toNat < a.fns.size → d.target ∈ reached'.toList) := by
            intro fi
            induction fi using Nat.strongRecOn with
            | ind fi ihi =>
              intro hfi j s0 r0 inv0 hp0 hm0 hd0 hj0 hr19
              cases fi with
              | zero => simp [«$block_proof_reach_19$fuel», option_diverge_none] at hr19
              | succ fi1 =>
                simp only [«$block_proof_reach_19$fuel»] at hr19
                by_cases hltj : j < Nat.toUInt64 calls.size
                · simp only [hltj, decide_true, ite_true] at hr19
                  have hjlt : j.toNat < calls.size := by
                    rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hltj; exact hltj
                  have hjget : calls[j.toNat]? = some calls[j.toNat] := by simp [hjlt]
                  have hjadd := uint64_add_one_toNat hltj
                  let d := calls[j.toNat]
                  have hdmem : d ∈ calls.toList :=
                    Array.mem_toList_iff.mpr (Array.mem_of_getElem? hjget)
                  have step (s1 : Array Bool) (r1 : Array UInt32) (frem : Nat) (hfrem : frem < fi1)
                      (inv1 : ReachInv a calls s1 r1)
                      (hgp : ∀ (k : Nat) (o : UInt32), r0[k]? = some o → r1[k]? = some o)
                      (hm1 : ∀ x ∈ r0.toList, x ∈ r1.toList)
                      (hcur : d.owner = ow → d.kind = .CheckedCallee →
                        d.target.toNat < a.fns.size → d.target ∈ r1.toList)
                      (hr31 : «$block_proof_reach_31$fuel» (m := Option) frem j (Nat.toUInt64 calls.size)
                        s1 (next + 1) ow r1 a calls = some reached') :
                      (∀ id ∈ reached'.toList, ProofReachable a calls.toList id) ∧
                      reached'.size ≤ a.fns.size ∧
                      (∀ id ∈ r.toList, id ∈ reached'.toList) ∧
                      (∀ o ∈ reached'.toList, ∀ d' ∈ calls.toList, d'.owner = o →
                        d'.kind = .CheckedCallee → d'.target.toNat < a.fns.size → d'.target ∈ reached'.toList) := by
                    cases frem with
                    | zero => simp [«$block_proof_reach_31$fuel», option_diverge_none] at hr31
                    | succ frem1 =>
                      simp only [«$block_proof_reach_31$fuel»] at hr31
                      have hp1 : ∀ k o, r[k]? = some o → r1[k]? = some o := fun k o h => hgp k o (hp0 k o h)
                      exact ihi frem1 (by omega) (by omega) (j + 1) s1 r1 inv1 hp1
                        (fun x hx => hm1 x (hm0 x hx))
                        (fun k hk o ho d' hd' ho' hk' ht' => by
                          have hkl : k < r.size := by omega
                          have hrk := Array.getElem?_eq_getElem hkl
                          have hr1k := hp1 k r[k] hrk
                          rw [hr1k] at ho; cases ho
                          exact hm1 _ (hd0 k hk r[k] (hp0 k r[k] hrk) d' hd' ho' hk' ht'))
                        (fun k d' hk' hdk' ho' hkd' ht' => by
                          rw [hjadd] at hk'
                          by_cases hkeq : k = j.toNat
                          · subst hkeq; rw [hjget] at hdk'; cases hdk'; exact hcur ho' hkd' ht'
                          · exact hm1 _ (hj0 k d' (by omega) hdk' ho' hkd' ht'))
                        hr31
                  cases fi1 with
                  | zero => simp [«$block_proof_reach_20$fuel», option_diverge_none] at hr19
                  | succ fi2 =>
                    simp only [«$block_proof_reach_20$fuel», hjget] at hr19
                    cases fi2 with
                    | zero => simp [«$block_proof_reach_23$fuel», option_diverge_none] at hr19
                    | succ fi3 =>
                      simp only [«$block_proof_reach_23$fuel»] at hr19
                      cases how : (calls[j.toNat].owner == ow)
                      · simp only [how, Bool.false_eq_true, ite_false] at hr19
                        cases fi3 with
                        | zero => simp [«$block_proof_reach_26$fuel», option_diverge_none] at hr19
                        | succ fi4 =>
                          simp only [«$block_proof_reach_26$fuel»] at hr19
                          cases fi4 with
                          | zero => simp [«$block_proof_reach_27$fuel», option_diverge_none] at hr19
                          | succ fi5 =>
                            simp only [«$block_proof_reach_27$fuel», Bool.false_eq_true, ite_false] at hr19
                            cases fi5 with
                            | zero => simp [«$block_proof_reach_29$fuel», option_diverge_none] at hr19
                            | succ fi6 =>
                              simp only [«$block_proof_reach_29$fuel»] at hr19
                              cases fi6 with
                              | zero => simp [«$block_proof_reach_30$fuel», option_diverge_none] at hr19
                              | succ fi7 =>
                                simp only [«$block_proof_reach_30$fuel»] at hr19
                                cases fi7 with
                                | zero => simp [«$block_proof_reach_22$fuel», option_diverge_none] at hr19
                                | succ fi8 =>
                                  simp only [«$block_proof_reach_22$fuel»] at hr19
                                  exact step s0 r0 fi8 (by omega) inv0 (fun _ _ h => h) (fun _ h => h)
                                    (fun ho => by simp [d, ow, ho] at how) hr19
                      · simp only [how, ite_true] at hr19
                        have how_eq : d.owner = ow := eq_of_beq how
                        cases fi3 with
                        | zero => simp [«$block_proof_reach_25$fuel», option_diverge_none] at hr19
                        | succ fi4 =>
                          simp only [«$block_proof_reach_25$fuel»] at hr19
                          cases fi4 with
                          | zero => simp [«$block_proof_reach_27$fuel», option_diverge_none] at hr19
                          | succ fi5 =>
                            simp only [«$block_proof_reach_27$fuel»] at hr19
                            cases hdk : calls[j.toNat].kind
                            all_goals simp only [hdk,
                              show (ProofTarget.CheckedCallee == ProofTarget.CheckedCallee) = true by decide,
                              show (ProofTarget.CheckedIntrinsic == ProofTarget.CheckedCallee) = false by decide,
                              show (ProofTarget.UnprovedCall == ProofTarget.CheckedCallee) = false by decide,
                              Bool.false_eq_true, ite_false, ite_true] at hr19
                            · cases fi5 with
                              | zero => simp [«$block_proof_reach_29$fuel», option_diverge_none] at hr19
                              | succ fi6 =>
                                simp only [«$block_proof_reach_29$fuel»] at hr19
                                cases fi6 with
                                | zero => simp [«$block_proof_reach_30$fuel», option_diverge_none] at hr19
                                | succ fi7 =>
                                  simp only [«$block_proof_reach_30$fuel»] at hr19
                                  cases fi7 with
                                  | zero => simp [«$block_proof_reach_22$fuel», option_diverge_none] at hr19
                                  | succ fi8 =>
                                    simp only [«$block_proof_reach_22$fuel»] at hr19
                                    exact step s0 r0 fi8 (by omega) inv0 (fun _ _ h => h) (fun _ h => h)
                                      (by simp [d, hdk]) hr19
                            · cases fi5 with
                              | zero => simp [«$block_proof_reach_28$fuel», option_diverge_none] at hr19
                              | succ fi6 =>
                                simp only [«$block_proof_reach_28$fuel»] at hr19
                                cases fi6 with
                                | zero => simp [«$block_proof_reach_30$fuel», option_diverge_none] at hr19
                                | succ fi7 =>
                                  simp only [«$block_proof_reach_30$fuel»] at hr19
                                  cases fi7 with
                                  | zero => simp [«$block_proof_reach_22$fuel», option_diverge_none] at hr19
                                  | succ fi8 =>
                                    simp only [«$block_proof_reach_22$fuel»] at hr19
                                    by_cases ht : d.target.toNat < a.fns.size
                                    · have hri := reach_one_inv inv0 (.step hpow hdmem how_eq hdk ht)
                                      exact step (reach_one s0 r0 d.target).2.1 (reach_one s0 r0 d.target).2.2
                                        fi8 (by omega) hri.1 hri.2.1 hri.2.2.1
                                        (fun _ _ _ => hri.2.2.2 ht) hr19
                                    · have hno : reach_one s0 r0 d.target = ((), s0, r0) := by
                                        rw [reach_step_exact, widenIndex_eq d.target]
                                        have hn : s0[d.target.toNat]? = Option.none :=
                                          Array.getElem?_eq_none (by rw [inv0.seen_size]; omega)
                                        simp [hn]
                                      rw [hno] at hr19
                                      exact step s0 r0 fi8 (by omega) inv0 (fun _ _ h => h) (fun _ h => h)
                                        (fun _ _ hb => absurd hb ht) hr19
                            · cases fi5 with
                              | zero => simp [«$block_proof_reach_29$fuel», option_diverge_none] at hr19
                              | succ fi6 =>
                                simp only [«$block_proof_reach_29$fuel»] at hr19
                                cases fi6 with
                                | zero => simp [«$block_proof_reach_30$fuel», option_diverge_none] at hr19
                                | succ fi7 =>
                                  simp only [«$block_proof_reach_30$fuel»] at hr19
                                  cases fi7 with
                                  | zero => simp [«$block_proof_reach_22$fuel», option_diverge_none] at hr19
                                  | succ fi8 =>
                                    simp only [«$block_proof_reach_22$fuel»] at hr19
                                    exact step s0 r0 fi8 (by omega) inv0 (fun _ _ h => h) (fun _ h => h)
                                      (by simp [d, hdk]) hr19
                · simp only [hltj, decide_false, Bool.false_eq_true, ite_false] at hr19
                  have hjge : calls.size ≤ j.toNat := by
                    rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hltj; omega
                  cases fi1 with
                  | zero => simp [«$block_proof_reach_21$fuel», option_diverge_none] at hr19
                  | succ fi2 =>
                    simp only [«$block_proof_reach_21$fuel»] at hr19
                    cases fi2 with
                    | zero => simp [«$block_proof_reach_18$fuel», option_diverge_none] at hr19
                    | succ fi3 =>
                      simp only [«$block_proof_reach_18$fuel»] at hr19
                      have hdone1 : ∀ k, k < (next + 1).toNat → ∀ o, r0[k]? = some o →
                          ∀ d ∈ calls.toList, d.owner = o → d.kind = .CheckedCallee →
                            d.target.toNat < a.fns.size → d.target ∈ r0.toList := by
                        intro k hk o ho d hd ho' hkd' ht'
                        rw [hnxadd] at hk
                        by_cases hkeq : k = next.toNat
                        · subst hkeq
                          have hr0nx := hp0 next.toNat ow hget_ow
                          rw [hr0nx] at ho; cases ho
                          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
                          have hidx' : idx < calls.size := by simpa using hidx
                          exact hj0 idx calls[idx] (by omega) (by simp [hidx']) ho' hkd' ht'
                        · exact hd0 k (by omega) o ho d hd ho' hkd' ht'
                      obtain ⟨hs, hsz, hm, hc⟩ := ihb fi3 (by omega) (next + 1) s0 r0 inv0 hdone1 hr19
                      exact ⟨hs, hsz, fun x hx => hm x (hm0 x hx), hc⟩
          exact scan ff2 (by omega) 0 s r invr (fun _ _ h => h) (fun _ h => h) hdone (by simp) hbfs
      · simp only [hnx, decide_false, Bool.false_eq_true, ite_false] at hbfs
        have hge : r.size ≤ next.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hnx
          rw [uint64_toNat_ofNat_eq hrsize_lt] at this; omega
        cases ff1 with
        | zero => simp [«$block_proof_reach_17$fuel», option_diverge_none] at hbfs
        | succ ff2 =>
          simp only [«$block_proof_reach_17$fuel»] at hbfs
          cases ff2 with
          | zero => simp [«$block_proof_reach_15$fuel», option_diverge_none] at hbfs
          | succ ff3 =>
            simp only [«$block_proof_reach_15$fuel», pure, Option.some.injEq] at hbfs
            subst reached'
            refine ⟨invr.reached_sound, reach_inv_size_le invr, fun _ h => h, ?_⟩
            intro ow how d hd ho hk ht
            obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem how
            have hklt' : k < r.size := by simpa using hklt
            exact hdone k (by omega) r[k] (by simp [hklt']) d hd ho hk ht

private theorem proof_reach_seed_inv (fuel : Nat) (a : Ast) (calls : Array ProofCall)
    (hfns : a.fns.size < 2^64) (hcalls : calls.size < 2^64)
    (i : UInt64) (seen : Array Bool) (reached reached' : Array UInt32)
    (inv : ReachInv a calls seen reached)
    (hrun : «$block_proof_reach_1$fuel» (m := Option) fuel i (Nat.toUInt64 calls.size) seen reached a calls = some reached') :
    (∀ id ∈ reached'.toList, ProofReachable a calls.toList id) ∧
    reached'.size ≤ a.fns.size ∧
    (∀ id ∈ reached.toList, id ∈ reached'.toList) ∧
    (∀ (k : Nat) (c : ProofCall), i.toNat ≤ k → calls[k]? = some c →
      c.erased = true → c.kind = .CheckedCallee → c.target.toNat < a.fns.size → c.target ∈ reached'.toList) ∧
    (∀ owner ∈ reached'.toList, ∀ c ∈ calls.toList, c.owner = owner →
      c.kind = .CheckedCallee → c.target.toNat < a.fns.size → c.target ∈ reached'.toList) := by
  induction fuel using Nat.strongRecOn generalizing i seen reached with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [«$block_proof_reach_1$fuel», option_diverge_none] at hrun
    | succ fuel =>
      simp only [«$block_proof_reach_1$fuel»] at hrun
      by_cases hlt : i < Nat.toUInt64 calls.size
      · simp only [hlt, decide_true, ite_true] at hrun
        have hi : i.toNat < calls.size := by
          rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlt; exact hlt
        have hget : calls[i.toNat]? = some calls[i.toNat] := by simp [hi]
        have hadd := uint64_add_one_toNat hlt
        let c := calls[i.toNat]
        have hcmem : c ∈ calls.toList := by
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        have step_tail (seen1 : Array Bool) (reached1 : Array UInt32) (f1 : Nat)
            (hf1 : f1 < fuel.succ) (inv1 : ReachInv a calls seen1 reached1)
            (hmono1 : ∀ x ∈ reached.toList, x ∈ reached1.toList)
            (hcur : c.erased = true → c.kind = .CheckedCallee →
              c.target.toNat < a.fns.size → c.target ∈ reached1.toList)
            (hnext : «$block_proof_reach_13$fuel» (m := Option) f1 i (Nat.toUInt64 calls.size)
              seen1 reached1 a calls = some reached') :
            (∀ id ∈ reached'.toList, ProofReachable a calls.toList id) ∧
            reached'.size ≤ a.fns.size ∧
            (∀ id ∈ reached.toList, id ∈ reached'.toList) ∧
            (∀ (k : Nat) (d : ProofCall), i.toNat ≤ k → calls[k]? = some d →
              d.erased = true → d.kind = .CheckedCallee → d.target.toNat < a.fns.size → d.target ∈ reached'.toList) ∧
            (∀ owner ∈ reached'.toList, ∀ d ∈ calls.toList, d.owner = owner →
              d.kind = .CheckedCallee → d.target.toNat < a.fns.size → d.target ∈ reached'.toList) := by
          cases f1 with
          | zero => simp [«$block_proof_reach_13$fuel», option_diverge_none] at hnext
          | succ f2 =>
            simp only [«$block_proof_reach_13$fuel»] at hnext
            obtain ⟨hs, hsz, hm, hroots, hclosed⟩ := ih f2 (by omega) (i + 1) seen1 reached1 inv1 hnext
            refine ⟨hs, hsz, fun x hx => hm x (hmono1 x hx), ?_, hclosed⟩
            intro k d hik hdk he hk ht
            by_cases hkeq : k = i.toNat
            · subst hkeq; rw [hget] at hdk; cases hdk; exact hm _ (hcur he hk ht)
            · exact hroots k d (by rw [hadd]; omega) hdk he hk ht
        cases fuel with
        | zero => simp [«$block_proof_reach_2$fuel», option_diverge_none] at hrun
        | succ f0 =>
          simp only [«$block_proof_reach_2$fuel», hget] at hrun
          cases f0 with
          | zero => simp [«$block_proof_reach_5$fuel», option_diverge_none] at hrun
          | succ f1 =>
            simp only [«$block_proof_reach_5$fuel»] at hrun
            cases her : c.erased
            · have her' : calls[i.toNat].erased = false := her
              simp only [her', Bool.false_eq_true, ite_false] at hrun
              cases f1 with
              | zero => simp [«$block_proof_reach_8$fuel», option_diverge_none] at hrun
              | succ f2 =>
                simp only [«$block_proof_reach_8$fuel»] at hrun
                cases f2 with
                | zero => simp [«$block_proof_reach_9$fuel», option_diverge_none] at hrun
                | succ f3 =>
                  simp only [«$block_proof_reach_9$fuel», Bool.false_eq_true, ite_false] at hrun
                  cases f3 with
                  | zero => simp [«$block_proof_reach_11$fuel», option_diverge_none] at hrun
                  | succ f4 =>
                    simp only [«$block_proof_reach_11$fuel»] at hrun
                    cases f4 with
                    | zero => simp [«$block_proof_reach_12$fuel», option_diverge_none] at hrun
                    | succ f5 =>
                      simp only [«$block_proof_reach_12$fuel»] at hrun
                      cases f5 with
                      | zero => simp [«$block_proof_reach_4$fuel», option_diverge_none] at hrun
                      | succ f6 =>
                        simp only [«$block_proof_reach_4$fuel»] at hrun
                        exact step_tail seen reached f6 (by omega) inv (fun _ h => h) (by simp [c, her]) hrun
            · have her' : calls[i.toNat].erased = true := her
              simp only [her', ite_true] at hrun
              cases f1 with
              | zero => simp [«$block_proof_reach_7$fuel», option_diverge_none] at hrun
              | succ f2 =>
                simp only [«$block_proof_reach_7$fuel»] at hrun
                cases f2 with
                | zero => simp [«$block_proof_reach_9$fuel», option_diverge_none] at hrun
                | succ f3 =>
                  simp only [«$block_proof_reach_9$fuel»] at hrun
                  cases hk : calls[i.toNat].kind
                  all_goals simp only [hk,
                    show (ProofTarget.CheckedCallee == ProofTarget.CheckedCallee) = true by decide,
                    show (ProofTarget.CheckedIntrinsic == ProofTarget.CheckedCallee) = false by decide,
                    show (ProofTarget.UnprovedCall == ProofTarget.CheckedCallee) = false by decide,
                    Bool.false_eq_true, ite_false, ite_true] at hrun
                  · cases f3 with
                    | zero => simp [«$block_proof_reach_11$fuel», option_diverge_none] at hrun
                    | succ f4 =>
                      simp only [«$block_proof_reach_11$fuel»] at hrun
                      cases f4 with
                      | zero => simp [«$block_proof_reach_12$fuel», option_diverge_none] at hrun
                      | succ f5 =>
                        simp only [«$block_proof_reach_12$fuel»] at hrun
                        cases f5 with
                        | zero => simp [«$block_proof_reach_4$fuel», option_diverge_none] at hrun
                        | succ f6 =>
                          simp only [«$block_proof_reach_4$fuel»] at hrun
                          exact step_tail seen reached f6 (by omega) inv (fun _ h => h) (by simp [c, hk]) hrun
                  · cases f3 with
                    | zero => simp [«$block_proof_reach_10$fuel», option_diverge_none] at hrun
                    | succ f4 =>
                      simp only [«$block_proof_reach_10$fuel»] at hrun
                      cases f4 with
                      | zero => simp [«$block_proof_reach_12$fuel», option_diverge_none] at hrun
                      | succ f5 =>
                        simp only [«$block_proof_reach_12$fuel»] at hrun
                        cases f5 with
                        | zero => simp [«$block_proof_reach_4$fuel», option_diverge_none] at hrun
                        | succ f6 =>
                          simp only [«$block_proof_reach_4$fuel»] at hrun
                          by_cases ht : c.target.toNat < a.fns.size
                          · have hri := reach_one_inv inv (.root hcmem her hk ht)
                            exact step_tail (reach_one seen reached c.target).2.1
                              (reach_one seen reached c.target).2.2 f6 (by omega) hri.1 hri.2.2.1
                              (fun _ _ _ => hri.2.2.2 ht) hrun
                          · have hno : reach_one seen reached c.target = ((), seen, reached) := by
                              rw [reach_step_exact, widenIndex_eq c.target]
                              have hn : seen[c.target.toNat]? = Option.none :=
                                Array.getElem?_eq_none (by rw [inv.seen_size]; omega)
                              simp [hn]
                            rw [hno] at hrun
                            exact step_tail seen reached f6 (by omega) inv (fun _ h => h)
                              (fun _ _ hb => absurd hb ht) hrun
                  · cases f3 with
                    | zero => simp [«$block_proof_reach_11$fuel», option_diverge_none] at hrun
                    | succ f4 =>
                      simp only [«$block_proof_reach_11$fuel»] at hrun
                      cases f4 with
                      | zero => simp [«$block_proof_reach_12$fuel», option_diverge_none] at hrun
                      | succ f5 =>
                        simp only [«$block_proof_reach_12$fuel»] at hrun
                        cases f5 with
                        | zero => simp [«$block_proof_reach_4$fuel», option_diverge_none] at hrun
                        | succ f6 =>
                          simp only [«$block_proof_reach_4$fuel»] at hrun
                          exact step_tail seen reached f6 (by omega) inv (fun _ h => h) (by simp [c, hk]) hrun
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hrun
        have hige : calls.size ≤ i.toNat := by
          rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlt; omega
        cases fuel with
        | zero => simp [«$block_proof_reach_3$fuel», option_diverge_none] at hrun
        | succ f1 =>
          simp only [«$block_proof_reach_3$fuel»] at hrun
          obtain ⟨hs, hsz, hm, hc⟩ := proof_reach_bfs_inv a calls hfns hcalls f1 0 seen reached reached' inv (by simp) hrun
          refine ⟨hs, hsz, hm, ?_, hc⟩
          intro k d hik hdk
          have : k < calls.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hdk
          omega

private theorem proof_reach_sound_le (fuel : Nat) (a : Ast) (calls : Array ProofCall)
    (reached : Array UInt32) (hfns : a.fns.size < 2^64) (hcalls : calls.size < 2^64)
    (hrun : «proof_reach$fuel» (m := Option) fuel a calls = some reached) :
    (∀ id, id ∈ reached.toList ↔ ProofReachable a calls.toList id) ∧ reached.size ≤ a.fns.size := by
  cases fuel with
  | zero => simp [«proof_reach$fuel», option_diverge_none] at hrun
  | succ f1 =>
    simp only [«proof_reach$fuel»] at hrun
    cases f1 with
    | zero => simp [«$block_proof_reach_0$fuel», option_diverge_none] at hrun
    | succ f2 =>
      simp only [«$block_proof_reach_0$fuel»] at hrun
      have hfs := uint64_toNat_ofNat_eq hfns
      have inv0 : ReachInv a calls (Array.replicate (Nat.toUInt64 a.fns.size).toNat false) #[] := by
        refine ⟨by simp [hfs], ?_, ?_, by simp, by simp⟩
        · rw [Array.toList_replicate, List.count_replicate]; simp
        · intro id; simp [Array.getElem?_replicate]
      have hinit : (((Array.emptyWithCapacity 0 : Array Bool).extract 0 a.fns.size.toUInt64.toNat).append
          (Array.replicate (a.fns.size.toUInt64.toNat - (Array.emptyWithCapacity 0 : Array Bool).size) false)) =
          Array.replicate a.fns.size.toUInt64.toNat false := by
        simp
      rw [hinit] at hrun
      obtain ⟨hs, hsz, _, hroots, hclosed⟩ := proof_reach_seed_inv f2 a calls hfns hcalls 0
        (Array.replicate (Nat.toUInt64 a.fns.size).toNat false) #[] reached inv0 hrun
      refine ⟨fun id => ⟨hs id, fun hr => ?_⟩, hsz⟩
      induction hr with
      | root hcmem he hk ht =>
        obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem hcmem
        have hklt' : k < calls.size := by simpa using hklt
        exact hroots k calls[k] (by simp) (by simp [hklt']) he hk ht
      | step _ hcmem ho hk ht ih =>
        exact hclosed _ ih _ hcmem ho hk ht

theorem proof_reach_sound (fuel : Nat) (a : Ast) (calls : Array ProofCall)
    (reached : Array UInt32) (hfns : a.fns.size < 2^64) (hcalls : calls.size < 2^64)
    (hrun : «proof_reach$fuel» (m := Option) fuel a calls = some reached) :
    ∀ id, id ∈ reached.toList ↔ ProofReachable a calls.toList id :=
  (proof_reach_sound_le fuel a calls reached hfns hcalls hrun).1

theorem bounded_for_exact (a : Ast) (e : ExprNode) :
    bounded_for a e = true ↔ e.kind = ex_for ∧ e.b ≠ Vesper.none ∧ (expr_at a e.b).kind = ex_range := by
  simp only [bounded_for, «$block_bounded_for_0», «$block_bounded_for_1»,
    «$block_bounded_for_2», «$block_bounded_for_3», «$block_bounded_for_4»,
    «$block_bounded_for_5», «$block_bounded_for_6»,
    ex_for, «$block_ex_for_0», ex_range, «$block_ex_range_0», Id.run, pure]
  grind

private theorem local_write_scan (a : Ast) (f : FnNode) (target : ExprNode)
    (i bound : UInt64) (n extra : Nat) (h : i.toNat + n = bound.toNat) :
    «$block_body_local_write_5$fuel» (m := Option) (extra + 3 + 5 * n) i bound target a f =
      some (paramScanName a f target.a i n) := by
  induction n generalizing i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [paramScanName, «$block_body_local_write_5$fuel», «$block_body_local_write_7$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 3 + 5 * (n + 1) = (extra + 3 + 5 * n) + 5 by omega]
    simp only [«$block_body_local_write_5$fuel», «$block_body_local_write_6$fuel»,
      «$block_body_local_write_8$fuel», «$block_body_local_write_9$fuel»,
      «$block_body_local_write_10$fuel», «$block_body_local_write_12$fuel»,
      hlt, decide_true, ite_true, paramScanName, pure]
    split
    · rfl
    · exact ih (i + 1) (by rw [hadd]; omega)

theorem local_write_exact (a : Ast) (f : FnNode) (x : ExprNode) (extra : Nat) :
    «body_local_write$fuel» (m := Option)
      (extra + 7 + 5 * (list_len a f.params).toNat) a f x =
      some (if (expr_at a x.b).kind == ex_name
        then paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat
        else false) := by
  let np := (list_len a f.params).toNat
  rw [show extra + 7 + 5 * np = (extra + 3 + 5 * np) + 4 by omega]
  simp only [«body_local_write$fuel», «$block_body_local_write_0$fuel»,
    «$block_body_local_write_1$fuel», «$block_body_local_write_2$fuel»,
    «$block_body_local_write_3$fuel», bne_iff_ne, ex_name, «$block_ex_name_0», Id.run, pure]
  split
  · simp_all
  · rename_i h
    have he : (expr_at a x.b).kind = ex_name := by simpa [ex_name, «$block_ex_name_0», Id.run, pure] using h
    simp only [he, ex_name, «$block_ex_name_0», Id.run, pure, beq_self_eq_true, ite_true]
    exact local_write_scan a f (expr_at a x.b) 0 (list_len a f.params) np extra (by simp [np])

private theorem local_write_scan_false_inv (fuel : Nat) (a : Ast) (f : FnNode) (target : ExprNode)
    (i bound : UInt64) (n : Nat) (h : i.toNat + n = bound.toNat)
    (hrun : «$block_body_local_write_5$fuel» (m := Option) fuel i bound target a f = some false) :
    paramScanName a f target.a i n = false := by
  induction n generalizing fuel i with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    cases fuel with
    | zero => simp [«$block_body_local_write_5$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_body_local_write_5$fuel», hnot, decide_false, Bool.false_eq_true, ite_false] at hrun
      cases f1 <;> simp [«$block_body_local_write_7$fuel», option_diverge_none, pure] at hrun
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    cases fuel with
    | zero => simp [«$block_body_local_write_5$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_body_local_write_5$fuel», hlt, decide_true, ite_true] at hrun
      cases f1 with
      | zero => simp [«$block_body_local_write_6$fuel», option_diverge_none] at hrun
      | succ f2 =>
        simp only [«$block_body_local_write_6$fuel», paramScanName] at hrun ⊢
        cases hnm : ((param_node a (list_at a f.params i)).name == target.a)
        · simp only [hnm, Bool.false_eq_true, ite_false] at hrun ⊢
          cases f2 with
          | zero => simp [«$block_body_local_write_9$fuel», option_diverge_none] at hrun
          | succ f3 =>
            simp only [«$block_body_local_write_9$fuel»] at hrun
            cases f3 with
            | zero => simp [«$block_body_local_write_10$fuel», option_diverge_none] at hrun
            | succ f4 =>
              simp only [«$block_body_local_write_10$fuel»] at hrun
              cases f4 with
              | zero => simp [«$block_body_local_write_12$fuel», option_diverge_none] at hrun
              | succ f5 =>
                simp only [«$block_body_local_write_12$fuel»] at hrun
                exact ih f5 (i + 1) (by rw [hadd]; omega) hrun
        · simp [hnm]

private theorem local_write_false_inv (fuel : Nat) (a : Ast) (f : FnNode) (x : ExprNode)
    (hrun : «body_local_write$fuel» (m := Option) fuel a f x = some false) :
    ¬ ((expr_at a x.b).kind = ex_name ∧
      paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat = true) := by
  rintro ⟨hk2, hscan⟩
  cases fuel with
  | zero => simp [«body_local_write$fuel», option_diverge_none] at hrun
  | succ f1 =>
    simp only [«body_local_write$fuel»] at hrun
    cases f1 with
    | zero => simp [«$block_body_local_write_0$fuel», option_diverge_none] at hrun
    | succ f2 =>
      simp only [«$block_body_local_write_0$fuel», hk2, ex_name, «$block_ex_name_0», Id.run, pure,
        bne_self_eq_false, Bool.false_eq_true, ite_false] at hrun
      cases f2 with
      | zero => simp [«$block_body_local_write_2$fuel», option_diverge_none] at hrun
      | succ f3 =>
        simp only [«$block_body_local_write_2$fuel»] at hrun
        cases f3 with
        | zero => simp [«$block_body_local_write_3$fuel», option_diverge_none] at hrun
        | succ f4 =>
          simp only [«$block_body_local_write_3$fuel»] at hrun
          have hf := local_write_scan_false_inv f4 a f (expr_at a x.b) 0 (list_len a f.params)
            (list_len a f.params).toNat (by simp) hrun
          simp [hscan] at hf

private theorem local_write_scan_true_inv (fuel : Nat) (a : Ast) (f : FnNode) (target : ExprNode)
    (i bound : UInt64) (n : Nat) (h : i.toNat + n = bound.toNat)
    (hrun : «$block_body_local_write_5$fuel» (m := Option) fuel i bound target a f = some true) :
    paramScanName a f target.a i n = true := by
  induction n generalizing fuel i with
  | zero => rfl
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    cases fuel with
    | zero => simp [«$block_body_local_write_5$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_body_local_write_5$fuel», hlt, decide_true, ite_true] at hrun
      cases f1 with
      | zero => simp [«$block_body_local_write_6$fuel», option_diverge_none] at hrun
      | succ f2 =>
        simp only [«$block_body_local_write_6$fuel», paramScanName] at hrun ⊢
        cases hnm : ((param_node a (list_at a f.params i)).name == target.a)
        · simp only [hnm, Bool.false_eq_true, ite_false] at hrun ⊢
          cases f2 with
          | zero => simp [«$block_body_local_write_9$fuel», option_diverge_none] at hrun
          | succ f3 =>
            simp only [«$block_body_local_write_9$fuel»] at hrun
            cases f3 with
            | zero => simp [«$block_body_local_write_10$fuel», option_diverge_none] at hrun
            | succ f4 =>
              simp only [«$block_body_local_write_10$fuel»] at hrun
              cases f4 with
              | zero => simp [«$block_body_local_write_12$fuel», option_diverge_none] at hrun
              | succ f5 =>
                simp only [«$block_body_local_write_12$fuel»] at hrun
                exact ih f5 (i + 1) (by rw [hadd]; omega) hrun
        · simp only [hnm, ite_true] at hrun
          cases f2 <;> simp [«$block_body_local_write_8$fuel», option_diverge_none, pure] at hrun

private theorem local_write_true_inv (fuel : Nat) (a : Ast) (f : FnNode) (x : ExprNode)
    (hrun : «body_local_write$fuel» (m := Option) fuel a f x = some true) :
    (expr_at a x.b).kind = ex_name ∧
      paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat = true := by
  cases fuel with
  | zero => simp [«body_local_write$fuel», option_diverge_none] at hrun
  | succ f1 =>
    simp only [«body_local_write$fuel»] at hrun
    cases f1 with
    | zero => simp [«$block_body_local_write_0$fuel», option_diverge_none] at hrun
    | succ f2 =>
      simp only [«$block_body_local_write_0$fuel»] at hrun
      cases hne : ((expr_at a x.b).kind != ex_name)
      · simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hne
        simp only [hne, Bool.false_eq_true, ite_false] at hrun
        have hk2 : (expr_at a x.b).kind = ex_name := by
          cases hk : ((expr_at a x.b).kind == ex_name)
          · simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hk
            simp [bne, hk] at hne
          · simpa using hk
        cases f2 with
        | zero => simp [«$block_body_local_write_2$fuel», option_diverge_none] at hrun
        | succ f3 =>
          simp only [«$block_body_local_write_2$fuel»] at hrun
          cases f3 with
          | zero => simp [«$block_body_local_write_3$fuel», option_diverge_none] at hrun
          | succ f4 =>
            simp only [«$block_body_local_write_3$fuel»] at hrun
            exact ⟨hk2, local_write_scan_true_inv f4 a f (expr_at a x.b) 0 (list_len a f.params)
              (list_len a f.params).toNat (by simp) hrun⟩
      · simp only [ex_name, «$block_ex_name_0», Id.run, pure] at hne
        simp only [hne, ite_true] at hrun
        cases f2 <;> simp [«$block_body_local_write_1$fuel», option_diverge_none, pure] at hrun

def BodyScreened (a : Ast) (sites : Array Bool) (f : FnNode) (idx : Nat) (x : ExprNode) : Prop :=
  x.kind ≠ ex_loop ∧
  (x.kind = ex_for → bounded_for a x = true) ∧
  x.kind ≠ ex_try ∧
  x.kind ≠ ex_handle ∧
  (x.kind = ex_assign → (expr_at a x.b).kind = ex_name ∧
    paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat = true) ∧
  x.kind ≠ ex_index ∧
  (x.kind = ex_call → sites[idx]? = some true)

private theorem expr_is_relevant_of_bad (x : ExprNode)
    (h : x.kind = ex_call ∨ x.kind = ex_index ∨ x.kind = ex_try ∨ x.kind = ex_assign ∨
      x.kind = ex_handle ∨ x.kind = ex_loop ∨ x.kind = ex_for) :
    (x.kind == ex_binary || x.kind == ex_unary || x.kind == ex_call || x.kind == ex_loop ||
      x.kind == ex_for || x.kind == ex_try || x.kind == ex_handle || x.kind == ex_assign ||
      x.kind == ex_index) = true := by
  rcases h with h | h | h | h | h | h | h <;> simp [h]

private theorem proof_bodies_unproved_init (fuel : Nat) (a : Ast) (i bound : UInt64)
    (reached : Array UInt32) (unproved unproved' : Array Bool) (ops ops' : Array ExprNode)
    (sites : Array Bool) (hbound : bound.toNat = a.fns.size)
    (hrun : «$block_proof_bodies_1$fuel» (m := Option) fuel i bound reached unproved a ops sites = some (unproved', ops')) :
    ∃ (u0 : Array Bool) (frem : Nat),
      u0.size = unproved.size + (bound.toNat - i.toNat) ∧
      (∀ x ∈ u0.toList, x ∈ unproved.toList ∨ x = false) ∧
      «$block_proof_bodies_3$fuel» (m := Option) frem reached u0 a ops sites = some (unproved', ops') := by
  induction fuel using Nat.strongRecOn generalizing i unproved with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [«$block_proof_bodies_1$fuel», option_diverge_none] at hrun
    | succ fuel =>
      simp only [«$block_proof_bodies_1$fuel»] at hrun
      by_cases hlt : i < bound
      · simp only [hlt, decide_true, ite_true] at hrun
        cases fuel with
        | zero => simp [«$block_proof_bodies_2$fuel», option_diverge_none] at hrun
        | succ f1 =>
          simp only [«$block_proof_bodies_2$fuel»] at hrun
          cases f1 with
          | zero => simp [«$block_proof_bodies_4$fuel», option_diverge_none] at hrun
          | succ f2 =>
            simp only [«$block_proof_bodies_4$fuel»] at hrun
            have hadd := uint64_add_one_toNat hlt
            have hilt : i.toNat < bound.toNat := UInt64.lt_iff_toNat_lt.mp hlt
            obtain ⟨u0, frem, hsz, hmem, hrest⟩ := ih f2 (by omega) (i + 1) (unproved.push false) hrun
            refine ⟨u0, frem, ?_, ?_, hrest⟩
            · simp only [Array.size_push] at hsz; rw [hadd] at hsz; omega
            · intro x hx
              rcases hmem x hx with h | h
              · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
                exact h
              · exact Or.inr h
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hrun
        have : bound.toNat ≤ i.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hlt; omega
        exact ⟨unproved, fuel, by omega, fun x hx => Or.inl hx, hrun⟩

private theorem proof_bodies_fn_init (fuel : Nat) (a : Ast) (i bound : UInt64)
    (bodies : Array FnNode) (reached : Array UInt32) (unproved unproved' : Array Bool)
    (ops ops' : Array ExprNode) (sites : Array Bool) (hbound : bound.toNat = reached.size)
    (hi_le : i.toNat ≤ reached.size)
    (hbsz0 : bodies.size = i.toNat)
    (hpref : ∀ k, k < i.toNat → ∀ id, reached[k]? = some id → bodies[k]? = some (fn_node a id))
    (hrun : «$block_proof_bodies_5$fuel» (m := Option) fuel i bound bodies reached unproved a ops sites = some (unproved', ops')) :
    ∃ (b0 : Array FnNode) (frem : Nat),
      b0.size = reached.size ∧
      (∀ (k : Nat) (id : UInt32), reached[k]? = some id → b0[k]? = some (fn_node a id)) ∧
      «$block_proof_bodies_7$fuel» (m := Option) frem b0 reached unproved a ops sites = some (unproved', ops') := by
  induction fuel using Nat.strongRecOn generalizing i bodies with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [«$block_proof_bodies_5$fuel», option_diverge_none] at hrun
    | succ fuel =>
      simp only [«$block_proof_bodies_5$fuel»] at hrun
      by_cases hlt : i < bound
      · simp only [hlt, decide_true, ite_true] at hrun
        have hilt : i.toNat < reached.size := by
          have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        have hadd := uint64_add_one_toNat hlt
        cases fuel with
        | zero => simp [«$block_proof_bodies_6$fuel», option_diverge_none] at hrun
        | succ f1 =>
          simp only [«$block_proof_bodies_6$fuel», show reached[i.toNat]? = some reached[i.toNat] by simp [hilt],
            «Option::unwrap_or», «$block_Option::unwrap_or_0», «$block_Option::unwrap_or_1»,
            «$block_Option::unwrap_or_2», Id.run, pure] at hrun
          cases f1 with
          | zero => simp [«$block_proof_bodies_8$fuel», option_diverge_none] at hrun
          | succ f2 =>
            simp only [«$block_proof_bodies_8$fuel»] at hrun
            exact ih f2 (by omega) (i + 1) (bodies.push (fn_node a reached[i.toNat]))
              (by rw [hadd]; omega)
              (by rw [Array.size_push, hbsz0, hadd])
              (fun k hk id hrk => by
                rw [hadd] at hk
                by_cases hkeq : k = i.toNat
                · subst hkeq
                  have hri : reached[i.toNat]? = some reached[i.toNat] := by simp [hilt]
                  rw [hri] at hrk; cases hrk
                  simp [Array.getElem?_push, ← hbsz0]
                · have hkne : k ≠ bodies.size := by omega
                  simp only [Array.getElem?_push, hkne, ite_false]
                  exact hpref k (by omega) id hrk) hrun
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hrun
        have hige : reached.size ≤ i.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hlt; omega
        exact ⟨bodies, fuel, by omega, fun k id hrk => by
          have hklt : k < reached.size := by
            apply Classical.byContradiction; intro hge
            simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrk
          exact hpref k (by omega) id hrk, hrun⟩

private theorem proof_bodies_inner_and_outer (a : Ast) (bodies : Array FnNode)
    (reached : Array UInt32) (sites : Array Bool)
    (hcalls_bd : ∀ (j : Nat) (id : UInt32), reached[j]? = some id → bodies[j]? = some (fn_node a id))
    (hbsz : bodies.size = reached.size)
    (hr_le : reached.size ≤ a.fns.size)
    (hreach_lt : ∀ id ∈ reached.toList, id.toNat < a.fns.size)
    (hfns : a.fns.size < 2^64) (hexprs : a.exprs.size < 2^32) :
    ∀ (fuel : Nat) (i : UInt64) (unproved unproved' : Array Bool) (ops ops' : Array ExprNode),
      unproved.size = a.fns.size →
      «$block_proof_bodies_9$fuel» (m := Option) fuel i (Nat.toUInt64 a.exprs.size) bodies reached unproved a ops sites =
        some (unproved', ops') →
      (∀ (m : Nat), unproved[m]? = some true → unproved'[m]? = some true) ∧
      unproved'.size = a.fns.size ∧
      (∀ idx (hi : idx < a.exprs.size), i.toNat ≤ idx →
        ∀ id, id ∈ reached.toList →
          let f := fn_node a id
          let x := a.exprs[idx]
          f.start ≤ x.start → x.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
            BodyScreened a sites f idx x) := by
  have hexprs64 : a.exprs.size < 2^64 := by omega
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i unproved unproved' ops ops' husz hrun
    have finish_iter' (hlt : i < Nat.toUInt64 a.exprs.size) (frem : Nat) (hfr : frem < fuel)
        (u1 : Array Bool) (ops1 : Array ExprNode) (hu1sz : u1.size = a.fns.size)
        (h91 : «$block_proof_bodies_91$fuel» (m := Option) frem i (Nat.toUInt64 a.exprs.size) bodies reached u1 a ops1 sites =
          some (unproved', ops')) :
        (∀ (m : Nat), u1[m]? = some true → unproved'[m]? = some true) ∧
        unproved'.size = a.fns.size ∧
        (∀ idx (hi : idx < a.exprs.size), i.toNat + 1 ≤ idx →
          ∀ id, id ∈ reached.toList →
            let f := fn_node a id
            let x := a.exprs[idx]
            f.start ≤ x.start → x.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
              BodyScreened a sites f idx x) := by
      cases frem with
      | zero => simp [«$block_proof_bodies_91$fuel», option_diverge_none] at h91
      | succ f1 =>
        simp only [«$block_proof_bodies_91$fuel»] at h91
        cases f1 with
        | zero => simp [«$block_proof_bodies_92$fuel», option_diverge_none] at h91
        | succ f2 =>
          simp only [«$block_proof_bodies_92$fuel»] at h91
          have hadd := uint64_add_one_toNat hlt
          obtain ⟨hm, hsz', hscr⟩ := ih f2 (by omega) (i + 1) u1 unproved' ops1 ops' hu1sz h91
          refine ⟨hm, hsz', ?_⟩
          intro idx hi hge id hid; dsimp only; intro hst hend hun
          exact hscr idx hi (by rw [hadd]; exact hge) id hid hst hend hun
    have after_inner (hlt : i < Nat.toUInt64 a.exprs.size) (frem : Nat) (hfr : frem < fuel)
        (ins1 op1 : Bool) (u1 : Array Bool) (x1 : ExprNode) (hu1sz : u1.size = a.fns.size)
        (h42 : «$block_proof_bodies_42$fuel» (m := Option) frem i (Nat.toUInt64 a.exprs.size) ins1 bodies reached u1 x1 op1 a ops sites =
          some (unproved', ops')) :
        (∀ (m : Nat), u1[m]? = some true → unproved'[m]? = some true) ∧
        unproved'.size = a.fns.size ∧
        (∀ idx (hi : idx < a.exprs.size), i.toNat + 1 ≤ idx →
          ∀ id, id ∈ reached.toList →
            let f := fn_node a id
            let x := a.exprs[idx]
            f.start ≤ x.start → x.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
              BodyScreened a sites f idx x) := by
      cases frem with
      | zero => simp [«$block_proof_bodies_42$fuel», option_diverge_none] at h42
      | succ f1 =>
        simp only [«$block_proof_bodies_42$fuel»] at h42
        let AfterGoal :=
          (∀ (m : Nat), u1[m]? = some true → unproved'[m]? = some true) ∧
          unproved'.size = a.fns.size ∧
          (∀ idx (hi : idx < a.exprs.size), i.toNat + 1 ≤ idx →
            ∀ id, id ∈ reached.toList →
              let f := fn_node a id
              let x := a.exprs[idx]
              f.start ≤ x.start → x.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
                BodyScreened a sites f idx x)
        have go90 : ∀ (ff : Nat) (ops1 : Array ExprNode), ff < fuel →
            «$block_proof_bodies_90$fuel» (m := Option) ff i (Nat.toUInt64 a.exprs.size) bodies reached u1 a ops1 sites =
              some (unproved', ops') → AfterGoal := by
          intro ff ops1 hff h90
          cases ff with
          | zero => simp [«$block_proof_bodies_90$fuel», option_diverge_none] at h90
          | succ ffa =>
            simp only [«$block_proof_bodies_90$fuel»] at h90
            exact finish_iter' hlt ffa (by omega) u1 ops1 hu1sz h90
        have go87 : ∀ (ff : Nat) (b : Bool), ff < fuel →
            «$block_proof_bodies_87$fuel» (m := Option) ff i (Nat.toUInt64 a.exprs.size) bodies reached u1 x1 a ops sites b =
              some (unproved', ops') → AfterGoal := by
          intro ff b hff h87
          cases ff with
          | zero => simp [«$block_proof_bodies_87$fuel», option_diverge_none] at h87
          | succ ffa =>
            simp only [«$block_proof_bodies_87$fuel»] at h87
            cases b
            · simp only [Bool.false_eq_true, ite_false] at h87
              cases ffa with
              | zero => simp [«$block_proof_bodies_89$fuel», option_diverge_none] at h87
              | succ ffb =>
                simp only [«$block_proof_bodies_89$fuel»] at h87
                exact go90 ffb ops (by omega) h87
            · simp only [ite_true] at h87
              cases ffa with
              | zero => simp [«$block_proof_bodies_88$fuel», option_diverge_none] at h87
              | succ ffb =>
                simp only [«$block_proof_bodies_88$fuel»] at h87
                exact go90 ffb (ops.push x1) (by omega) h87
        cases ins1
        · simp only [Bool.false_eq_true, ite_false] at h42
          cases f1 with
          | zero => simp [«$block_proof_bodies_86$fuel», option_diverge_none] at h42
          | succ f2 =>
            simp only [«$block_proof_bodies_86$fuel»] at h42
            exact go87 f2 false (by omega) h42
        · simp only [ite_true] at h42
          cases f1 with
          | zero => simp [«$block_proof_bodies_85$fuel», option_diverge_none] at h42
          | succ f2 =>
            simp only [«$block_proof_bodies_85$fuel»] at h42
            exact go87 f2 op1 (by omega) h42
    -- Now unfold outer block 9
    cases fuel with
    | zero => simp [«$block_proof_bodies_9$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_proof_bodies_9$fuel»] at hrun
      by_cases hlt : i < Nat.toUInt64 a.exprs.size
      · simp only [hlt, decide_true, ite_true] at hrun
        have hi : i.toNat < a.exprs.size := by
          rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hexprs64] at hlt; exact hlt
        have hn32 : (n32 i).toNat = i.toNat := n32_toNat_eq (by omega)
        have hex_eq : expr_at a (n32 i) = a.exprs[i.toNat] := by
          simp only [expr_at, read_expr, «$block_expr_at_0», «$block_read_expr_0»,
            «$block_read_expr_1», «$block_read_expr_2», «$block_read_expr_3», Id.run, pure]
          rw [show (UInt64.ofInt (Int.ofNat (n32 i).toNat)).toNat = (n32 i).toNat from widenIndex_eq (n32 i), hn32]
          simp [hi]
        let x := a.exprs[i.toNat]
        cases f1 with
        | zero => simp [«$block_proof_bodies_10$fuel», option_diverge_none] at hrun
        | succ f2 =>
          simp only [«$block_proof_bodies_10$fuel», hex_eq] at hrun
          -- Step through operator check (blocks 12/13 -> 14)
          have after14 (ff : Nat) (hff : ff < f2.succ) (op : Bool)
              (h14 : «$block_proof_bodies_14$fuel» (m := Option) ff i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x a ops sites op =
                some (unproved', ops')) :
              (∀ (m : Nat), unproved[m]? = some true → unproved'[m]? = some true) ∧
              unproved'.size = a.fns.size ∧
              (∀ idx (hi' : idx < a.exprs.size), i.toNat ≤ idx →
                ∀ id, id ∈ reached.toList →
                  let f := fn_node a id
                  let x' := a.exprs[idx]
                  f.start ≤ x'.start → x'.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
                    BodyScreened a sites f idx x') := by
            -- Step through relevance check (blocks 14..35)
            have after35 (fg : Nat) (hfg : fg < f2.succ) (relv : Bool)
                (hrel_sound : x.kind = ex_call ∨ x.kind = ex_index ∨ x.kind = ex_try ∨ x.kind = ex_assign ∨
                  x.kind = ex_handle ∨ x.kind = ex_loop ∨ x.kind = ex_for → relv = true)
                (h35 : «$block_proof_bodies_35$fuel» (m := Option) fg i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites relv =
                  some (unproved', ops')) :
                (∀ (m : Nat), unproved[m]? = some true → unproved'[m]? = some true) ∧
                unproved'.size = a.fns.size ∧
                (∀ idx (hi' : idx < a.exprs.size), i.toNat ≤ idx →
                  ∀ id, id ∈ reached.toList →
                    let f := fn_node a id
                    let x' := a.exprs[idx]
                    f.start ≤ x'.start → x'.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
                      BodyScreened a sites f idx x') := by
              cases fg with
              | zero => simp [«$block_proof_bodies_35$fuel», option_diverge_none] at h35
              | succ fg1 =>
                simp only [«$block_proof_bodies_35$fuel»] at h35
                cases relv
                · simp only [Bool.not_false, ite_true] at h35
                  cases fg1 with
                  | zero => simp [«$block_proof_bodies_36$fuel», option_diverge_none] at h35
                  | succ fg2 =>
                    simp only [«$block_proof_bodies_36$fuel»] at h35
                    obtain ⟨hm, hsz', hscr⟩ := finish_iter' hlt fg2 (by omega) unproved ops husz h35
                    refine ⟨hm, hsz', ?_⟩
                    intro idx hi' hge id hid; dsimp only; intro hst hend hun
                    by_cases heq : idx = i.toNat
                    · subst heq
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro h; cases hrel_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                      · intro h; cases hrel_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                      · intro h; cases hrel_sound (Or.inr (Or.inr (Or.inl h)))
                      · intro h; cases hrel_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                      · intro h; cases hrel_sound (Or.inr (Or.inr (Or.inr (Or.inl h))))
                      · intro h; cases hrel_sound (Or.inr (Or.inl h))
                      · intro h; cases hrel_sound (Or.inl h)
                    · exact hscr idx hi' (by omega) id hid hst hend hun
                · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h35
                  cases fg1 with
                  | zero => simp [«$block_proof_bodies_37$fuel», option_diverge_none] at h35
                  | succ fg2 =>
                    simp only [«$block_proof_bodies_37$fuel»] at h35
                    cases fg2 with
                    | zero => simp [«$block_proof_bodies_38$fuel», option_diverge_none] at h35
                    | succ fg3 =>
                      simp only [«$block_proof_bodies_38$fuel»] at h35
                      -- Inner k loop over bodies
                      have kloop : ∀ (fk : Nat), fk ≤ fg3 →
                          ∀ (k : UInt64) (ins : Bool) (u0 : Array Bool),
                          u0.size = a.fns.size →
                          (∀ (m : Nat), unproved[m]? = some true → u0[m]? = some true) →
                          «$block_proof_bodies_40$fuel» (m := Option) fk k (Nat.toUInt64 bodies.size)
                            i (Nat.toUInt64 a.exprs.size) ins bodies reached i u0 x op a ops sites =
                            some (unproved', ops') →
                          (∀ (m : Nat), u0[m]? = some true → unproved'[m]? = some true) ∧
                          unproved'.size = a.fns.size ∧
                          (∀ idx (hi' : idx < a.exprs.size), i.toNat + 1 ≤ idx →
                            ∀ id, id ∈ reached.toList →
                              let f := fn_node a id
                              let x' := a.exprs[idx]
                              f.start ≤ x'.start → x'.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
                                BodyScreened a sites f idx x') ∧
                          (∀ j id, k.toNat ≤ j → reached[j]? = some id →
                            (fn_node a id).start ≤ x.start → x.end ≤ (fn_node a id).end →
                            unproved'[id.toNat]? ≠ some true → BodyScreened a sites (fn_node a id) i.toNat x) := by
                        intro fk
                        induction fk using Nat.strongRecOn with
                        | ind fk ihk =>
                          intro hfk k ins u0 hu0sz hu0m h40
                          let KGoal :=
                            (∀ (m : Nat), u0[m]? = some true → unproved'[m]? = some true) ∧
                            unproved'.size = a.fns.size ∧
                            (∀ idx (hi' : idx < a.exprs.size), i.toNat + 1 ≤ idx →
                              ∀ id, id ∈ reached.toList →
                                let f := fn_node a id
                                let x' := a.exprs[idx]
                                f.start ≤ x'.start → x'.end ≤ f.end → unproved'[id.toNat]? ≠ some true →
                                  BodyScreened a sites f idx x') ∧
                            (∀ j id, k.toNat ≤ j → reached[j]? = some id →
                              (fn_node a id).start ≤ x.start → x.end ≤ (fn_node a id).end →
                              unproved'[id.toNat]? ≠ some true → BodyScreened a sites (fn_node a id) i.toNat x)
                          cases fk with
                          | zero => simp [«$block_proof_bodies_40$fuel», option_diverge_none] at h40
                          | succ fk1 =>
                            simp only [«$block_proof_bodies_40$fuel»] at h40
                            have hbsz64 : bodies.size < 2^64 := by omega
                            by_cases hltk : k < Nat.toUInt64 bodies.size
                            · simp only [hltk, decide_true, ite_true] at h40
                              have hklt : k.toNat < bodies.size := by
                                rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hbsz64] at hltk; exact hltk
                              have hkrlt : k.toNat < reached.size := by rw [← hbsz]; exact hklt
                              have hkadd := uint64_add_one_toNat hltk
                              have hkr : reached[k.toNat]? = some reached[k.toNat] := by simp [hkrlt]
                              have hkb := hcalls_bd k.toNat reached[k.toNat] hkr
                              let rid := reached[k.toNat]
                              let f := fn_node a rid
                              have hrid_lt : rid.toNat < a.fns.size := hreach_lt rid
                                (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hkr))
                              have kcont (u1 : Array Bool) (ins1 : Bool) (ff : Nat) (hff : ff < fk1)
                                  (hu1sz : u1.size = a.fns.size)
                                  (hu1m : ∀ (m : Nat), u0[m]? = some true → u1[m]? = some true)
                                  (hcur : f.start ≤ x.start → x.end ≤ f.end → u1[rid.toNat]? ≠ some true →
                                    BodyScreened a sites f i.toNat x)
                                  (h83 : «$block_proof_bodies_83$fuel» (m := Option) ff k (Nat.toUInt64 bodies.size)
                                    i (Nat.toUInt64 a.exprs.size) ins1 bodies reached i u1 x op a ops sites =
                                    some (unproved', ops')) : KGoal := by
                                cases ff with
                                | zero => simp [«$block_proof_bodies_83$fuel», option_diverge_none] at h83
                                | succ ffa =>
                                  simp only [«$block_proof_bodies_83$fuel»] at h83
                                  cases ffa with
                                  | zero => simp [«$block_proof_bodies_84$fuel», option_diverge_none] at h83
                                  | succ ffb =>
                                    simp only [«$block_proof_bodies_84$fuel»] at h83
                                    obtain ⟨hm, hsz', hlater, hcur'⟩ := ihk ffb (by omega) (by omega) (k + 1) ins1 u1 hu1sz
                                      (fun m h => hu1m m (hu0m m h)) h83
                                    refine ⟨fun m h => hm m (hu1m m h), hsz', hlater, ?_⟩
                                    intro j id hkj hrj hst hend hun
                                    by_cases hjeq : j = k.toNat
                                    · subst hjeq; rw [hkr] at hrj; cases hrj
                                      exact hcur hst hend (fun hu => hun (hm _ hu))
                                    · exact hcur' j id (by rw [hkadd]; omega) hrj hst hend hun
                              cases fk1 with
                              | zero => simp [«$block_proof_bodies_41$fuel», option_diverge_none] at h40
                              | succ fk2 =>
                                simp only [«$block_proof_bodies_41$fuel», hkb] at h40
                                cases fk2 with
                                | zero => simp [«$block_proof_bodies_44$fuel», option_diverge_none] at h40
                                | succ fk3 =>
                                  simp only [«$block_proof_bodies_44$fuel»] at h40
                                  -- Check x.start < f.start || x.end > f.end (blocks 44..50)
                                  by_cases hst : a.exprs[i.toNat].start < (fn_node a reached[k.toNat]).start
                                  · rw [show decide (x.start < (fn_node a reached[k.toNat]).start) = true from decide_eq_true hst] at h40
                                    simp only [ite_true] at h40
                                    cases fk3 with
                                    | zero => simp [«$block_proof_bodies_46$fuel», option_diverge_none] at h40
                                    | succ fk4 =>
                                      simp only [«$block_proof_bodies_46$fuel»] at h40
                                      cases fk4 with
                                      | zero => simp [«$block_proof_bodies_48$fuel», option_diverge_none] at h40
                                      | succ fk5 =>
                                        simp only [«$block_proof_bodies_48$fuel», ite_true] at h40
                                        cases fk5 with
                                        | zero => simp [«$block_proof_bodies_49$fuel», option_diverge_none] at h40
                                        | succ fk6 =>
                                          simp only [«$block_proof_bodies_49$fuel»] at h40
                                          exact kcont u0 ins fk6 (by omega) hu0sz (fun _ h => h)
                                            (fun hge _ _ => absurd hge (by rw [UInt32.lt_iff_toNat_lt] at hst; rw [UInt32.le_iff_toNat_le]; dsimp only [x, f, rid]; omega)) h40
                                  · rw [show decide (x.start < (fn_node a reached[k.toNat]).start) = false from decide_eq_false hst] at h40
                                    simp only [Bool.false_eq_true, ite_false] at h40
                                    cases fk3 with
                                    | zero => simp [«$block_proof_bodies_47$fuel», option_diverge_none] at h40
                                    | succ fk4 =>
                                      simp only [«$block_proof_bodies_47$fuel»] at h40
                                      cases fk4 with
                                      | zero => simp [«$block_proof_bodies_48$fuel», option_diverge_none] at h40
                                      | succ fk5 =>
                                        simp only [«$block_proof_bodies_48$fuel»] at h40
                                        by_cases hend : (fn_node a reached[k.toNat]).end < a.exprs[i.toNat].end
                                        · rw [show decide ((fn_node a reached[k.toNat]).end < x.end) = true from decide_eq_true hend] at h40
                                          simp only [ite_true] at h40
                                          cases fk5 with
                                          | zero => simp [«$block_proof_bodies_49$fuel», option_diverge_none] at h40
                                          | succ fk6 =>
                                            simp only [«$block_proof_bodies_49$fuel»] at h40
                                            exact kcont u0 ins fk6 (by omega) hu0sz (fun _ h => h)
                                              (fun _ hle _ => absurd hle (by rw [UInt32.lt_iff_toNat_lt] at hend; rw [UInt32.le_iff_toNat_le]; dsimp only [x, f, rid]; omega)) h40
                                        · rw [show decide ((fn_node a reached[k.toNat]).end < x.end) = false from decide_eq_false hend] at h40
                                          simp only [Bool.false_eq_true, ite_false] at h40
                                          cases fk5 with
                                          | zero => simp [«$block_proof_bodies_50$fuel», option_diverge_none] at h40
                                          | succ fk6 =>
                                            simp only [«$block_proof_bodies_50$fuel»] at h40
                                            cases fk6 with
                                            | zero => simp [«$block_proof_bodies_51$fuel», option_diverge_none] at h40
                                            | succ fk7 =>
                                              simp only [«$block_proof_bodies_51$fuel»] at h40
                                              -- Now evaluate unrecorded (53/54 -> 55) and refused (55..79 -> 80/81 -> 82 -> 43 -> 83)
                                              have finish79 (ff : Nat) (hff : ff < fk7) (refused : Bool)
                                                  (href : refused = false → BodyScreened a sites f i.toNat x)
                                                  (h79 : «$block_proof_bodies_79$fuel» (m := Option) ff k (Nat.toUInt64 bodies.size)
                                                    i (Nat.toUInt64 a.exprs.size) true k bodies reached i u0 x op a ops sites refused =
                                                    some (unproved', ops')) : KGoal := by
                                                cases ff with
                                                | zero => simp [«$block_proof_bodies_79$fuel», option_diverge_none] at h79
                                                | succ ff1 =>
                                                  simp only [«$block_proof_bodies_79$fuel»] at h79
                                                  cases refused
                                                  · simp only [Bool.false_eq_true, ite_false] at h79
                                                    cases ff1 with
                                                    | zero => simp [«$block_proof_bodies_81$fuel», option_diverge_none] at h79
                                                    | succ ff2 =>
                                                      simp only [«$block_proof_bodies_81$fuel»] at h79
                                                      cases ff2 with
                                                      | zero => simp [«$block_proof_bodies_82$fuel», option_diverge_none] at h79
                                                      | succ ff3 =>
                                                        simp only [«$block_proof_bodies_82$fuel»] at h79
                                                        cases ff3 with
                                                        | zero => simp [«$block_proof_bodies_43$fuel», option_diverge_none] at h79
                                                        | succ ff4 =>
                                                          simp only [«$block_proof_bodies_43$fuel»] at h79
                                                          exact kcont u0 true ff4 (by omega) hu0sz (fun _ h => h)
                                                            (fun _ _ _ => href rfl) h79
                                                  · simp only [ite_true] at h79
                                                    cases ff1 with
                                                    | zero => simp [«$block_proof_bodies_80$fuel», option_diverge_none] at h79
                                                    | succ ff2 =>
                                                      simp only [«$block_proof_bodies_80$fuel», hkr,
                                                        «Option::unwrap_or», «$block_Option::unwrap_or_0»,
                                                        «$block_Option::unwrap_or_1», «$block_Option::unwrap_or_2»,
                                                        Id.run, pure,
                                                        show (UInt64.ofInt (Int.ofNat reached[k.toNat].toNat)).toNat = rid.toNat from widenIndex_eq rid] at h79
                                                      cases ff2 with
                                                      | zero => simp [«$block_proof_bodies_82$fuel», option_diverge_none] at h79
                                                      | succ ff3 =>
                                                        simp only [«$block_proof_bodies_82$fuel»] at h79
                                                        cases ff3 with
                                                        | zero => simp [«$block_proof_bodies_43$fuel», option_diverge_none] at h79
                                                        | succ ff4 =>
                                                          simp only [«$block_proof_bodies_43$fuel»] at h79
                                                          have hlt_u : rid.toNat < u0.size := by rw [hu0sz]; exact hrid_lt
                                                          exact kcont (u0.setIfInBounds rid.toNat true) true ff4 (by omega)
                                                            (by simp [hu0sz])
                                                            (fun m hm => by
                                                              by_cases hmeq : m = rid.toNat
                                                              · subst hmeq; simp [Array.getElem?_setIfInBounds, hlt_u]
                                                              · simp [Array.getElem?_setIfInBounds, Ne.symm hmeq, hm])
                                                            (fun _ _ hbad => absurd (by simp [Array.getElem?_setIfInBounds, hlt_u]) hbad) h79
                                              have step55 (ff : Nat) (hff : ff < fk7) (unrec : Bool)
                                                  (hunrec : x.kind = ex_call → unrec = (sites[i.toNat]? != some true))
                                                  (h55 : «$block_proof_bodies_55$fuel» (m := Option) ff k (Nat.toUInt64 bodies.size)
                                                    i (Nat.toUInt64 a.exprs.size) true k f bodies reached i u0 x op a ops sites unrec =
                                                    some (unproved', ops')) : KGoal := by
                                                cases ff with
                                                | zero => simp [«$block_proof_bodies_55$fuel», option_diverge_none] at h55
                                                | succ ff1 =>
                                                  simp only [«$block_proof_bodies_55$fuel»] at h55
                                                  have step58 (fe : Nat) (hfe : fe < ff1.succ) (b1 : Bool)
                                                      (hb1 : (x.kind = ex_loop ∨ (x.kind = ex_for ∧ bounded_for a x = false)) → b1 = true)
                                                      (h58 : «$block_proof_bodies_58$fuel» (m := Option) fe k (Nat.toUInt64 bodies.size)
                                                        i (Nat.toUInt64 a.exprs.size) true k f unrec bodies reached i u0 x op a ops sites b1 =
                                                        some (unproved', ops')) : KGoal := by
                                                    cases fe with
                                                    | zero => simp [«$block_proof_bodies_58$fuel», option_diverge_none] at h58
                                                    | succ fe1 =>
                                                      simp only [«$block_proof_bodies_58$fuel»] at h58
                                                      have step64 (fd : Nat) (hfd : fd < fe1.succ) (b2 : Bool)
                                                          (hb2 : (x.kind = ex_loop ∨ (x.kind = ex_for ∧ bounded_for a x = false) ∨ x.kind = ex_try) → b2 = true)
                                                          (h64 : «$block_proof_bodies_64$fuel» (m := Option) fd k (Nat.toUInt64 bodies.size)
                                                            i (Nat.toUInt64 a.exprs.size) true k f unrec bodies reached i u0 x op a ops sites b2 =
                                                            some (unproved', ops')) : KGoal := by
                                                        cases fd with
                                                        | zero => simp [«$block_proof_bodies_64$fuel», option_diverge_none] at h64
                                                        | succ fd1 =>
                                                          simp only [«$block_proof_bodies_64$fuel»] at h64
                                                          have step67 (fc : Nat) (hfc : fc < fd1.succ) (b3 : Bool)
                                                              (hb3 : (x.kind = ex_loop ∨ (x.kind = ex_for ∧ bounded_for a x = false) ∨ x.kind = ex_try ∨ x.kind = ex_handle) → b3 = true)
                                                              (h67 : «$block_proof_bodies_67$fuel» (m := Option) fc k (Nat.toUInt64 bodies.size)
                                                                i (Nat.toUInt64 a.exprs.size) true k f unrec bodies reached i u0 x op a ops sites b3 =
                                                                some (unproved', ops')) : KGoal := by
                                                            cases fc with
                                                            | zero => simp [«$block_proof_bodies_67$fuel», option_diverge_none] at h67
                                                            | succ fc1 =>
                                                              simp only [«$block_proof_bodies_67$fuel»] at h67
                                                              have step70 (fb : Nat) (hfb : fb < fc1.succ) (b4 : Bool)
                                                                  (hb4 : (x.kind = ex_loop ∨ (x.kind = ex_for ∧ bounded_for a x = false) ∨ x.kind = ex_try ∨ x.kind = ex_handle ∨ (x.kind = ex_assign ∧ ¬((expr_at a x.b).kind = ex_name ∧ paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat = true))) → b4 = true)
                                                                  (h70 : «$block_proof_bodies_70$fuel» (m := Option) fb k (Nat.toUInt64 bodies.size)
                                                                    i (Nat.toUInt64 a.exprs.size) true k unrec bodies reached i u0 x op a ops sites b4 =
                                                                    some (unproved', ops')) : KGoal := by
                                                                cases fb with
                                                                | zero => simp [«$block_proof_bodies_70$fuel», option_diverge_none] at h70
                                                                | succ fb1 =>
                                                                  simp only [«$block_proof_bodies_70$fuel»] at h70
                                                                  have step76 (fa : Nat) (hfa : fa < fb1.succ) (b5 : Bool)
                                                                      (hb5 : (x.kind = ex_loop ∨ (x.kind = ex_for ∧ bounded_for a x = false) ∨ x.kind = ex_try ∨ x.kind = ex_handle ∨ (x.kind = ex_assign ∧ ¬((expr_at a x.b).kind = ex_name ∧ paramScanName a f (expr_at a x.b).a 0 (list_len a f.params).toNat = true)) ∨ x.kind = ex_index) → b5 = true)
                                                                      (h76 : «$block_proof_bodies_76$fuel» (m := Option) fa k (Nat.toUInt64 bodies.size)
                                                                        i (Nat.toUInt64 a.exprs.size) true k unrec bodies reached i u0 x op a ops sites b5 =
                                                                        some (unproved', ops')) : KGoal := by
                                                                    cases fa with
                                                                    | zero => simp [«$block_proof_bodies_76$fuel», option_diverge_none] at h76
                                                                    | succ fa1 =>
                                                                      simp only [«$block_proof_bodies_76$fuel»] at h76
                                                                      cases b5
                                                                      · simp only [Bool.false_eq_true, ite_false] at h76
                                                                        cases fa1 with
                                                                        | zero => simp [«$block_proof_bodies_78$fuel», option_diverge_none] at h76
                                                                        | succ fa2 =>
                                                                          simp only [«$block_proof_bodies_78$fuel»] at h76
                                                                          exact finish79 fa2 (by omega) unrec (fun hu => by
                                                                            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                                                            · intro h; cases hb5 (Or.inl h)
                                                                            · intro h; cases hbf : bounded_for a x
                                                                              · cases hb5 (Or.inr (Or.inl ⟨h, hbf⟩))
                                                                              · rfl
                                                                            · intro h; cases hb5 (Or.inr (Or.inr (Or.inl h)))
                                                                            · intro h; cases hb5 (Or.inr (Or.inr (Or.inr (Or.inl h))))
                                                                            · intro h; apply Classical.byContradiction; intro hn; cases hb5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hn⟩)))))
                                                                            · intro h; cases hb5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                                                                            · intro h; have := hunrec h; rw [hu] at this; simpa using this.symm) h76
                                                                      · simp only [ite_true] at h76
                                                                        cases fa1 with
                                                                        | zero => simp [«$block_proof_bodies_77$fuel», option_diverge_none] at h76
                                                                        | succ fa2 =>
                                                                          simp only [«$block_proof_bodies_77$fuel»] at h76
                                                                          exact finish79 fa2 (by omega) true (by simp) h76
                                                                  cases b4
                                                                  · simp only [Bool.false_eq_true, ite_false] at h70
                                                                    cases fb1 with
                                                                    | zero => simp [«$block_proof_bodies_75$fuel», option_diverge_none] at h70
                                                                    | succ fb2 =>
                                                                      simp only [«$block_proof_bodies_75$fuel»] at h70
                                                                      exact step76 fb2 (by omega) (x.kind == ex_index) (by
                                                                        rintro (h | h | h | h | h | h)
                                                                        · cases hb4 (Or.inl h)
                                                                        · cases hb4 (Or.inr (Or.inl h))
                                                                        · cases hb4 (Or.inr (Or.inr (Or.inl h)))
                                                                        · cases hb4 (Or.inr (Or.inr (Or.inr (Or.inl h))))
                                                                        · cases hb4 (Or.inr (Or.inr (Or.inr (Or.inr h))))
                                                                        · simp [h]) h70
                                                                  · simp only [ite_true] at h70
                                                                    cases fb1 with
                                                                    | zero => simp [«$block_proof_bodies_74$fuel», option_diverge_none] at h70
                                                                    | succ fb2 =>
                                                                      simp only [«$block_proof_bodies_74$fuel»] at h70
                                                                      exact step76 fb2 (by omega) true (fun _ => rfl) h70
                                                              cases b3
                                                              · simp only [Bool.false_eq_true, ite_false] at h67
                                                                cases fc1 with
                                                                | zero => simp [«$block_proof_bodies_69$fuel», option_diverge_none] at h67
                                                                | succ fc2 =>
                                                                  simp only [«$block_proof_bodies_69$fuel»] at h67
                                                                  cases hk12 : (x.kind == ex_assign) <;>
                                                                    simp only [ex_assign, «$block_ex_assign_0», Id.run, pure] at hk12
                                                                  · simp only [hk12, Bool.false_eq_true, ite_false] at h67
                                                                    cases fc2 with
                                                                    | zero => simp [«$block_proof_bodies_72$fuel», option_diverge_none] at h67
                                                                    | succ fc3 =>
                                                                      simp only [«$block_proof_bodies_72$fuel»] at h67
                                                                      cases fc3 with
                                                                      | zero => simp [«$block_proof_bodies_73$fuel», option_diverge_none] at h67
                                                                      | succ fc4 =>
                                                                        simp only [«$block_proof_bodies_73$fuel»] at h67
                                                                        exact step70 fc4 (by omega) false (by
                                                                          rintro (h | h | h | h | ⟨h, _⟩)
                                                                          · cases hb3 (Or.inl h)
                                                                          · cases hb3 (Or.inr (Or.inl h))
                                                                          · cases hb3 (Or.inr (Or.inr (Or.inl h)))
                                                                          · cases hb3 (Or.inr (Or.inr (Or.inr h)))
                                                                          · simp [h, ex_assign, «$block_ex_assign_0», Id.run, pure] at hk12) h67
                                                                  · simp only [hk12, ite_true] at h67
                                                                    cases fc2 with
                                                                    | zero => simp [«$block_proof_bodies_71$fuel», option_diverge_none] at h67
                                                                    | succ fc3 =>
                                                                      simp only [«$block_proof_bodies_71$fuel»] at h67
                                                                      obtain ⟨lw, hlw, h73⟩ := option_bind_some_inv h67
                                                                      cases fc3 with
                                                                      | zero => simp [«$block_proof_bodies_73$fuel», option_diverge_none] at h73
                                                                      | succ fc4 =>
                                                                        simp only [«$block_proof_bodies_73$fuel»] at h73
                                                                        exact step70 fc4 (by omega) (!lw) (by
                                                                          rintro (h | h | h | h | ⟨_, hbad⟩)
                                                                          · cases hb3 (Or.inl h)
                                                                          · cases hb3 (Or.inr (Or.inl h))
                                                                          · cases hb3 (Or.inr (Or.inr (Or.inl h)))
                                                                          · cases hb3 (Or.inr (Or.inr (Or.inr h)))
                                                                          · cases lw
                                                                            · rfl
                                                                            · exact False.elim (hbad (local_write_true_inv (fc4 + 1) a f x hlw))) h73
                                                              · simp only [ite_true] at h67
                                                                cases fc1 with
                                                                | zero => simp [«$block_proof_bodies_68$fuel», option_diverge_none] at h67
                                                                | succ fc2 =>
                                                                  simp only [«$block_proof_bodies_68$fuel»] at h67
                                                                  exact step70 fc2 (by omega) true (fun _ => rfl) h67
                                                          cases b2
                                                          · simp only [Bool.false_eq_true, ite_false] at h64
                                                            cases fd1 with
                                                            | zero => simp [«$block_proof_bodies_66$fuel», option_diverge_none] at h64
                                                            | succ fd2 =>
                                                              simp only [«$block_proof_bodies_66$fuel»] at h64
                                                              exact step67 fd2 (by omega) (x.kind == ex_handle) (by
                                                                rintro (h | h | h | h)
                                                                · cases hb2 (Or.inl h)
                                                                · cases hb2 (Or.inr (Or.inl h))
                                                                · cases hb2 (Or.inr (Or.inr h))
                                                                · simp [h]) h64
                                                          · simp only [ite_true] at h64
                                                            cases fd1 with
                                                            | zero => simp [«$block_proof_bodies_65$fuel», option_diverge_none] at h64
                                                            | succ fd2 =>
                                                              simp only [«$block_proof_bodies_65$fuel»] at h64
                                                              exact step67 fd2 (by omega) true (fun _ => rfl) h64
                                                      cases b1
                                                      · simp only [Bool.false_eq_true, ite_false] at h58
                                                        cases fe1 with
                                                        | zero => simp [«$block_proof_bodies_63$fuel», option_diverge_none] at h58
                                                        | succ fe2 =>
                                                          simp only [«$block_proof_bodies_63$fuel»] at h58
                                                          exact step64 fe2 (by omega) (x.kind == ex_try) (by
                                                            rintro (h | h | h)
                                                            · cases hb1 (Or.inl h)
                                                            · cases hb1 (Or.inr h)
                                                            · simp [h]) h58
                                                      · simp only [ite_true] at h58
                                                        cases fe1 with
                                                        | zero => simp [«$block_proof_bodies_62$fuel», option_diverge_none] at h58
                                                        | succ fe2 =>
                                                          simp only [«$block_proof_bodies_62$fuel»] at h58
                                                          exact step64 fe2 (by omega) true (fun _ => rfl) h58
                                                  cases hk17 : (x.kind == ex_loop) <;>
                                                    simp only [ex_loop, «$block_ex_loop_0», Id.run, pure] at hk17
                                                  · simp only [hk17, Bool.false_eq_true, ite_false] at h55
                                                    cases ff1 with
                                                    | zero => simp [«$block_proof_bodies_57$fuel», option_diverge_none] at h55
                                                    | succ ff2 =>
                                                      simp only [«$block_proof_bodies_57$fuel»] at h55
                                                      cases hk18 : (x.kind == ex_for) <;>
                                                        simp only [ex_for, «$block_ex_for_0», Id.run, pure] at hk18
                                                      · simp only [hk18, Bool.false_eq_true, ite_false] at h55
                                                        cases ff2 with
                                                        | zero => simp [«$block_proof_bodies_60$fuel», option_diverge_none] at h55
                                                        | succ ff3 =>
                                                          simp only [«$block_proof_bodies_60$fuel»] at h55
                                                          cases ff3 with
                                                          | zero => simp [«$block_proof_bodies_61$fuel», option_diverge_none] at h55
                                                          | succ ff4 =>
                                                            simp only [«$block_proof_bodies_61$fuel»] at h55
                                                            exact step58 ff4 (by omega) false (by
                                                              rintro (h | ⟨h, _⟩) <;>
                                                                simp [h, ex_loop, «$block_ex_loop_0», ex_for, «$block_ex_for_0», Id.run, pure] at hk17 hk18) h55
                                                      · simp only [hk18, ite_true] at h55
                                                        cases ff2 with
                                                        | zero => simp [«$block_proof_bodies_59$fuel», option_diverge_none] at h55
                                                        | succ ff3 =>
                                                          simp only [«$block_proof_bodies_59$fuel»] at h55
                                                          cases ff3 with
                                                          | zero => simp [«$block_proof_bodies_61$fuel», option_diverge_none] at h55
                                                          | succ ff4 =>
                                                            simp only [«$block_proof_bodies_61$fuel»] at h55
                                                            exact step58 ff4 (by omega) (!bounded_for a x) (by
                                                              rintro (h | ⟨_, hbf⟩)
                                                              · simp [h, ex_loop, «$block_ex_loop_0», Id.run, pure] at hk17
                                                              · simp [hbf]) h55
                                                  · simp only [hk17, ite_true] at h55
                                                    cases ff1 with
                                                    | zero => simp [«$block_proof_bodies_56$fuel», option_diverge_none] at h55
                                                    | succ ff2 =>
                                                      simp only [«$block_proof_bodies_56$fuel»] at h55
                                                      exact step58 ff2 (by omega) true (fun _ => rfl) h55
                                              cases hk6 : (x.kind == ex_call) <;>
                                                simp only [ex_call, «$block_ex_call_0», Id.run, pure] at hk6
                                              · simp only [hk6, Bool.false_eq_true, ite_false] at h40
                                                cases fk7 with
                                                | zero => simp [«$block_proof_bodies_54$fuel», option_diverge_none] at h40
                                                | succ fk8 =>
                                                  simp only [«$block_proof_bodies_54$fuel»] at h40
                                                  exact step55 fk8 (by omega) false (fun h => by simp [h, ex_call, «$block_ex_call_0», Id.run, pure] at hk6) h40
                                              · simp only [hk6, ite_true] at h40
                                                cases fk7 with
                                                | zero => simp [«$block_proof_bodies_53$fuel», option_diverge_none] at h40
                                                | succ fk8 =>
                                                  simp only [«$block_proof_bodies_53$fuel»] at h40
                                                  exact step55 fk8 (by omega) (sites[i.toNat]? != some true) (fun _ => rfl) h40
                            · simp only [hltk, decide_false, Bool.false_eq_true, ite_false] at h40
                              have hkge : reached.size ≤ k.toNat := by
                                have := mt UInt64.lt_iff_toNat_lt.mpr hltk
                                rw [uint64_toNat_ofNat_eq hbsz64, hbsz] at this; omega
                              obtain ⟨hm, hsz', hscr⟩ := after_inner hlt fk1 (by omega) ins op u0 x hu0sz h40
                              exact ⟨hm, hsz', hscr, fun j id hkj hrj => by
                                have : j < reached.size := by
                                  apply Classical.byContradiction; intro hge
                                  simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrj
                                omega⟩
                      obtain ⟨hm, hsz', hlater, hcur⟩ := kloop fg3 (Nat.le_refl _) 0 false unproved husz (fun _ h => h) h35
                      refine ⟨hm, hsz', ?_⟩
                      intro idx hi' hge id hid; dsimp only; intro hst hend hun
                      by_cases heq : idx = i.toNat
                      · subst heq
                        obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hid
                        exact hcur j reached[j] (Nat.zero_le _) (by simp [hjlt]) hst hend hun
                      · exact hlater idx hi' (by omega) id hid hst hend hun
            cases ff with
            | zero => simp [«$block_proof_bodies_14$fuel», option_diverge_none] at h14
            | succ ff1 =>
              simp only [«$block_proof_bodies_14$fuel»] at h14
              have s17 (f1 : Nat) (hf1 : f1 < ff1.succ) (b : Bool)
                  (hb : (x.kind = ex_call ∨ x.kind = ex_index ∨ x.kind = ex_try ∨ x.kind = ex_assign ∨ x.kind = ex_handle ∨ x.kind = ex_loop ∨ x.kind = ex_for) → x.kind = ex_call → b = true)
                  (h17 : «$block_proof_bodies_17$fuel» (m := Option) f1 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b =
                    some (unproved', ops')) := by
                cases f1 with
                | zero => simp [«$block_proof_bodies_17$fuel», option_diverge_none] at h17
                | succ f1a =>
                  simp only [«$block_proof_bodies_17$fuel»] at h17
                  have s20 (f2 : Nat) (hf2 : f2 < f1a.succ) (b2 : Bool)
                      (hb2 : (x.kind = ex_call ∨ x.kind = ex_loop) → b2 = true)
                      (h20 : «$block_proof_bodies_20$fuel» (m := Option) f2 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b2 =
                        some (unproved', ops')) := by
                    cases f2 with
                    | zero => simp [«$block_proof_bodies_20$fuel», option_diverge_none] at h20
                    | succ f2a =>
                      simp only [«$block_proof_bodies_20$fuel»] at h20
                      have s23 (f3 : Nat) (hf3 : f3 < f2a.succ) (b3 : Bool)
                          (hb3 : (x.kind = ex_call ∨ x.kind = ex_loop ∨ x.kind = ex_for) → b3 = true)
                          (h23 : «$block_proof_bodies_23$fuel» (m := Option) f3 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b3 =
                            some (unproved', ops')) := by
                        cases f3 with
                        | zero => simp [«$block_proof_bodies_23$fuel», option_diverge_none] at h23
                        | succ f3a =>
                          simp only [«$block_proof_bodies_23$fuel»] at h23
                          have s26 (f4 : Nat) (hf4 : f4 < f3a.succ) (b4 : Bool)
                              (hb4 : (x.kind = ex_call ∨ x.kind = ex_loop ∨ x.kind = ex_for ∨ x.kind = ex_try) → b4 = true)
                              (h26 : «$block_proof_bodies_26$fuel» (m := Option) f4 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b4 =
                                some (unproved', ops')) := by
                            cases f4 with
                            | zero => simp [«$block_proof_bodies_26$fuel», option_diverge_none] at h26
                            | succ f4a =>
                              simp only [«$block_proof_bodies_26$fuel»] at h26
                              have s29 (f5 : Nat) (hf5 : f5 < f4a.succ) (b5 : Bool)
                                  (hb5 : (x.kind = ex_call ∨ x.kind = ex_loop ∨ x.kind = ex_for ∨ x.kind = ex_try ∨ x.kind = ex_handle) → b5 = true)
                                  (h29 : «$block_proof_bodies_29$fuel» (m := Option) f5 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b5 =
                                    some (unproved', ops')) := by
                                cases f5 with
                                | zero => simp [«$block_proof_bodies_29$fuel», option_diverge_none] at h29
                                | succ f5a =>
                                  simp only [«$block_proof_bodies_29$fuel»] at h29
                                  have s32 (f6 : Nat) (hf6 : f6 < f5a.succ) (b6 : Bool)
                                      (hb6 : (x.kind = ex_call ∨ x.kind = ex_loop ∨ x.kind = ex_for ∨ x.kind = ex_try ∨ x.kind = ex_handle ∨ x.kind = ex_assign) → b6 = true)
                                      (h32 : «$block_proof_bodies_32$fuel» (m := Option) f6 i (Nat.toUInt64 a.exprs.size) bodies reached i unproved x op a ops sites b6 =
                                        some (unproved', ops')) := by
                                    cases f6 with
                                    | zero => simp [«$block_proof_bodies_32$fuel», option_diverge_none] at h32
                                    | succ f6a =>
                                      simp only [«$block_proof_bodies_32$fuel»] at h32
                                      cases b6
                                      · simp only [Bool.false_eq_true, ite_false] at h32
                                        cases f6a with
                                        | zero => simp [«$block_proof_bodies_34$fuel», option_diverge_none] at h32
                                        | succ f6b =>
                                          simp only [«$block_proof_bodies_34$fuel»] at h32
                                          exact after35 f6b (by omega) (x.kind == ex_index) (by
                                            rintro (h | h | h | h | h | h | h)
                                            · cases hb6 (Or.inl h)
                                            · simp [h]
                                            · cases hb6 (Or.inr (Or.inr (Or.inr (Or.inl h))))
                                            · cases hb6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                                            · cases hb6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                                            · cases hb6 (Or.inr (Or.inl h))
                                            · cases hb6 (Or.inr (Or.inr (Or.inl h)))) h32
                                      · simp only [ite_true] at h32
                                        cases f6a with
                                        | zero => simp [«$block_proof_bodies_33$fuel», option_diverge_none] at h32
                                        | succ f6b =>
                                          simp only [«$block_proof_bodies_33$fuel»] at h32
                                          exact after35 f6b (by omega) true (fun _ => rfl) h32
                                  cases b5
                                  · simp only [Bool.false_eq_true, ite_false] at h29
                                    cases f5a with
                                    | zero => simp [«$block_proof_bodies_31$fuel», option_diverge_none] at h29
                                    | succ f5b =>
                                      simp only [«$block_proof_bodies_31$fuel»] at h29
                                      exact s32 f5b (by omega) (x.kind == ex_assign) (by
                                        rintro (h | h | h | h | h | h)
                                        · cases hb5 (Or.inl h)
                                        · cases hb5 (Or.inr (Or.inl h))
                                        · cases hb5 (Or.inr (Or.inr (Or.inl h)))
                                        · cases hb5 (Or.inr (Or.inr (Or.inr (Or.inl h))))
                                        · cases hb5 (Or.inr (Or.inr (Or.inr (Or.inr h))))
                                        · simp [h]) h29
                                  · simp only [ite_true] at h29
                                    cases f5a with
                                    | zero => simp [«$block_proof_bodies_30$fuel», option_diverge_none] at h29
                                    | succ f5b =>
                                      simp only [«$block_proof_bodies_30$fuel»] at h29
                                      exact s32 f5b (by omega) true (fun _ => rfl) h29
                              cases b4
                              · simp only [Bool.false_eq_true, ite_false] at h26
                                cases f4a with
                                | zero => simp [«$block_proof_bodies_28$fuel», option_diverge_none] at h26
                                | succ f4b =>
                                  simp only [«$block_proof_bodies_28$fuel»] at h26
                                  exact s29 f4b (by omega) (x.kind == ex_handle) (by
                                    rintro (h | h | h | h | h)
                                    · cases hb4 (Or.inl h)
                                    · cases hb4 (Or.inr (Or.inl h))
                                    · cases hb4 (Or.inr (Or.inr (Or.inl h)))
                                    · cases hb4 (Or.inr (Or.inr (Or.inr h)))
                                    · simp [h]) h26
                              · simp only [ite_true] at h26
                                cases f4a with
                                | zero => simp [«$block_proof_bodies_27$fuel», option_diverge_none] at h26
                                | succ f4b =>
                                  simp only [«$block_proof_bodies_27$fuel»] at h26
                                  exact s29 f4b (by omega) true (fun _ => rfl) h26
                          cases b3
                          · simp only [Bool.false_eq_true, ite_false] at h23
                            cases f3a with
                            | zero => simp [«$block_proof_bodies_25$fuel», option_diverge_none] at h23
                            | succ f3b =>
                              simp only [«$block_proof_bodies_25$fuel»] at h23
                              exact s26 f3b (by omega) (x.kind == ex_try) (by
                                rintro (h | h | h | h)
                                · cases hb3 (Or.inl h)
                                · cases hb3 (Or.inr (Or.inl h))
                                · cases hb3 (Or.inr (Or.inr h))
                                · simp [h]) h23
                          · simp only [ite_true] at h23
                            cases f3a with
                            | zero => simp [«$block_proof_bodies_24$fuel», option_diverge_none] at h23
                            | succ f3b =>
                              simp only [«$block_proof_bodies_24$fuel»] at h23
                              exact s26 f3b (by omega) true (fun _ => rfl) h23
                      cases b2
                      · simp only [Bool.false_eq_true, ite_false] at h20
                        cases f2a with
                        | zero => simp [«$block_proof_bodies_22$fuel», option_diverge_none] at h20
                        | succ f2b =>
                          simp only [«$block_proof_bodies_22$fuel»] at h20
                          exact s23 f2b (by omega) (x.kind == ex_for) (by
                            rintro (h | h | h)
                            · cases hb2 (Or.inl h)
                            · cases hb2 (Or.inr h)
                            · simp [h]) h20
                      · simp only [ite_true] at h20
                        cases f2a with
                        | zero => simp [«$block_proof_bodies_21$fuel», option_diverge_none] at h20
                        | succ f2b =>
                          simp only [«$block_proof_bodies_21$fuel»] at h20
                          exact s23 f2b (by omega) true (fun _ => rfl) h20
                  cases b
                  · simp only [Bool.false_eq_true, ite_false] at h17
                    cases f1a with
                    | zero => simp [«$block_proof_bodies_19$fuel», option_diverge_none] at h17
                    | succ f1b =>
                      simp only [«$block_proof_bodies_19$fuel»] at h17
                      exact s20 f1b (by omega) (x.kind == ex_loop) (by
                        rintro (h | h)
                        · cases hb (Or.inl h) h
                        · simp [h]) h17
                  · simp only [ite_true] at h17
                    cases f1a with
                    | zero => simp [«$block_proof_bodies_18$fuel», option_diverge_none] at h17
                    | succ f1b =>
                      simp only [«$block_proof_bodies_18$fuel»] at h17
                      exact s20 f1b (by omega) true (fun _ => rfl) h17
              cases op
              · simp only [Bool.false_eq_true, ite_false] at h14
                cases ff1 with
                | zero => simp [«$block_proof_bodies_16$fuel», option_diverge_none] at h14
                | succ ff2 =>
                  simp only [«$block_proof_bodies_16$fuel»] at h14
                  exact s17 ff2 (by omega) (x.kind == ex_call) (fun _ h6 => by simp [h6]) h14
              · simp only [ite_true] at h14
                cases ff1 with
                | zero => simp [«$block_proof_bodies_15$fuel», option_diverge_none] at h14
                | succ ff2 =>
                  simp only [«$block_proof_bodies_15$fuel»] at h14
                  exact s17 ff2 (by omega) true (fun _ _ => rfl) h14
          cases hk11 : (a.exprs[i.toNat].kind == ex_binary) <;>
            simp only [ex_binary, «$block_ex_binary_0», Id.run, pure] at hk11
          · simp only [hk11, Bool.false_eq_true, ite_false] at hrun
            cases f2 with
            | zero => simp [«$block_proof_bodies_13$fuel», option_diverge_none] at hrun
            | succ f3 =>
              simp only [«$block_proof_bodies_13$fuel»] at hrun
              exact after14 f3 (by omega) (x.kind == ex_unary) hrun
          · simp only [hk11, ite_true] at hrun
            cases f2 with
            | zero => simp [«$block_proof_bodies_12$fuel», option_diverge_none] at hrun
            | succ f3 =>
              simp only [«$block_proof_bodies_12$fuel»] at hrun
              exact after14 f3 (by omega) true hrun
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hrun
        have hge : a.exprs.size ≤ i.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hlt
          rw [uint64_toNat_ofNat_eq hexprs64] at this; omega
        cases f1 with
        | zero => simp [«$block_proof_bodies_11$fuel», option_diverge_none] at hrun
        | succ f2 =>
          simp only [«$block_proof_bodies_11$fuel», pure, Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          exact ⟨fun _ h => h, husz, fun idx hi hle => by omega⟩

theorem proof_bodies_screens (fuel : Nat) (a : Ast) (calls : Array ProofCall)
    (sites : Array Bool) (ops ops' : Array ExprNode) (unproved : Array Bool) (id : UInt32)
    (hfns : a.fns.size < 2^64) (hexprs : a.exprs.size < 2^32) (hcalls : calls.size < 2^64)
    (hrun : «proof_bodies$fuel» (m := Option) fuel a calls sites ops = some (unproved, ops'))
    (hr : ProofReachable a calls.toList id)
    (hok : unproved[id.toNat]? ≠ some true) :
    ∀ idx (hi : idx < a.exprs.size),
      let f := fn_node a id
      let x := a.exprs[idx]
      f.start ≤ x.start → x.end ≤ f.end → BodyScreened a sites f idx x := by
  cases fuel with
  | zero => simp [«proof_bodies$fuel», option_diverge_none] at hrun
  | succ f0 =>
    simp only [«proof_bodies$fuel»] at hrun
    cases f0 with
    | zero => simp [«$block_proof_bodies_0$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_proof_bodies_0$fuel»] at hrun
      obtain ⟨reached, hreach, hrest⟩ := option_bind_some_inv hrun
      obtain ⟨hreach_iff, hr_le⟩ := proof_reach_sound_le f1 a calls reached hfns hcalls hreach
      have hrmem : id ∈ reached.toList := (hreach_iff id).mpr hr
      have hreach_lt : ∀ r ∈ reached.toList, r.toNat < a.fns.size := fun r hr' => by
        have := (hreach_iff r).mp hr'
        cases this with
        | root _ _ _ ht => exact ht
        | step _ _ _ _ ht => exact ht
      have hfns_eq := uint64_toNat_ofNat_eq hfns
      obtain ⟨u0, f2, hu0sz, _, h3⟩ := proof_bodies_unproved_init f1 a 0 (Nat.toUInt64 a.fns.size)
        reached (Array.emptyWithCapacity 0) unproved ops ops' sites hfns_eq hrest
      have hu0_sz : u0.size = a.fns.size := by simpa [hfns_eq] using hu0sz
      cases f2 with
      | zero => simp [«$block_proof_bodies_3$fuel», option_diverge_none] at h3
      | succ f3 =>
        simp only [«$block_proof_bodies_3$fuel»] at h3
        have hrlt : reached.size < 2^64 := by omega
        obtain ⟨b0, f4, hb0sz, hb0, h7⟩ := proof_bodies_fn_init f3 a 0 (Nat.toUInt64 reached.size)
          (Array.emptyWithCapacity 0) reached u0 unproved ops ops' sites
          (uint64_toNat_ofNat_eq hrlt) (Nat.zero_le _)
          rfl (by intro k hk; simp at hk) h3
        cases f4 with
        | zero => simp [«$block_proof_bodies_7$fuel», option_diverge_none] at h7
        | succ f5 =>
          simp only [«$block_proof_bodies_7$fuel»] at h7
          obtain ⟨_, _, hscr⟩ := proof_bodies_inner_and_outer a b0 reached sites hb0 hb0sz hr_le hreach_lt hfns hexprs
            f5 0 u0 unproved ops ops' hu0_sz h7
          intro idx hi
          dsimp only
          intro hst hend
          exact hscr idx hi (Nat.zero_le _) id hrmem hst hend hok

private theorem walk_append {p : Program} {active m1 m2 m3 : List UInt32} {xs ys : List Site}
    (w1 : Walk p active m1 xs m2) (w2 : Walk p active m2 ys m3) :
    Walk p active m1 (xs ++ ys) m3 := by
  induction w1 with
  | done => exact w2
  | builtin hc _ ih => exact .builtin hc (ih w2)
  | cached hc hm _ ih => exact .cached hc hm (ih w2)
  | fresh hc hm hh he wb _ _ ihRest => exact .fresh hc hm hh he wb (ihRest w2)

private theorem walk_congr_memo {p : Program} {active m1 m2 o1 : List UInt32} {pending : List Site}
    (hm : ∀ x, x ∈ m1 ↔ x ∈ m2) (w : Walk p active m1 pending o1) :
    ∃ o2, (∀ x, x ∈ o1 ↔ x ∈ o2) ∧ Walk p active m2 pending o2 := by
  induction w generalizing m2 with
  | done => exact ⟨m2, hm, .done⟩
  | builtin hc _ ih =>
    obtain ⟨o2, ho, w2⟩ := ih hm
    exact ⟨o2, ho, .builtin hc w2⟩
  | cached hc hmem _ ih =>
    obtain ⟨o2, ho, w2⟩ := ih hm
    exact ⟨o2, ho, .cached hc ((hm _).mp hmem) w2⟩
  | fresh hc hnot hh he _ _ ihBody ihRest =>
    obtain ⟨mid2, hmid, wb2⟩ := ihBody hm
    obtain ⟨o2, ho, wr2⟩ := ihRest (m2 := _ :: mid2) (fun x => by
      simp only [List.mem_cons]; exact or_congr_right (hmid x))
    exact ⟨o2, ho, .fresh hc (fun h2 => hnot ((hm _).mpr h2)) hh he wb2 wr2⟩

private structure StateRel (a : Ast) (state : Array Visit) (active memo : List UInt32) : Prop where
  size_eq : state.size = a.fns.size
  size_bound : a.fns.size ≤ Vesper.none.toNat
  disjoint_flags : ∀ i (h : i < state.size), (state[i]).active = false ∨ (state[i]).checked = false
  active_iff : ∀ id : UInt32, id ∈ active ↔ ∃ v, state[id.toNat]? = some v ∧ v.active = true
  memo_iff : ∀ id : UInt32, id ∈ memo ↔ ∃ v, state[id.toNat]? = some v ∧ v.checked = true

private theorem stateRel_enter {a : Ast} {state : Array Visit} {active memo : List UInt32}
    {id : UInt32} {v : Visit}
    (rel : StateRel a state active memo)
    (hget : state[id.toNat]? = some v) (hchk : v.checked = false) (_hact : v.active = false) :
    StateRel a (state.setIfInBounds id.toNat ⟨true, false⟩) (id :: active) memo := by
  have hlt : id.toNat < state.size := by
    apply Classical.byContradiction; intro hge
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  refine ⟨by simp [rel.size_eq], rel.size_bound, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_setIfInBounds] at hi
    by_cases heq : i = id.toNat
    · subst heq; simp [Array.getElem_setIfInBounds, hlt]
    · have hne : id.toNat ≠ i := fun e => heq e.symm
      rw [Array.getElem_setIfInBounds]
      simp only [hne, ↓reduceDIte]
      exact rel.disjoint_flags i hi
  · intro x
    simp only [List.mem_cons]
    by_cases hxeq : x = id
    · subst hxeq; simp [Array.getElem?_setIfInBounds, hlt]
    · have hnat : id.toNat ≠ x.toNat := fun e => hxeq (u32_eq_of_toNat_eq e.symm)
      simp [hxeq, Array.getElem?_setIfInBounds, hnat, rel.active_iff]
  · intro x
    by_cases hxeq : x = id
    · subst hxeq
      simp only [Array.getElem?_setIfInBounds, hlt, ite_true, Option.some.injEq,
        exists_eq_left', Bool.false_eq_true, iff_false]
      intro hm
      obtain ⟨v', hv', hc'⟩ := (rel.memo_iff x).mp hm
      rw [hget] at hv'; cases hv'
      simp [hchk] at hc'
    · have hnat : id.toNat ≠ x.toNat := fun e => hxeq (u32_eq_of_toNat_eq e.symm)
      simp [Array.getElem?_setIfInBounds, hnat, rel.memo_iff]

private theorem stateRel_finish {a : Ast} {state : Array Visit} {active memo : List UInt32}
    {id : UInt32} (rel : StateRel a state (id :: active) memo)
    (hnot_active : id ∉ active) (hlt : id.toNat < state.size) :
    StateRel a (state.setIfInBounds id.toNat ⟨false, true⟩) active (id :: memo) := by
  refine ⟨by simp [rel.size_eq], rel.size_bound, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_setIfInBounds] at hi
    by_cases heq : i = id.toNat
    · subst heq; simp [Array.getElem_setIfInBounds, hlt]
    · have hne : id.toNat ≠ i := fun e => heq e.symm
      rw [Array.getElem_setIfInBounds]
      simp only [hne, ↓reduceDIte]
      exact rel.disjoint_flags i hi
  · intro x
    by_cases hxeq : x = id
    · subst hxeq
      simp [Array.getElem?_setIfInBounds, hlt, hnot_active]
    · have hnat : id.toNat ≠ x.toNat := fun e => hxeq (u32_eq_of_toNat_eq e.symm)
      have hact := rel.active_iff x
      simp only [List.mem_cons, hxeq, false_or] at hact
      simp only [Array.getElem?_setIfInBounds, hnat, ite_false]
      exact hact
  · intro x
    simp only [List.mem_cons]
    by_cases hxeq : x = id
    · subst hxeq; simp [Array.getElem?_setIfInBounds, hlt]
    · have hnat : id.toNat ≠ x.toNat := fun e => hxeq (u32_eq_of_toNat_eq e.symm)
      simp [hxeq, Array.getElem?_setIfInBounds, hnat, rel.memo_iff]

private theorem children_from_index (calls : Array ProofCall) (id : UInt32) (i : Nat)
    (hi : i < calls.size) :
    ((calls.toList.drop i).filter (fun c => c.owner == id)).map siteOfCall =
      (if calls[i].owner == id then [siteOfCall calls[i]] else []) ++
      ((calls.toList.drop (i + 1)).filter (fun c => c.owner == id)).map siteOfCall := by
  have hd : calls.toList.drop i = calls[i] :: calls.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    rfl
  rw [hd]
  cases h : (calls[i].owner == id) <;> simp [h]

private theorem roots_from_index (calls : Array ProofCall) (i : Nat) (hi : i < calls.size) :
    ((calls.toList.drop i).filter ProofCall.erased).map siteOfCall =
      (if calls[i].erased then [siteOfCall calls[i]] else []) ++
      ((calls.toList.drop (i + 1)).filter ProofCall.erased).map siteOfCall := by
  have hd : calls.toList.drop i = calls[i] :: calls.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    rfl
  rw [hd]
  cases h : calls[i].erased <;> simp [h]

private theorem children_astProgram (a : Ast) (calls : Array ProofCall) (id : UInt32) :
    children (astProgram a calls) id =
      (calls.toList.filter (fun c => c.owner == id)).map siteOfCall := by
  simp only [children, astProgram]
  induction calls.toList with
  | nil => simp [List.filter, List.map]
  | cons c cs ih =>
    have ho : (siteOfCall c).owner = c.owner := by simp only [siteOfCall]; cases c.kind <;> rfl
    cases h : (c.owner == id) <;> simp [List.filter, List.map, ho, h, ih]

private theorem roots_astProgram (a : Ast) (calls : Array ProofCall) :
    roots (astProgram a calls) =
      (calls.toList.filter ProofCall.erased).map siteOfCall := by
  simp only [roots, astProgram]
  induction calls.toList with
  | nil => simp [List.filter, List.map]
  | cons c cs ih =>
    have he : (siteOfCall c).erased = c.erased := by simp only [siteOfCall]; cases c.kind <;> rfl
    cases h : c.erased <;> simp [List.filter, List.map, he, h, ih]

theorem total_sound (fuel : Nat) (a : Ast) (call : ProofCall) (calls : Array ProofCall)
    (unproved : Array Bool) (state state' : Array Visit) (active memo : List UInt32)
    (hcalls : calls.size < 2^64)
    (rel : StateRel a state active memo)
    (hrun : «total$fuel» (m := Option) fuel a call calls unproved state = some (true, state')) :
    ∃ out, StateRel a state' active out ∧
      Walk (astProgram a calls) active memo [siteOfCall call] out ∧
      (∀ id ∈ out, id ∉ memo → unproved[id.toNat]? ≠ some true) := by
  induction fuel using Nat.strongRecOn generalizing call state state' active memo with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [«total$fuel», option_diverge_none] at hrun
    | succ fuel =>
      simp only [«total$fuel»] at hrun
      cases fuel with
      | zero => simp [«$block_total_0$fuel», option_diverge_none] at hrun
      | succ f0 =>
        simp only [«$block_total_0$fuel»] at hrun
        cases hk : call.kind
        · simp only [hk] at hrun
          cases f0 with
          | zero => simp [«$block_total_2$fuel», option_diverge_none] at hrun
          | succ f1 =>
            simp only [«$block_total_2$fuel», pure, Option.some.injEq, Prod.mk.injEq] at hrun
            obtain ⟨_, rfl⟩ := hrun
            exact ⟨memo, rel, .builtin (classify_siteOfCall_intrinsic call hk) .done, fun _ h1 h2 => absurd h1 h2⟩
        · simp only [hk] at hrun
          cases f0 with
          | zero => simp [«$block_total_4$fuel», option_diverge_none] at hrun
          | succ f1 =>
            simp only [«$block_total_4$fuel»] at hrun
            cases f1 with
            | zero => simp [«$block_total_1$fuel», option_diverge_none] at hrun
            | succ f2 =>
              simp only [«$block_total_1$fuel»] at hrun
              let id := call.target
              have hidx := widenIndex_eq id
              rw [show (UInt64.ofInt (Int.ofNat id.toNat)).toNat = id.toNat from hidx] at hrun
              cases hget : state[id.toNat]? with
              | none =>
                simp only [hget] at hrun
                cases f2 <;> simp [«$block_total_9$fuel», option_diverge_none, pure] at hrun
              | some v =>
                simp only [hget] at hrun
                have hlt : id.toNat < state.size := by
                  apply Classical.byContradiction; intro hge
                  simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                have hlt_fns : id.toNat < a.fns.size := by rw [← rel.size_eq]; exact hlt
                have hne_none : id ≠ Vesper.none := by
                  intro heq; rw [heq] at hlt_fns; have := rel.size_bound; omega
                have hcls : classify (siteOfCall call) Vesper.none = .CheckedCallee :=
                  classify_siteOfCall_callee call hk hne_none
                cases f2 with
                | zero => simp [«$block_total_8$fuel», option_diverge_none] at hrun
                | succ f3 =>
                  simp only [«$block_total_8$fuel»] at hrun
                  cases f3 with
                  | zero => simp [«$block_total_7$fuel», option_diverge_none] at hrun
                  | succ f4 =>
                    simp only [«$block_total_7$fuel»] at hrun
                    cases hchk : v.checked
                    · simp only [hchk, Bool.false_eq_true, ite_false] at hrun
                      cases f4 with
                      | zero => simp [«$block_total_12$fuel», option_diverge_none] at hrun
                      | succ f5 =>
                        simp only [«$block_total_12$fuel»] at hrun
                        cases f5 with
                        | zero => simp [«$block_total_13$fuel», option_diverge_none] at hrun
                        | succ f6 =>
                          simp only [«$block_total_13$fuel»] at hrun
                          cases hact : v.active
                          · cases hp : pure_signature a call.target
                            · simp only [hact, hp, proof_step_eq, Bool.not_false, Bool.true_and,
                                ite_true] at hrun
                              cases f6 <;> simp [«$block_total_15$fuel», option_diverge_none, pure] at hrun
                            · simp only [hact, hp, proof_step_eq, Bool.not_false, Bool.true_and,
                                Bool.not_true, Bool.false_eq_true, ite_false] at hrun
                              cases f6 with
                              | zero => simp [«$block_total_16$fuel», option_diverge_none] at hrun
                              | succ f7 =>
                                simp only [«$block_total_16$fuel»] at hrun
                                cases f7 with
                                | zero => simp [«$block_total_17$fuel», option_diverge_none] at hrun
                                | succ f8 =>
                                  simp only [«$block_total_17$fuel»] at hrun
                                  rw [show (UInt64.ofInt (Int.ofNat id.toNat)).toNat = id.toNat from hidx] at hrun
                                  simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
                                  cases f8 with
                                  | zero => simp [«$block_total_20$fuel», option_diverge_none] at hrun
                                  | succ f9 =>
                                    simp only [«$block_total_20$fuel»] at hrun
                                    cases f9 with
                                    | zero => simp [«$block_total_21$fuel», option_diverge_none] at hrun
                                    | succ f10 =>
                                      simp only [«$block_total_21$fuel»] at hrun
                                      let state1 := state.setIfInBounds id.toNat ⟨true, false⟩
                                      have hrel1 : StateRel a state1 (id :: active) memo :=
                                        stateRel_enter rel hget hchk hact
                                      have hnot_memo : id ∉ memo := by
                                        intro hm
                                        obtain ⟨v', hv', hc'⟩ := (rel.memo_iff id).mp hm
                                        rw [hget] at hv'; cases hv'; simp [hchk] at hc'
                                      have hnot_active : id ∉ active := by
                                        intro ha
                                        obtain ⟨v', hv', ha'⟩ := (rel.active_iff id).mp ha
                                        rw [hget] at hv'; cases hv'; simp [hact] at ha'
                                      have hhdr : (astProgram a calls).headers id = some (astHeader a id) := by
                                        simp [astProgram, hidx, hlt_fns]
                                      have henter : enter active id Vesper.none (astHeader a id) = true := by
                                        rw [emitted_entry]
                                        exact ⟨hnot_active, (pure_signature_exact a id).2.mp hp⟩
                                      have scan_children : ∀ (fi : Nat), fi < f10.succ →
                                          ∀ (i : UInt64) (st : Array Visit) (mm : List UInt32),
                                          StateRel a st (id :: active) mm →
                                          «$block_total_23$fuel» (m := Option) fi i (Nat.toUInt64 calls.size)
                                            id (UInt64.ofInt (Int.ofNat id.toNat)) a calls st unproved = some (true, state') →
                                          ∃ out, StateRel a state' active out ∧
                                            Walk (astProgram a calls) (id :: active) mm
                                              (((calls.toList.drop i.toNat).filter (fun c => c.owner == id)).map siteOfCall)
                                              (out.filter (fun x => x != id)) ∧
                                            id ∈ out ∧
                                            (∀ x ∈ out, x ∉ mm → unproved[x.toNat]? ≠ some true) := by
                                        intro fi
                                        induction fi using Nat.strongRecOn with
                                        | ind fi ihc =>
                                          intro hfi i st mm relst hsc
                                          cases fi with
                                          | zero => simp [«$block_total_23$fuel», option_diverge_none] at hsc
                                          | succ fi1 =>
                                            simp only [«$block_total_23$fuel»] at hsc
                                            by_cases hlti : i < Nat.toUInt64 calls.size
                                            · simp only [hlti, decide_true, ite_true] at hsc
                                              have hi : i.toNat < calls.size := by
                                                rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlti; exact hlti
                                              have hiadd := uint64_add_one_toNat hlti
                                              cases fi1 with
                                              | zero => simp [«$block_total_24$fuel», option_diverge_none] at hsc
                                              | succ fi2 =>
                                                simp only [«$block_total_24$fuel»,
                                                  show calls[i.toNat]? = some calls[i.toNat] by simp [hi]] at hsc
                                                cases fi2 with
                                                | zero => simp [«$block_total_27$fuel», option_diverge_none] at hsc
                                                | succ fi3 =>
                                                  simp only [«$block_total_27$fuel»] at hsc
                                                  have hdrop := children_from_index calls id i.toNat hi
                                                  cases hown : (calls[i.toNat].owner == id)
                                                  · simp only [hown, Bool.false_eq_true, ite_false] at hsc
                                                    cases fi3 with
                                                    | zero => simp [«$block_total_30$fuel», option_diverge_none] at hsc
                                                    | succ fi4 =>
                                                      simp only [«$block_total_30$fuel»] at hsc
                                                      cases fi4 with
                                                      | zero => simp [«$block_total_31$fuel», option_diverge_none] at hsc
                                                      | succ fi5 =>
                                                        simp only [«$block_total_31$fuel», Bool.false_eq_true, ite_false] at hsc
                                                        cases fi5 with
                                                        | zero => simp [«$block_total_33$fuel», option_diverge_none] at hsc
                                                        | succ fi6 =>
                                                          simp only [«$block_total_33$fuel»] at hsc
                                                          cases fi6 with
                                                          | zero => simp [«$block_total_34$fuel», option_diverge_none] at hsc
                                                          | succ fi7 =>
                                                            simp only [«$block_total_34$fuel»] at hsc
                                                            cases fi7 with
                                                            | zero => simp [«$block_total_26$fuel», option_diverge_none] at hsc
                                                            | succ fi8 =>
                                                              simp only [«$block_total_26$fuel»] at hsc
                                                              cases fi8 with
                                                              | zero => simp [«$block_total_36$fuel», option_diverge_none] at hsc
                                                              | succ fi9 =>
                                                                simp only [«$block_total_36$fuel»] at hsc
                                                                obtain ⟨out, hrout, hw, hidin, hunp⟩ := ihc fi9 (by omega) (by omega) (i + 1) st mm relst hsc
                                                                rw [hiadd] at hw
                                                                rw [hdrop, hown]
                                                                exact ⟨out, hrout, by simpa using hw, hidin, hunp⟩
                                                  · simp only [hown, ite_true] at hsc
                                                    cases fi3 with
                                                    | zero => simp [«$block_total_29$fuel», option_diverge_none] at hsc
                                                    | succ fi4 =>
                                                      simp only [«$block_total_29$fuel»] at hsc
                                                      obtain ⟨⟨res, st1⟩, hcall, hrest⟩ := option_bind_some_inv hsc
                                                      cases fi4 with
                                                      | zero => simp [«$block_total_31$fuel», option_diverge_none] at hrest
                                                      | succ fi5 =>
                                                        simp only [«$block_total_31$fuel»] at hrest
                                                        cases res
                                                        · simp only [Bool.not_false, ite_true] at hrest
                                                          cases fi5 <;> simp [«$block_total_32$fuel», option_diverge_none, pure] at hrest
                                                        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrest
                                                          cases fi5 with
                                                          | zero => simp [«$block_total_33$fuel», option_diverge_none] at hrest
                                                          | succ fi6 =>
                                                            simp only [«$block_total_33$fuel»] at hrest
                                                            cases fi6 with
                                                            | zero => simp [«$block_total_34$fuel», option_diverge_none] at hrest
                                                            | succ fi7 =>
                                                              simp only [«$block_total_34$fuel»] at hrest
                                                              cases fi7 with
                                                              | zero => simp [«$block_total_26$fuel», option_diverge_none] at hrest
                                                              | succ fi8 =>
                                                                simp only [«$block_total_26$fuel»] at hrest
                                                                cases fi8 with
                                                                | zero => simp [«$block_total_36$fuel», option_diverge_none] at hrest
                                                                | succ fi9 =>
                                                                  simp only [«$block_total_36$fuel»] at hrest
                                                                  obtain ⟨mm1, hrmm1, hw1, hunp1⟩ := ih _ (by omega) calls[i.toNat] st st1 (id :: active) mm relst hcall
                                                                  obtain ⟨out, hrout, hw2, hidin, hunp2⟩ := ihc fi9 (by omega) (by omega) (i + 1) st1 mm1 hrmm1 hrest
                                                                  rw [hiadd] at hw2
                                                                  rw [hdrop, hown]
                                                                  refine ⟨out, hrout, walk_append hw1 hw2, hidin, ?_⟩
                                                                  intro x hxo hxn
                                                                  by_cases hxm1 : x ∈ mm1
                                                                  · exact hunp1 x hxm1 hxn
                                                                  · exact hunp2 x hxo hxm1
                                            · have hige : calls.size ≤ i.toNat := by
                                                rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlti; omega
                                              simp only [hlti, decide_false, Bool.false_eq_true, ite_false] at hsc
                                              cases fi1 with
                                              | zero => simp [«$block_total_25$fuel», option_diverge_none] at hsc
                                              | succ fi2 =>
                                                simp only [«$block_total_25$fuel»] at hsc
                                                rw [show (UInt64.ofInt (Int.ofNat id.toNat)).toNat = id.toNat from hidx] at hsc
                                                cases hun : (unproved[id.toNat]? == some true)
                                                · simp only [hun, Bool.false_eq_true, ite_false] at hsc
                                                  cases fi2 with
                                                  | zero => simp [«$block_total_38$fuel», option_diverge_none] at hsc
                                                  | succ fi3 =>
                                                    simp only [«$block_total_38$fuel»] at hsc
                                                    cases fi3 with
                                                    | zero => simp [«$block_total_39$fuel», option_diverge_none] at hsc
                                                    | succ fi4 =>
                                                      simp only [«$block_total_39$fuel», pure, Option.some.injEq, Prod.mk.injEq] at hsc
                                                      obtain ⟨_, rfl⟩ := hsc
                                                      rw [show (UInt64.ofInt (Int.ofNat id.toNat)).toNat = id.toNat from hidx]
                                                      have hst_lt : id.toNat < st.size := by rw [relst.size_eq]; exact hlt_fns
                                                      have hrel_fin := stateRel_finish relst hnot_active hst_lt
                                                      have hdrop_nil : calls.toList.drop i.toNat = [] :=
                                                        List.drop_eq_nil_of_le (by simpa using hige)
                                                      have hid_not_mm : id ∉ mm := by
                                                        intro hm
                                                        obtain ⟨vm, hvm, hcm⟩ := (relst.memo_iff id).mp hm
                                                        obtain ⟨va, hva, ham⟩ := (relst.active_iff id).mp (by simp)
                                                        rw [hvm] at hva; cases hva
                                                        have hdis := relst.disjoint_flags id.toNat hst_lt
                                                        rw [Array.getElem?_eq_getElem hst_lt] at hvm
                                                        cases hvm
                                                        simp [ham, hcm] at hdis
                                                      have hfilt : (id :: mm).filter (fun x => x != id) = mm := by
                                                        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
                                                        apply List.filter_eq_self.mpr
                                                        intro x hx
                                                        simp [bne_iff_ne]
                                                        intro heq; subst heq; exact hid_not_mm hx
                                                      refine ⟨id :: mm, hrel_fin, ?_, by simp, ?_⟩
                                                      · rw [hdrop_nil, hfilt]; exact .done
                                                      · intro x hx hxn
                                                        rcases List.mem_cons.mp hx with rfl | hxm
                                                        · simpa using hun
                                                        · exact absurd hxm hxn
                                                · simp only [hun, ite_true] at hsc
                                                  cases fi2 <;> simp [«$block_total_37$fuel», option_diverge_none, pure] at hsc
                                      obtain ⟨out, hrout, hw_body, hid_in, hunp_all⟩ := scan_children f10 (by omega) 0 state1 memo hrel1 hrun
                                      have hchild := children_astProgram a calls id
                                      have hmem_eq : ∀ x, x ∈ (id :: out.filter (fun y => y != id)) ↔ x ∈ out := by
                                        intro x
                                        simp only [List.mem_cons, List.mem_filter, bne_iff_ne]
                                        constructor
                                        · rintro (rfl | ⟨hx, _⟩) <;> assumption
                                        · intro hx
                                          by_cases heq : x = id
                                          · exact Or.inl heq
                                          · exact Or.inr ⟨hx, heq⟩
                                      have hw_body' : Walk (astProgram a calls) (id :: active) memo
                                          (children (astProgram a calls) id) (out.filter (fun x => x != id)) := by
                                        rw [hchild]; simpa using hw_body
                                      have hrout' : StateRel a state' active (id :: out.filter (fun x => x != id)) :=
                                        ⟨hrout.size_eq, hrout.size_bound, hrout.disjoint_flags, hrout.active_iff,
                                          fun x => by rw [hmem_eq]; exact hrout.memo_iff x⟩
                                      have htgt_eq : (siteOfCall call).target = id := by simp [siteOfCall, hk, id]
                                      have hw_fresh0 : Walk (astProgram a calls) active memo [siteOfCall call]
                                          ((siteOfCall call).target :: out.filter (fun x => x != id)) :=
                                        .fresh hcls (by rw [htgt_eq]; exact hnot_memo) (by rw [htgt_eq]; exact hhdr)
                                          (by rw [htgt_eq]; exact henter) (by rw [htgt_eq]; exact hw_body') .done
                                      rw [htgt_eq] at hw_fresh0
                                      exact ⟨id :: out.filter (fun x => x != id), hrout', hw_fresh0,
                                        fun x hx hxn => hunp_all x ((hmem_eq x).mp hx) hxn⟩
                          · simp only [hact, proof_step_eq, Bool.not_true, Bool.false_and,
                              Bool.not_false, ite_true] at hrun
                            cases f6 <;> simp [«$block_total_15$fuel», option_diverge_none, pure] at hrun
                    · simp only [hchk, ite_true] at hrun
                      cases f4 with
                      | zero => simp [«$block_total_11$fuel», option_diverge_none] at hrun
                      | succ f5 =>
                        simp only [«$block_total_11$fuel», pure, Option.some.injEq, Prod.mk.injEq] at hrun
                        obtain ⟨_, rfl⟩ := hrun
                        have hm : id ∈ memo := (rel.memo_iff id).mpr ⟨v, hget, hchk⟩
                        have htgt_eq : (siteOfCall call).target = id := by simp [siteOfCall, hk, id]
                        exact ⟨memo, rel, .cached hcls (by rw [htgt_eq]; exact hm) .done, fun _ h1 h2 => absurd h1 h2⟩
        · simp only [hk] at hrun
          cases f0 <;> simp [«$block_total_3$fuel», option_diverge_none, pure] at hrun

theorem no_root_gate (a : Ast) (calls : Array ProofCall) (error : Option GateDiagnostic)
    (ops : Array ExprNode) (extra : Nat) (hsize : calls.size < 2^64)
    (plain : ∀ (j : Nat) (c : ProofCall), calls[j]? = some c → c.erased = false) :
    «check_proof_calls$fuel» (m := Option) (extra + 5 + 7 * calls.size) a calls error ops =
      some (false, error, ops) := by
  have scan : ∀ (n extra0 : Nat) (i bound : UInt64),
      i.toNat + n = bound.toNat → bound.toNat ≤ calls.size →
      «$block_check_proof_calls_1$fuel» (m := Option) (extra0 + 3 + 7 * n) i bound false a calls error ops =
        some (false, error, ops) := by
    intro n
    induction n with
    | zero =>
      intro extra0 i bound h _
      have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
      simp [«$block_check_proof_calls_1$fuel», «$block_check_proof_calls_3$fuel»,
        «$block_check_proof_calls_11$fuel», hnot, pure]
    | succ n ih =>
      intro extra0 i bound h hbd
      have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
      have hi : i.toNat < calls.size := by omega
      have hc : calls[i.toNat]? = some calls[i.toNat] := by simp [hi]
      have he := plain _ _ hc
      have hadd := uint64_add_one_toNat hlt
      rw [show extra0 + 3 + 7 * (n + 1) = (extra0 + 3 + 7 * n) + 7 by omega]
      simp only [«$block_check_proof_calls_1$fuel», «$block_check_proof_calls_2$fuel»,
        «$block_check_proof_calls_5$fuel», «$block_check_proof_calls_8$fuel»,
        «$block_check_proof_calls_9$fuel», «$block_check_proof_calls_4$fuel»,
        «$block_check_proof_calls_10$fuel», hlt, decide_true, ite_true, hc, he, ite_false]
      exact ih extra0 (i + 1) bound (by rw [hadd]; omega) hbd
  have hcast := uint64_toNat_ofNat_eq hsize
  rw [show extra + 5 + 7 * calls.size = (extra + 3 + 7 * calls.size) + 2 by omega]
  simp only [«check_proof_calls$fuel», «$block_check_proof_calls_0$fuel»]
  exact scan calls.size extra 0 (Nat.toUInt64 calls.size) (by simp [hcast]) (by simp [hcast])

theorem check_proof_calls_sound (fuel : Nat) (a : Ast) (calls : Array ProofCall)
    (error error' : Option GateDiagnostic) (ops ops' : Array ExprNode)
    (hfns : a.fns.size ≤ Vesper.none.toNat) (hcalls : calls.size < 2^64)
    (hrun : «check_proof_calls$fuel» (m := Option) fuel a calls error ops = some (false, error', ops')) :
    error' = error ∧ ∃ out, Walk (astProgram a calls) [] [] (roots (astProgram a calls)) out := by
  have hfns64 : a.fns.size < 2^64 := by
    have : Vesper.none.toNat < 2^64 := by decide
    omega
  have loop1_ok : ∀ (f1 : Nat) (i : UInt64) (rflag : Bool),
      (rflag = false → ∀ k, k < i.toNat → ∀ c, calls[k]? = some c → c.erased = false) →
      «$block_check_proof_calls_1$fuel» (m := Option) f1 i (Nat.toUInt64 calls.size) rflag a calls error ops =
        some (false, error', ops') →
      error' = error ∧ ∃ out, Walk (astProgram a calls) [] [] (roots (astProgram a calls)) out := by
    intro f1
    induction f1 using Nat.strongRecOn with
    | ind f1 ih1 =>
      intro i rflag hplain hr1
      cases f1 with
      | zero => simp [«$block_check_proof_calls_1$fuel», option_diverge_none] at hr1
      | succ f2 =>
        simp only [«$block_check_proof_calls_1$fuel»] at hr1
        by_cases hlt : i < Nat.toUInt64 calls.size
        · simp only [hlt, decide_true, ite_true] at hr1
          have hi : i.toNat < calls.size := by
            rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlt; exact hlt
          have hiadd := uint64_add_one_toNat hlt
          cases f2 with
          | zero => simp [«$block_check_proof_calls_2$fuel», option_diverge_none] at hr1
          | succ f3 =>
            simp only [«$block_check_proof_calls_2$fuel», show calls[i.toNat]? = some calls[i.toNat] by simp [hi]] at hr1
            cases f3 with
            | zero => simp [«$block_check_proof_calls_5$fuel», option_diverge_none] at hr1
            | succ f4 =>
              simp only [«$block_check_proof_calls_5$fuel»] at hr1
              have cont1 (rf : Bool) (ff : Nat) (hff : ff < f4)
                  (hpl : rf = false → ∀ k, k < (i + 1).toNat → ∀ c, calls[k]? = some c → c.erased = false)
                  (h10 : «$block_check_proof_calls_10$fuel» (m := Option) ff i (Nat.toUInt64 calls.size) rf a calls error ops =
                    some (false, error', ops')) :
                  error' = error ∧ ∃ out, Walk (astProgram a calls) [] [] (roots (astProgram a calls)) out := by
                cases ff with
                | zero => simp [«$block_check_proof_calls_10$fuel», option_diverge_none] at h10
                | succ ff1 =>
                  simp only [«$block_check_proof_calls_10$fuel»] at h10
                  exact ih1 ff1 (by omega) (i + 1) rf hpl h10
              cases rflag
              · simp only [Bool.false_eq_true, ite_false] at hr1
                cases f4 with
                | zero => simp [«$block_check_proof_calls_8$fuel», option_diverge_none] at hr1
                | succ f5 =>
                  simp only [«$block_check_proof_calls_8$fuel»] at hr1
                  cases f5 with
                  | zero => simp [«$block_check_proof_calls_9$fuel», option_diverge_none] at hr1
                  | succ f6 =>
                    simp only [«$block_check_proof_calls_9$fuel»] at hr1
                    cases f6 with
                    | zero => simp [«$block_check_proof_calls_4$fuel», option_diverge_none] at hr1
                    | succ f7 =>
                      simp only [«$block_check_proof_calls_4$fuel»] at hr1
                      exact cont1 calls[i.toNat].erased f7 (by omega) (fun hf k hk c hc => by
                        rw [hiadd] at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; simp [hi] at hc; cases hc; exact hf
                        · exact hplain rfl k (by omega) c hc) hr1
              · simp only [ite_true] at hr1
                cases f4 with
                | zero => simp [«$block_check_proof_calls_7$fuel», option_diverge_none] at hr1
                | succ f5 =>
                  simp only [«$block_check_proof_calls_7$fuel»] at hr1
                  cases f5 with
                  | zero => simp [«$block_check_proof_calls_9$fuel», option_diverge_none] at hr1
                  | succ f6 =>
                    simp only [«$block_check_proof_calls_9$fuel»] at hr1
                    cases f6 with
                    | zero => simp [«$block_check_proof_calls_4$fuel», option_diverge_none] at hr1
                    | succ f7 =>
                      simp only [«$block_check_proof_calls_4$fuel»] at hr1
                      exact cont1 true f7 (by omega) (by simp) hr1
        · have hige : calls.size ≤ i.toNat := by
            rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlt; omega
          simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hr1
          cases f2 with
          | zero => simp [«$block_check_proof_calls_3$fuel», option_diverge_none] at hr1
          | succ f3 =>
            simp only [«$block_check_proof_calls_3$fuel»] at hr1
            cases rflag
            · simp only [Bool.not_false, ite_true] at hr1
              cases f3 with
              | zero => simp [«$block_check_proof_calls_11$fuel», option_diverge_none] at hr1
              | succ f4 =>
                simp only [«$block_check_proof_calls_11$fuel», pure, Option.some.injEq, Prod.mk.injEq] at hr1
                have hroots_nil : roots (astProgram a calls) = [] := by
                  rw [roots_astProgram]
                  have hf : calls.toList.filter ProofCall.erased = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro c hc
                    obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem hc
                    have hklt' : k < calls.size := by simpa using hklt
                    have := hplain rfl k (by omega) calls[k] (by simp [hklt'])
                    simpa using this
                  simp [hf]
                rw [hroots_nil]
                exact ⟨hr1.2.1.symm, ⟨[], .done⟩⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hr1
              cases f3 with
              | zero => simp [«$block_check_proof_calls_12$fuel», option_diverge_none] at hr1
              | succ f4 =>
                simp only [«$block_check_proof_calls_12$fuel»] at hr1
                cases f4 with
                | zero => simp [«$block_check_proof_calls_13$fuel», option_diverge_none] at hr1
                | succ f5 =>
                  simp only [«$block_check_proof_calls_13$fuel»] at hr1
                  have loop2_ok : ∀ (f2 : Nat) (j : UInt64) (sites : Array Bool) (st : Array Visit),
                      st.size = j.toNat →
                      (∀ k (hk : k < st.size), st[k] = ⟨false, false⟩) →
                      j.toNat ≤ a.fns.size →
                      «$block_check_proof_calls_15$fuel» (m := Option) f2 j (Nat.toUInt64 a.fns.size)
                        sites st a calls error ops = some (false, error', ops') →
                      error' = error ∧ ∃ out, Walk (astProgram a calls) [] [] (roots (astProgram a calls)) out := by
                    intro f2
                    induction f2 using Nat.strongRecOn with
                    | ind f2 ih2 =>
                      intro j sites st hstsz hall hjle h15
                      cases f2 with
                      | zero => simp [«$block_check_proof_calls_15$fuel», option_diverge_none] at h15
                      | succ f2a =>
                        simp only [«$block_check_proof_calls_15$fuel»] at h15
                        by_cases hltj : j < Nat.toUInt64 a.fns.size
                        · simp only [hltj, decide_true, ite_true] at h15
                          have hjlt : j.toNat < a.fns.size := by
                            rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hfns64] at hltj; exact hltj
                          have hjadd := uint64_add_one_toNat hltj
                          cases f2a with
                          | zero => simp [«$block_check_proof_calls_16$fuel», option_diverge_none] at h15
                          | succ f2b =>
                            simp only [«$block_check_proof_calls_16$fuel»] at h15
                            cases f2b with
                            | zero => simp [«$block_check_proof_calls_18$fuel», option_diverge_none] at h15
                            | succ f2c =>
                              simp only [«$block_check_proof_calls_18$fuel»] at h15
                              exact ih2 f2c (by omega) (j + 1) sites (st.push ⟨false, false⟩)
                                (by rw [Array.size_push, hstsz, hjadd])
                                (fun k hk => by
                                  by_cases hke : k < st.size
                                  · simp [Array.getElem_push, hke, hall k hke]
                                  · have : k = st.size := by simp at hk; omega
                                    subst this; simp [Array.getElem_push])
                                (by rw [hjadd]; omega) h15
                        · have hjge : a.fns.size ≤ j.toNat := by
                            rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hfns64] at hltj; omega
                          have hrel0 : StateRel a st [] [] := by
                            refine ⟨by omega, hfns, ?_, ?_, ?_⟩
                            · intro k hk; left; simp [hall k hk]
                            · intro x; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
                              intro v hv; have hk : x.toNat < st.size := by
                                apply Classical.byContradiction; intro hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
                              rw [Array.getElem?_eq_getElem hk] at hv; cases hv; simp [hall x.toNat hk]
                            · intro x; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
                              intro v hv; have hk : x.toNat < st.size := by
                                apply Classical.byContradiction; intro hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
                              rw [Array.getElem?_eq_getElem hk] at hv; cases hv; simp [hall x.toNat hk]
                          simp only [hltj, decide_false, Bool.false_eq_true, ite_false] at h15
                          cases f2a with
                          | zero => simp [«$block_check_proof_calls_17$fuel», option_diverge_none] at h15
                          | succ f2b =>
                            simp only [«$block_check_proof_calls_17$fuel»] at h15
                            have loop3_ok : ∀ (f3 : Nat) (k : UInt64) (sites' : Array Bool),
                                «$block_check_proof_calls_19$fuel» (m := Option) f3 k (Nat.toUInt64 calls.size)
                                  sites' st a calls error ops = some (false, error', ops') →
                                error' = error ∧ ∃ out, Walk (astProgram a calls) [] [] (roots (astProgram a calls)) out := by
                              intro f3
                              induction f3 using Nat.strongRecOn with
                              | ind f3 ih3 =>
                                intro k sites' h19
                                cases f3 with
                                | zero => simp [«$block_check_proof_calls_19$fuel», option_diverge_none] at h19
                                | succ f3a =>
                                  simp only [«$block_check_proof_calls_19$fuel»] at h19
                                  by_cases hltk : k < Nat.toUInt64 calls.size
                                  · simp only [hltk, decide_true, ite_true] at h19
                                    have hklt : k.toNat < calls.size := by
                                      rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hltk; exact hltk
                                    cases f3a with
                                    | zero => simp [«$block_check_proof_calls_20$fuel», option_diverge_none] at h19
                                    | succ f3b =>
                                      simp only [«$block_check_proof_calls_20$fuel»,
                                        show calls[k.toNat]? = some calls[k.toNat] by simp [hklt]] at h19
                                      cases f3b with
                                      | zero => simp [«$block_check_proof_calls_23$fuel», option_diverge_none] at h19
                                      | succ f3c =>
                                        simp only [«$block_check_proof_calls_23$fuel»] at h19
                                        cases f3c with
                                        | zero => simp [«$block_check_proof_calls_22$fuel», option_diverge_none] at h19
                                        | succ f3d =>
                                          simp only [«$block_check_proof_calls_22$fuel»] at h19
                                          cases f3d with
                                          | zero => simp [«$block_check_proof_calls_25$fuel», option_diverge_none] at h19
                                          | succ f3e =>
                                            simp only [«$block_check_proof_calls_25$fuel»] at h19
                                            exact ih3 f3e (by omega) (k + 1) _ h19
                                  · simp only [hltk, decide_false, Bool.false_eq_true, ite_false] at h19
                                    cases f3a with
                                    | zero => simp [«$block_check_proof_calls_21$fuel», option_diverge_none] at h19
                                    | succ f3b =>
                                      simp only [«$block_check_proof_calls_21$fuel»] at h19
                                      obtain ⟨⟨unp, ops1⟩, _, h26⟩ := option_bind_some_inv h19
                                      have loop4_ok : ∀ (f4 : Nat) (idx : UInt64) (stCur : Array Visit) (mm : List UInt32),
                                          StateRel a stCur [] mm →
                                          «$block_check_proof_calls_26$fuel» (m := Option) f4 idx (Nat.toUInt64 calls.size)
                                            unp stCur a calls error ops1 = some (false, error', ops') →
                                          error' = error ∧
                                            ∃ out, Walk (astProgram a calls) [] mm
                                              (((calls.toList.drop idx.toNat).filter ProofCall.erased).map siteOfCall) out := by
                                        intro f4
                                        induction f4 using Nat.strongRecOn with
                                        | ind f4 ih4 =>
                                          intro idx stCur mm relCur h26'
                                          cases f4 with
                                          | zero => simp [«$block_check_proof_calls_26$fuel», option_diverge_none] at h26'
                                          | succ f4a =>
                                            simp only [«$block_check_proof_calls_26$fuel»] at h26'
                                            by_cases hlti : idx < Nat.toUInt64 calls.size
                                            · simp only [hlti, decide_true, ite_true] at h26'
                                              have hilt : idx.toNat < calls.size := by
                                                rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlti; exact hlti
                                              have hiadd := uint64_add_one_toNat hlti
                                              have hdrop := roots_from_index calls idx.toNat hilt
                                              cases f4a with
                                              | zero => simp [«$block_check_proof_calls_27$fuel», option_diverge_none] at h26'
                                              | succ f4b =>
                                                simp only [«$block_check_proof_calls_27$fuel»,
                                                  show calls[idx.toNat]? = some calls[idx.toNat] by simp [hilt]] at h26'
                                                cases f4b with
                                                | zero => simp [«$block_check_proof_calls_30$fuel», option_diverge_none] at h26'
                                                | succ f4c =>
                                                  simp only [«$block_check_proof_calls_30$fuel»] at h26'
                                                  cases her : calls[idx.toNat].erased
                                                  · simp only [her, Bool.false_eq_true, ite_false] at h26'
                                                    cases f4c with
                                                    | zero => simp [«$block_check_proof_calls_33$fuel», option_diverge_none] at h26'
                                                    | succ f4d =>
                                                      simp only [«$block_check_proof_calls_33$fuel»] at h26'
                                                      cases f4d with
                                                      | zero => simp [«$block_check_proof_calls_34$fuel», option_diverge_none] at h26'
                                                      | succ f4e =>
                                                        simp only [«$block_check_proof_calls_34$fuel», Bool.false_eq_true, ite_false] at h26'
                                                        cases f4e with
                                                        | zero => simp [«$block_check_proof_calls_36$fuel», option_diverge_none] at h26'
                                                        | succ f4f =>
                                                          simp only [«$block_check_proof_calls_36$fuel»] at h26'
                                                          cases f4f with
                                                          | zero => simp [«$block_check_proof_calls_37$fuel», option_diverge_none] at h26'
                                                          | succ f4g =>
                                                            simp only [«$block_check_proof_calls_37$fuel»] at h26'
                                                            cases f4g with
                                                            | zero => simp [«$block_check_proof_calls_29$fuel», option_diverge_none] at h26'
                                                            | succ f4h =>
                                                              simp only [«$block_check_proof_calls_29$fuel»] at h26'
                                                              cases f4h with
                                                              | zero => simp [«$block_check_proof_calls_39$fuel», option_diverge_none] at h26'
                                                              | succ f4i =>
                                                                simp only [«$block_check_proof_calls_39$fuel»] at h26'
                                                                obtain ⟨heq, out, hw⟩ := ih4 f4i (by omega) (idx + 1) stCur mm relCur h26'
                                                                rw [hiadd] at hw
                                                                rw [hdrop, her]
                                                                exact ⟨heq, out, by simpa using hw⟩
                                                  · simp only [her, ite_true] at h26'
                                                    cases f4c with
                                                    | zero => simp [«$block_check_proof_calls_32$fuel», option_diverge_none] at h26'
                                                    | succ f4d =>
                                                      simp only [«$block_check_proof_calls_32$fuel»] at h26'
                                                      obtain ⟨⟨res, st1⟩, htot, hrest⟩ := option_bind_some_inv h26'
                                                      cases f4d with
                                                      | zero => simp [«$block_check_proof_calls_34$fuel», option_diverge_none] at hrest
                                                      | succ f4e =>
                                                        simp only [«$block_check_proof_calls_34$fuel»] at hrest
                                                        cases res
                                                        · simp only [Bool.not_false, ite_true] at hrest
                                                          cases f4e <;> simp [«$block_check_proof_calls_35$fuel», option_diverge_none, pure] at hrest
                                                        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrest
                                                          cases f4e with
                                                          | zero => simp [«$block_check_proof_calls_36$fuel», option_diverge_none] at hrest
                                                          | succ f4f =>
                                                            simp only [«$block_check_proof_calls_36$fuel»] at hrest
                                                            cases f4f with
                                                            | zero => simp [«$block_check_proof_calls_37$fuel», option_diverge_none] at hrest
                                                            | succ f4g =>
                                                              simp only [«$block_check_proof_calls_37$fuel»] at hrest
                                                              cases f4g with
                                                              | zero => simp [«$block_check_proof_calls_29$fuel», option_diverge_none] at hrest
                                                              | succ f4h =>
                                                                simp only [«$block_check_proof_calls_29$fuel»] at hrest
                                                                cases f4h with
                                                                | zero => simp [«$block_check_proof_calls_39$fuel», option_diverge_none] at hrest
                                                                | succ f4i =>
                                                                  simp only [«$block_check_proof_calls_39$fuel»] at hrest
                                                                  obtain ⟨mm1, hrmm1, hw1, _⟩ := total_sound _ a calls[idx.toNat] calls unp stCur st1 [] mm hcalls relCur htot
                                                                  obtain ⟨heq, out, hw2⟩ := ih4 f4i (by omega) (idx + 1) st1 mm1 hrmm1 hrest
                                                                  rw [hiadd] at hw2
                                                                  rw [hdrop, her]
                                                                  exact ⟨heq, out, walk_append hw1 hw2⟩
                                            · have hige : calls.size ≤ idx.toNat := by
                                                rw [UInt64.lt_iff_toNat_lt, uint64_toNat_ofNat_eq hcalls] at hlti; omega
                                              simp only [hlti, decide_false, Bool.false_eq_true, ite_false] at h26'
                                              cases f4a with
                                              | zero => simp [«$block_check_proof_calls_28$fuel», option_diverge_none] at h26'
                                              | succ f4b =>
                                                simp only [«$block_check_proof_calls_28$fuel», pure, Option.some.injEq, Prod.mk.injEq] at h26'
                                                have hdn : calls.toList.drop idx.toNat = [] :=
                                                  List.drop_eq_nil_of_le (by simpa using hige)
                                                exact ⟨h26'.2.1.symm, mm, by rw [hdn]; exact .done⟩
                                      obtain ⟨heq, out, hw⟩ := loop4_ok f3b 0 st [] hrel0 h26
                                      rw [roots_astProgram]
                                      exact ⟨heq, out, by simpa using hw⟩
                            exact loop3_ok f2b 0 _ h15
                  exact loop2_ok f5 0 _ #[] rfl (by intro k hk; simp at hk) (Nat.zero_le _) hr1
  cases fuel with
  | zero => simp [«check_proof_calls$fuel», option_diverge_none] at hrun
  | succ f0 =>
    simp only [«check_proof_calls$fuel»] at hrun
    cases f0 with
    | zero => simp [«$block_check_proof_calls_0$fuel», option_diverge_none] at hrun
    | succ f1 =>
      simp only [«$block_check_proof_calls_0$fuel»] at hrun
      exact loop1_ok f1 0 false (by intro _ k hk; simp at hk) hrun

def stripStep (a : Ast) (runtime : Bool) (id : UInt32) : Option UInt32 :=
  let x := expr_at a id
  if runtime && transfer a x != Vesper.none then
    some (transfer a x)
  else if marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
      marked a id a.ghost_expr_sym || (x.kind == ex_binary && x.a == a.mode_spec_sym) then
    some x.b
  else
    Option.none

def stripChain (a : Ast) (runtime : Bool) : Nat → UInt32 → Option ExprNode
  | 0, id =>
    match stripStep a runtime id with
    | Option.none => some (expr_at a id)
    | some _ => Option.none
  | d + 1, id =>
    match stripStep a runtime id with
    | Option.none => some (expr_at a id)
    | some next => stripChain a runtime d next

private theorem stripped_done_step (a : Ast) (id : UInt32) (runtime : Bool) (fuel : Nat)
    (hf : 16 ≤ fuel) (hs : stripStep a runtime id = Option.none) :
    «stripped$fuel» (m := Option) fuel a id runtime = some (expr_at a id) := by
  simp only [stripStep] at hs
  obtain ⟨extra, rfl⟩ : ∃ e, fuel = e + 16 := ⟨fuel - 16, by omega⟩
  have htr : runtime = false ∨ transfer a (expr_at a id) = Vesper.none := by
    by_cases h1 : runtime = true
    · right
      apply Classical.byContradiction
      intro hne
      have hb : (transfer a (expr_at a id) != Vesper.none) = true := bne_iff_ne.mpr hne
      simp [h1, hb] at hs
    · left; simpa using h1
  have hno_wrap :
      marked a id a.ghost_let_sym = false ∧
      marked a id a.ghost_arg_sym = false ∧
      marked a id a.ghost_expr_sym = false ∧
      ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym) = false := by
    rcases htr with hr | ht
    · subst hr
      cases h1 : marked a id a.ghost_let_sym <;> cases h2 : marked a id a.ghost_arg_sym <;>
        cases h3 : marked a id a.ghost_expr_sym <;>
        cases h4 : ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym) <;>
        simp [h1, h2, h3, h4] at hs ⊢
    · cases h1 : marked a id a.ghost_let_sym <;> cases h2 : marked a id a.ghost_arg_sym <;>
        cases h3 : marked a id a.ghost_expr_sym <;>
        cases h4 : ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym) <;>
        simp [ht, h1, h2, h3, h4] at hs ⊢
  obtain ⟨hml, hma, hme, hms⟩ := hno_wrap
  have step3 (f3 : Nat) (hf3 : 11 ≤ f3) :
      «$block_stripped_3$fuel» (m := Option) f3 (expr_at a id) a id runtime =
      some (expr_at a id) := by
    obtain ⟨e3, rfl⟩ : ∃ e, f3 = e + 11 := ⟨f3 - 11, by omega⟩
    simp only [«$block_stripped_3$fuel», «$block_stripped_9$fuel», «$block_stripped_10$fuel»,
      «$block_stripped_12$fuel», «$block_stripped_13$fuel», «$block_stripped_15$fuel»,
      hml, hma, hme, Bool.false_eq_true, ite_false]
    cases hk11 : ((expr_at a id).kind == ex_binary)
    · simp only [hk11, Bool.false_and] at hms
      simp only [ex_binary, «$block_ex_binary_0», Id.run, pure] at hk11
      simp [«$block_stripped_18$fuel», «$block_stripped_19$fuel», «$block_stripped_16$fuel»,
        «$block_stripped_21$fuel», «$block_stripped_22$fuel», hk11, pure]
    · simp only [hk11, Bool.true_and] at hms
      simp only [ex_binary, «$block_ex_binary_0», Id.run, pure] at hk11
      simp [«$block_stripped_17$fuel», «$block_stripped_19$fuel», «$block_stripped_16$fuel»,
        «$block_stripped_21$fuel», «$block_stripped_22$fuel», hk11, hms, pure]
  rcases htr with hr | ht
  · subst hr
    simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_2$fuel»,
      Bool.false_eq_true, ite_false]
    exact step3 (extra + 13) (by omega)
  · cases runtime
    · simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_2$fuel»,
        Bool.false_eq_true, ite_false]
      exact step3 (extra + 13) (by omega)
    · simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_1$fuel»,
        «$block_stripped_5$fuel», «$block_stripped_6$fuel»,
        ht, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      exact step3 (extra + 11) (by omega)

theorem stripped_exact (a : Ast) (id : UInt32) (runtime : Bool) (d extra : Nat) (out : ExprNode)
    (h : stripChain a runtime d id = some out) :
    «stripped$fuel» (m := Option) (extra + 16 + 16 * d) a id runtime = some out := by
  induction d generalizing id extra with
  | zero =>
    simp only [stripChain] at h
    cases hs : stripStep a runtime id with
    | some _ => simp [hs] at h
    | none =>
      simp [hs] at h; subst out
      exact stripped_done_step a id runtime (extra + 16 + 16 * 0) (by omega) hs
  | succ d ih =>
    simp only [stripChain] at h
    cases hs : stripStep a runtime id with
    | none =>
      simp [hs] at h; subst out
      exact stripped_done_step a id runtime (extra + 16 + 16 * (d + 1)) (by omega) hs
    | some next =>
      simp only [hs] at h
      simp only [stripStep] at hs
      have step3_rec (e : Nat) (hnext : next = (expr_at a id).b)
          (hwrap : marked a id a.ghost_let_sym = true ∨ marked a id a.ghost_arg_sym = true ∨
            marked a id a.ghost_expr_sym = true ∨
            ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym) = true) :
          «$block_stripped_3$fuel» (m := Option) (e + 11 + 16 * d + 16) (expr_at a id) a id runtime =
            some out := by
        subst hnext
        cases hml : marked a id a.ghost_let_sym
        · cases hma : marked a id a.ghost_arg_sym
          · cases hme : marked a id a.ghost_expr_sym
            · simp only [hml, hma, hme, Bool.false_eq_true, false_or] at hwrap
              cases hk11 : ((expr_at a id).kind == ex_binary)
              · simp [hk11] at hwrap
              · simp only [hk11, Bool.true_and] at hwrap
                simp only [ex_binary, «$block_ex_binary_0», Id.run, pure] at hk11
                rw [show e + 11 + 16 * d + 16 = ((e + 1) + 16 + 16 * d) + 10 by omega]
                simp only [«$block_stripped_3$fuel», «$block_stripped_9$fuel», «$block_stripped_10$fuel»,
                  «$block_stripped_12$fuel», «$block_stripped_13$fuel», «$block_stripped_15$fuel»,
                  «$block_stripped_17$fuel», «$block_stripped_19$fuel», «$block_stripped_16$fuel»,
                  «$block_stripped_20$fuel», hml, hma, hme, hk11, hwrap, Bool.false_eq_true, ite_false, ite_true]
                simpa [pure] using ih (expr_at a id).b (e + 1) h
            · rw [show e + 11 + 16 * d + 16 = ((e + 3) + 16 + 16 * d) + 8 by omega]
              simp only [«$block_stripped_3$fuel», «$block_stripped_9$fuel», «$block_stripped_10$fuel»,
                «$block_stripped_12$fuel», «$block_stripped_13$fuel», «$block_stripped_14$fuel»,
                «$block_stripped_16$fuel», «$block_stripped_20$fuel»,
                hml, hma, hme, Bool.false_eq_true, ite_false, ite_true]
              simpa [pure] using ih (expr_at a id).b (e + 3) h
          · rw [show e + 11 + 16 * d + 16 = ((e + 3) + 16 + 16 * d) + 8 by omega]
            simp only [«$block_stripped_3$fuel», «$block_stripped_9$fuel», «$block_stripped_10$fuel»,
              «$block_stripped_11$fuel», «$block_stripped_13$fuel», «$block_stripped_14$fuel»,
              «$block_stripped_16$fuel», «$block_stripped_20$fuel»,
              hml, hma, Bool.false_eq_true, ite_false, ite_true]
            simpa [pure] using ih (expr_at a id).b (e + 3) h
        · rw [show e + 11 + 16 * d + 16 = ((e + 3) + 16 + 16 * d) + 8 by omega]
          simp only [«$block_stripped_3$fuel», «$block_stripped_8$fuel», «$block_stripped_10$fuel»,
            «$block_stripped_11$fuel», «$block_stripped_13$fuel», «$block_stripped_14$fuel»,
            «$block_stripped_16$fuel», «$block_stripped_20$fuel»,
            hml, ite_true]
          simpa [pure] using ih (expr_at a id).b (e + 3) h
      by_cases hrt : runtime = true
      · by_cases htr : transfer a (expr_at a id) ≠ Vesper.none
        · have hb : (transfer a (expr_at a id) != Vesper.none) = true := bne_iff_ne.mpr htr
          simp [hrt, hb] at hs; subst hs
          rw [show extra + 16 + 16 * (d + 1) = ((extra + 12) + 16 + 16 * d) + 4 by omega]
          simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_1$fuel»,
            «$block_stripped_4$fuel», hrt, hb, ite_true]
          simpa [pure, hrt] using ih (transfer a (expr_at a id)) (extra + 12) h
        · have hb : (transfer a (expr_at a id) != Vesper.none) = false := by
            cases hbeq : (transfer a (expr_at a id) != Vesper.none)
            · rfl
            · exact False.elim (htr (bne_iff_ne.mp hbeq))
          simp only [hrt, hb, Bool.and_false, Bool.false_eq_true, ite_false] at hs
          by_cases hwrap : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
              marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym)) = true
          · simp only [hwrap, ite_true, Option.some.injEq] at hs
            rw [show extra + 16 + 16 * (d + 1) = (extra + 11 + 16 * d + 16) + 5 by omega]
            simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_1$fuel»,
              «$block_stripped_5$fuel», «$block_stripped_6$fuel», hrt, hb, Bool.false_eq_true, ite_false, ite_true]
            have hw' := hwrap
            simp only [Bool.or_eq_true, or_assoc] at hw'
            exact hrt ▸ step3_rec extra hs.symm hw'
          · have hf : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
                marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym)) = false := by
              cases hw : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
                  marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym))
              · rfl
              · exact False.elim (hwrap hw)
            simp [hf] at hs
      · have hrf : runtime = false := by simpa using hrt
        simp only [hrf, Bool.false_and, Bool.false_eq_true, ite_false] at hs
        by_cases hwrap : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
            marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym)) = true
        · simp only [hwrap, ite_true, Option.some.injEq] at hs
          rw [show extra + 16 + 16 * (d + 1) = (extra + 2 + 11 + 16 * d + 16) + 3 by omega]
          simp only [«stripped$fuel», «$block_stripped_0$fuel», «$block_stripped_2$fuel»,
            hrf, Bool.false_eq_true, ite_false]
          have hw' := hwrap
          simp only [Bool.or_eq_true, or_assoc] at hw'
          exact hrf ▸ step3_rec (extra + 2) hs.symm hw'
        · have hf : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
              marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym)) = false := by
            cases hw : (marked a id a.ghost_let_sym || marked a id a.ghost_arg_sym ||
                marked a id a.ghost_expr_sym || ((expr_at a id).kind == ex_binary && (expr_at a id).a == a.mode_spec_sym))
            · rfl
            · exact False.elim (hwrap hw)
          simp [hf] at hs

theorem call_slot_checked (a : Ast) (error : Option GateDiagnostic)
    (ghost self_arg : Bool) (arg : ArgNode) (p : ParamNode) (ghostExpr : UInt32 → Bool) :
    (check_call_slot a error ghost self_arg arg p).1 =
      (marked a arg.expr a.ghost_arg_sym,
       ghost || marked a arg.expr a.ghost_arg_sym,
       if p.ty == Vesper.none then arg.pass else p.pass) ∧
    ((check_call_slot a Option.none false false arg p).2 = Option.none ↔
      proof_argument (marked a arg.expr a.ghost_arg_sym) (erased a p.ty) = true) ∧
    ((check_call_slot a Option.none false false arg p).2 = Option.none →
      runtime_leak (marked a arg.expr a.ghost_arg_sym) (ghostExpr arg.expr) = false →
      checkedSlot ghostExpr
        ⟨arg.expr, marked a arg.expr a.ghost_arg_sym, erased a p.ty⟩ = true) := by
  have h1 : (check_call_slot a error ghost self_arg arg p).1 =
      (marked a arg.expr a.ghost_arg_sym,
       ghost || marked a arg.expr a.ghost_arg_sym,
       if p.ty == Vesper.none then arg.pass else p.pass) := by
    simp only [check_call_slot, «$block_check_call_slot_0», «$block_check_call_slot_1»,
      «$block_check_call_slot_2», «$block_check_call_slot_3», «$block_check_call_slot_4»,
      «$block_check_call_slot_5», «$block_check_call_slot_6», «$block_check_call_slot_7»,
      «$block_check_call_slot_8», «$block_check_call_slot_9», «$block_check_call_slot_10»,
      «$block_check_call_slot_11», «$block_check_call_slot_12», «$block_check_call_slot_13»,
      «$block_check_call_slot_14», «$block_check_call_slot_15», «$block_check_call_slot_16»,
      «$block_check_call_slot_17», «$block_check_call_slot_18», reject_gate,
      «$block_reject_gate_0», Id.run, pure]
    cases ghost <;> cases self_arg <;>
      cases marked a arg.expr a.ghost_arg_sym <;> cases erased a p.ty <;>
      cases (p.ty == Vesper.none) <;> simp [proof_argument]
  have h2 : (check_call_slot a Option.none false false arg p).2 = Option.none ↔
      proof_argument (marked a arg.expr a.ghost_arg_sym) (erased a p.ty) = true := by
    simp only [check_call_slot, «$block_check_call_slot_0», «$block_check_call_slot_2»,
      «$block_check_call_slot_3», «$block_check_call_slot_4», «$block_check_call_slot_6»,
      «$block_check_call_slot_7», «$block_check_call_slot_9», «$block_check_call_slot_10»,
      «$block_check_call_slot_11», «$block_check_call_slot_12», «$block_check_call_slot_13»,
      «$block_check_call_slot_14», «$block_check_call_slot_15», «$block_check_call_slot_17»,
      «$block_check_call_slot_18», reject_gate, «$block_reject_gate_0», Id.run, pure]
    cases marked a arg.expr a.ghost_arg_sym <;> cases erased a p.ty <;>
      cases (p.ty == Vesper.none) <;> simp [proof_argument]
  refine ⟨h1, h2, fun hok hleak => ?_⟩
  simp [checkedSlot, h2.mp hok, hleak]

def astList (a : Ast) (list : UInt32) (i : UInt64) : Nat → List UInt32
  | 0 => []
  | n + 1 => list_at a list i :: astList a list (i + 1) n

def astPairs (a : Ast) (list : UInt32) (j : UInt64) : Nat → List (UInt32 × UInt32)
  | 0 => []
  | n + 1 =>
    let pos := j * pair_words
    (list_at a list pos, list_at a list (pos + 1)) :: astPairs a list (j + 1) n

def flattenPairs : List (UInt32 × UInt32) → List UInt32
  | [] => []
  | (k, v) :: rest => k :: v :: flattenPairs rest

private theorem project_call_loop (a : Ast) (e : ExprNode) (i bound : UInt64)
    (n extra : Nat) (acc : Array UInt32) (h : i.toNat + n = bound.toNat) :
    «$block_project_call_args_1$fuel» (m := Option) (extra + 2 + 6 * n) i bound acc a e =
      some (acc.toList ++ (astList a e.c i n).filter
        (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).toArray := by
  induction n generalizing i acc extra with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [astList, «$block_project_call_args_1$fuel», «$block_project_call_args_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 6 * (n + 1) = ((extra + 1) + 2 + 6 * n) + 5 by omega]
    simp only [«$block_project_call_args_1$fuel», «$block_project_call_args_2$fuel»,
      «$block_project_call_args_4$fuel», «$block_project_call_args_5$fuel»,
      «$block_project_call_args_6$fuel», «$block_project_call_args_7$fuel»,
      hlt, decide_true, ite_true, astList, List.filter_cons]
    cases hk : runtime_slot (marked a (argument a (list_at a e.c i)).expr a.ghost_arg_sym)
    · simp only [hk, Bool.false_eq_true, ite_false]
      exact ih (i + 1) (extra + 1) acc (by rw [hadd]; omega)
    · simp only [hk, ite_true]
      rw [ih (i + 1) (extra + 1) (acc.push (list_at a e.c i)) (by rw [hadd]; omega)]
      simp [Array.toList_push, List.append_assoc]

theorem project_call_exact (a : Ast) (e : ExprNode) (extra : Nat) :
    «project_call_args$fuel» (m := Option) (extra + 4 + 6 * (list_len a e.c).toNat) a e =
      some ((astList a e.c 0 (list_len a e.c).toNat).filter
        (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).toArray := by
  let n := (list_len a e.c).toNat
  rw [show extra + 4 + 6 * n = (extra + 2 + 6 * n) + 2 by omega]
  simp only [«project_call_args$fuel», «$block_project_call_args_0$fuel»]
  simpa using project_call_loop a e 0 (list_len a e.c) n extra (Array.emptyWithCapacity 0) (by simp [n])

private theorem project_params_loop (a : Ast) (f : FnNode) (i bound : UInt64)
    (n extra : Nat) (acc : Array UInt32) (h : i.toNat + n = bound.toNat) :
    «$block_project_fn_params_1$fuel» (m := Option) (extra + 2 + 6 * n) i bound acc a f =
      some (acc.toList ++ (astList a f.params i n).filter
        (fun id => runtime_slot (erased a (param_node a id).ty))).toArray := by
  induction n generalizing i acc extra with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [astList, «$block_project_fn_params_1$fuel», «$block_project_fn_params_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 6 * (n + 1) = ((extra + 1) + 2 + 6 * n) + 5 by omega]
    simp only [«$block_project_fn_params_1$fuel», «$block_project_fn_params_2$fuel»,
      «$block_project_fn_params_4$fuel», «$block_project_fn_params_5$fuel»,
      «$block_project_fn_params_6$fuel», «$block_project_fn_params_7$fuel»,
      hlt, decide_true, ite_true, astList, List.filter_cons]
    cases hk : runtime_slot (erased a (param_node a (list_at a f.params i)).ty)
    · simp only [hk, Bool.false_eq_true, ite_false]
      exact ih (i + 1) (extra + 1) acc (by rw [hadd]; omega)
    · simp only [hk, ite_true]
      rw [ih (i + 1) (extra + 1) (acc.push (list_at a f.params i)) (by rw [hadd]; omega)]
      simp [Array.toList_push, List.append_assoc]

theorem project_params_exact (a : Ast) (f : FnNode) (extra : Nat) :
    «project_fn_params$fuel» (m := Option) (extra + 4 + 6 * (list_len a f.params).toNat) a f =
      some ((astList a f.params 0 (list_len a f.params).toNat).filter
        (fun id => runtime_slot (erased a (param_node a id).ty))).toArray := by
  let n := (list_len a f.params).toNat
  rw [show extra + 4 + 6 * n = (extra + 2 + 6 * n) + 2 by omega]
  simp only [«project_fn_params$fuel», «$block_project_fn_params_0$fuel»]
  simpa using project_params_loop a f 0 (list_len a f.params) n extra (Array.emptyWithCapacity 0) (by simp [n])

private theorem project_closure_loop (a : Ast) (e : ExprNode) (i bound : UInt64)
    (n extra : Nat) (acc : Array UInt32) (h : i.toNat + n = bound.toNat) :
    «$block_project_closure_params_1$fuel» (m := Option) (extra + 2 + 6 * n) i bound acc a e =
      some (acc.toList ++ (astList a e.a i n).filter
        (fun id => runtime_slot (erased a (param_node a id).ty))).toArray := by
  induction n generalizing i acc extra with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [astList, «$block_project_closure_params_1$fuel», «$block_project_closure_params_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 6 * (n + 1) = ((extra + 1) + 2 + 6 * n) + 5 by omega]
    simp only [«$block_project_closure_params_1$fuel», «$block_project_closure_params_2$fuel»,
      «$block_project_closure_params_4$fuel», «$block_project_closure_params_5$fuel»,
      «$block_project_closure_params_6$fuel», «$block_project_closure_params_7$fuel»,
      hlt, decide_true, ite_true, astList, List.filter_cons]
    cases hk : runtime_slot (erased a (param_node a (list_at a e.a i)).ty)
    · simp only [hk, Bool.false_eq_true, ite_false]
      exact ih (i + 1) (extra + 1) acc (by rw [hadd]; omega)
    · simp only [hk, ite_true]
      rw [ih (i + 1) (extra + 1) (acc.push (list_at a e.a i)) (by rw [hadd]; omega)]
      simp [Array.toList_push, List.append_assoc]

theorem project_closure_exact (a : Ast) (e : ExprNode) (extra : Nat) :
    «project_closure_params$fuel» (m := Option) (extra + 4 + 6 * (list_len a e.a).toNat) a e =
      some ((astList a e.a 0 (list_len a e.a).toNat).filter
        (fun id => runtime_slot (erased a (param_node a id).ty))).toArray := by
  let n := (list_len a e.a).toNat
  rw [show extra + 4 + 6 * n = (extra + 2 + 6 * n) + 2 by omega]
  simp only [«project_closure_params$fuel», «$block_project_closure_params_0$fuel»]
  simpa using project_closure_loop a e 0 (list_len a e.a) n extra (Array.emptyWithCapacity 0) (by simp [n])

private theorem project_fn_type_loop (a : Ast) (t : TypeNode) (j bound : UInt64)
    (n extra : Nat) (acc : Array UInt32) (h : j.toNat + n = bound.toNat) :
    «$block_project_fn_type_slots_1$fuel» (m := Option) (extra + 2 + 6 * n) bound j acc a t =
      some (acc.toList ++ flattenPairs ((astPairs a t.a j n).filter
        (fun p => runtime_slot (erased a p.2)))).toArray := by
  induction n generalizing j acc extra with
  | zero =>
    have hnot : ¬ j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [astPairs, flattenPairs, «$block_project_fn_type_slots_1$fuel»,
      «$block_project_fn_type_slots_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 6 * (n + 1) = ((extra + 1) + 2 + 6 * n) + 5 by omega]
    simp only [«$block_project_fn_type_slots_1$fuel», «$block_project_fn_type_slots_2$fuel»,
      «$block_project_fn_type_slots_4$fuel», «$block_project_fn_type_slots_5$fuel»,
      «$block_project_fn_type_slots_6$fuel», «$block_project_fn_type_slots_7$fuel»,
      hlt, decide_true, ite_true, astPairs, pair_words, «$block_pair_words_0», Id.run, pure, List.filter_cons]
    cases hk : runtime_slot (erased a (list_at a t.a (j * 2 + 1)))
    · simp only [hk, Bool.false_eq_true, ite_false]
      exact ih (j + 1) (extra + 1) acc (by rw [hadd]; omega)
    · simp only [hk, ite_true]
      rw [ih (j + 1) (extra + 1) ((acc.push (list_at a t.a (j * 2))).push (list_at a t.a (j * 2 + 1)))
        (by rw [hadd]; omega)]
      simp [flattenPairs, Array.toList_push, List.append_assoc]

theorem project_fn_type_exact (a : Ast) (t : TypeNode) (extra : Nat) :
    «project_fn_type_slots$fuel» (m := Option)
      (extra + 4 + 6 * ((list_len a t.a) / pair_words).toNat) a t =
      some (flattenPairs ((astPairs a t.a 0 ((list_len a t.a) / pair_words).toNat).filter
        (fun p => runtime_slot (erased a p.2)))).toArray := by
  let n := ((list_len a t.a) / pair_words).toNat
  rw [show extra + 4 + 6 * n = (extra + 2 + 6 * n) + 2 by omega]
  simp only [«project_fn_type_slots$fuel», «$block_project_fn_type_slots_0$fuel»]
  have h := project_fn_type_loop a t 0 ((list_len a t.a) / pair_words) n extra (Array.emptyWithCapacity 0) (Nat.zero_add _)
  rw [show (Array.emptyWithCapacity 0 : Array UInt32).toList = [] from rfl, List.nil_append] at h
  exact h

private theorem kept_fields_loop (a : Ast) (ghost_fields : Array Bool) (list : UInt32)
    (j bound : UInt64) (n extra : Nat) (acc : Array UInt32) (h : j.toNat + n = bound.toNat) :
    «$block_kept_field_pairs_1$fuel» (m := Option) (extra + 2 + 6 * n) bound j acc a ghost_fields list =
      some (acc.toList ++ flattenPairs ((astPairs a list j n).filter
        (fun p => !(ghost_fields[widenIndex p.1]? == some true)))).toArray := by
  induction n generalizing j acc extra with
  | zero =>
    have hnot : ¬ j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [astPairs, flattenPairs, «$block_kept_field_pairs_1$fuel»,
      «$block_kept_field_pairs_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : j < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 6 * (n + 1) = ((extra + 1) + 2 + 6 * n) + 5 by omega]
    simp only [«$block_kept_field_pairs_1$fuel», «$block_kept_field_pairs_2$fuel»,
      «$block_kept_field_pairs_4$fuel», «$block_kept_field_pairs_5$fuel»,
      «$block_kept_field_pairs_6$fuel», «$block_kept_field_pairs_7$fuel»,
      hlt, decide_true, ite_true, astPairs, pair_words, «$block_pair_words_0», Id.run, pure,
      List.filter_cons, Prod.fst,
      show ∀ u : UInt32, (UInt64.ofInt (Int.ofNat u.toNat)).toNat = widenIndex u from fun _ => rfl]
    by_cases hk : (ghost_fields[widenIndex (list_at a list (j * 2))]? == some true) = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false]
      exact ih (j + 1) (extra + 1) acc (by rw [hadd]; omega)
    · have hkf : (ghost_fields[widenIndex (list_at a list (j * 2))]? == some true) = false := by
        cases h : (ghost_fields[widenIndex (list_at a list (j * 2))]? == some true)
        · rfl
        · exact False.elim (hk h)
      simp only [hkf, Bool.not_false, ite_true]
      rw [ih (j + 1) (extra + 1) ((acc.push (list_at a list (j * 2))).push (list_at a list (j * 2 + 1)))
        (by rw [hadd]; omega)]
      simp only [flattenPairs, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]

theorem kept_fields_exact (a : Ast) (ghost_fields : Array Bool) (list : UInt32) (extra : Nat) :
    «kept_field_pairs$fuel» (m := Option)
      (extra + 4 + 6 * ((list_len a list) / pair_words).toNat) a ghost_fields list =
      some (flattenPairs ((astPairs a list 0 ((list_len a list) / pair_words).toNat).filter
        (fun p => !(ghost_fields[widenIndex p.1]? == some true)))).toArray := by
  let n := ((list_len a list) / pair_words).toNat
  rw [show extra + 4 + 6 * n = (extra + 2 + 6 * n) + 2 by omega]
  simp only [«kept_field_pairs$fuel», «$block_kept_field_pairs_0$fuel»]
  have h := kept_fields_loop a ghost_fields list 0 ((list_len a list) / pair_words) n extra
    (Array.emptyWithCapacity 0) (Nat.zero_add _)
  rw [show (Array.emptyWithCapacity 0 : Array UInt32).toList = [] from rfl, List.nil_append] at h
  exact h

def projectBlockSpec (a : Ast) (list : UInt32) (i : UInt64) :
    Nat → List UInt32 → Array StmtNode → (List UInt32 × Array StmtNode)
  | 0, acc, stmts => (acc, stmts)
  | n + 1, acc, stmts =>
    let id := list_at a list i
    let v := (stmt_node a id).value
    if a.runtime_ghost_calls[widenIndex v]? == some true then
      let stmts' := stmts.setIfInBounds (widenIndex id) ⟨stmt_expr, 0, 0, v, false⟩
      projectBlockSpec a list (i + 1) n (acc ++ [id]) stmts'
    else if !marked a v a.ghost_let_sym && !marked a v a.ghost_expr_sym then
      projectBlockSpec a list (i + 1) n (acc ++ [id]) stmts
    else
      projectBlockSpec a list (i + 1) n acc stmts

private theorem project_block_loop (a : Ast) (e : ExprNode) (i bound : UInt64)
    (n extra : Nat) (acc : Array UInt32) (stmts : Array StmtNode) (h : i.toNat + n = bound.toNat) :
    «$block_project_block_stmts_1$fuel» (m := Option) (extra + 2 + 9 * n) i bound acc a e stmts =
      some (let r := projectBlockSpec a e.a i n acc.toList stmts; (r.1.toArray, r.2)) := by
  induction n generalizing i extra acc stmts with
  | zero =>
    have hnot : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [projectBlockSpec, «$block_project_block_stmts_1$fuel»,
      «$block_project_block_stmts_3$fuel», hnot, pure]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hadd := uint64_add_one_toNat hlt
    rw [show extra + 2 + 9 * (n + 1) = (extra + 2 + 9 * n + 7) + 2 by omega]
    simp only [«$block_project_block_stmts_1$fuel», «$block_project_block_stmts_2$fuel»,
      hlt, decide_true, ite_true, projectBlockSpec,
      show ∀ u : UInt32, (UInt64.ofInt (Int.ofNat u.toNat)).toNat = widenIndex u from fun _ => rfl]
    let id := list_at a e.a i
    let v := (stmt_node a id).value
    by_cases hr : (a.runtime_ghost_calls[widenIndex v]? == some true) = true
    · simp only [id, v, hr, ite_true]
      rw [show extra + 2 + 9 * n + 7 = ((extra + 4) + 2 + 9 * n) + 3 by omega]
      simp only [«$block_project_block_stmts_4$fuel», «$block_project_block_stmts_6$fuel»,
        «$block_project_block_stmts_13$fuel», stmt_expr, «$block_stmt_expr_0», Id.run, pure,
        show ∀ u : UInt32, (UInt64.ofInt (Int.ofNat u.toNat)).toNat = widenIndex u from fun _ => rfl]
      simpa [Array.toList_push, stmt_expr, «$block_stmt_expr_0», Id.run, pure] using
        ih (i + 1) (extra + 4) (acc.push id) (stmts.setIfInBounds (widenIndex id)
          (StmtNode.mk stmt_expr 0 0 v false)) (by rw [hadd]; omega)
    · have hrf : (a.runtime_ghost_calls[widenIndex v]? == some true) = false := by
        cases h : (a.runtime_ghost_calls[widenIndex v]? == some true)
        · rfl
        · exact False.elim (hr h)
      simp only [id, v, hrf, Bool.false_eq_true, ite_false]
      simp only [«$block_project_block_stmts_5$fuel», «$block_project_block_stmts_6$fuel»,
        «$block_project_block_stmts_7$fuel», «$block_project_block_stmts_8$fuel»,
        «$block_project_block_stmts_9$fuel», «$block_project_block_stmts_10$fuel»,
        «$block_project_block_stmts_11$fuel», «$block_project_block_stmts_12$fuel»,
        «$block_project_block_stmts_13$fuel»]
      cases hml : marked a v a.ghost_let_sym <;> cases hme : marked a v a.ghost_expr_sym
      · simp only [hml, hme, Bool.not_false, Bool.true_and, ite_true]
        simpa [Array.toList_push] using ih (i + 1) extra (acc.push id) stmts (by rw [hadd]; omega)
      · simp only [hml, hme, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
        simpa using ih (i + 1) extra acc stmts (by rw [hadd]; omega)
      · simp only [hml, hme, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        simpa using ih (i + 1) extra acc stmts (by rw [hadd]; omega)
      · simp only [hml, hme, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        simpa using ih (i + 1) extra acc stmts (by rw [hadd]; omega)

theorem project_block_exact (a : Ast) (e : ExprNode) (stmts : Array StmtNode) (extra : Nat) :
    «project_block_stmts$fuel» (m := Option)
      (extra + 4 + 9 * (list_len a e.a).toNat) a e stmts =
      some (let r := projectBlockSpec a e.a 0 (list_len a e.a).toNat [] stmts; (r.1.toArray, r.2)) := by
  let n := (list_len a e.a).toNat
  rw [show extra + 4 + 9 * n = (extra + 2 + 9 * n) + 2 by omega]
  simp only [«project_block_stmts$fuel», «$block_project_block_stmts_0$fuel»]
  simpa using project_block_loop a e 0 (list_len a e.a) n extra (Array.emptyWithCapacity 0) stmts (Nat.zero_add _)

def astCallSlots (a : Ast) : List UInt32 → List UInt32 → List (Slot UInt32)
  | argId :: args, paramId :: params =>
    let arg := argument a argId
    let p := param_node a paramId
    ⟨arg.expr, marked a arg.expr a.ghost_arg_sym, erased a p.ty⟩ :: astCallSlots a args params
  | _, _ => []

private theorem astCallSlots_args_eq (a : Ast) (args params : List UInt32)
    (hlen : args.length = params.length) :
    (args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).map
      (fun id => (argument a id).expr) =
    (project (astCallSlots a args params)).map Slot.key := by
  induction args generalizing params with
  | nil => cases params <;> simp [astCallSlots, project] at hlen ⊢
  | cons argId rest ih =>
    cases params with
    | nil => simp at hlen
    | cons paramId prest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [astCallSlots, project, List.filter_cons, List.map_cons]
      cases runtime_slot (marked a (argument a argId).expr a.ghost_arg_sym) <;>
        simp [ih prest hlen, project]

private theorem astList_length (a : Ast) (list : UInt32) (i : UInt64) (n : Nat) :
    (astList a list i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [astList, ih]

theorem source_call_aligned (a : Ast) (e : ExprNode) (f : FnNode) (ghostExpr : UInt32 → Bool)
    (keptArgs keptParams : Array UInt32) (extraA extraP : Nat)
    (hlen : list_len a e.c = list_len a f.params)
    (hargs : «project_call_args$fuel» (m := Option) (extraA + 4 + 6 * (list_len a e.c).toNat) a e = some keptArgs)
    (hparams : «project_fn_params$fuel» (m := Option) (extraP + 4 + 6 * (list_len a f.params).toNat) a f = some keptParams)
    (hslots : (astCallSlots a (astList a e.c 0 (list_len a e.c).toNat)
      (astList a f.params 0 (list_len a f.params).toNat)).all (checkedSlot ghostExpr) = true) :
    keptArgs.toList.map (fun id => (argument a id).expr) =
      ((astCallSlots a (astList a e.c 0 (list_len a e.c).toNat)
        (astList a f.params 0 (list_len a f.params).toNat)).filter
          (fun s => runtime_slot s.formal)).map Slot.key ∧
    keptArgs.size = keptParams.size := by
  rw [project_call_exact] at hargs
  rw [project_params_exact] at hparams
  cases hargs; cases hparams
  let args := astList a e.c 0 (list_len a e.c).toNat
  let params := astList a f.params 0 (list_len a f.params).toNat
  have hlenL : args.length = params.length := by
    simp [args, params, astList_length, hlen]
  have halign := aligned (astCallSlots a args params) hslots
  refine ⟨?_, ?_⟩
  · change (args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).map
        (fun id => (argument a id).expr) =
      ((astCallSlots a args params).filter (fun s => runtime_slot s.formal)).map Slot.key
    rw [astCallSlots_args_eq a args params hlenL, halign]
  · change (args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).toArray.size =
      (params.filter (fun id => runtime_slot (erased a (param_node a id).ty))).toArray.size
    simp only [List.size_toArray]
    have h1 : (args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).length =
        (project (astCallSlots a args params)).length := by
      have := congrArg List.length (astCallSlots_args_eq a args params hlenL)
      simpa using this
    rw [h1, halign]
    have hparam_len : ∀ (as ps : List UInt32), as.length = ps.length →
        ((astCallSlots a as ps).filter (fun s => runtime_slot s.formal)).length =
          (ps.filter (fun id => runtime_slot (erased a (param_node a id).ty))).length := by
      intro as
      induction as with
      | nil =>
        intro ps hp
        cases ps <;> simp [astCallSlots] at hp ⊢
      | cons argId rest ih =>
        intro ps hp
        cases ps with
        | nil => simp at hp
        | cons paramId prest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hp
          simp only [astCallSlots, List.filter_cons]
          cases runtime_slot (erased a (param_node a paramId).ty) <;> simp [ih prest hp]
    exact hparam_len args params hlenL

theorem source_call_relevance {V : Type} (a : Ast) (e : ExprNode) (f : FnNode)
    (ghostExpr : UInt32 → Bool) (read : UInt32 → V) (keptArgs : Array UInt32) (extra : Nat)
    (hlen : list_len a e.c = list_len a f.params)
    (hargs : «project_call_args$fuel» (m := Option) (extra + 4 + 6 * (list_len a e.c).toNat) a e = some keptArgs)
    (hslots : (astCallSlots a (astList a e.c 0 (list_len a e.c).toNat)
      (astList a f.params 0 (list_len a f.params).toNat)).all (checkedSlot ghostExpr) = true) :
    (keptArgs.toList.map (fun id => (argument a id).expr)).map
        (fun k => if ghostExpr k then Option.none else some (read k)) =
      ((astCallSlots a (astList a e.c 0 (list_len a e.c).toNat)
        (astList a f.params 0 (list_len a f.params).toNat)).filter
          (fun s => runtime_slot s.formal)).map (fun s => some (read s.key)) := by
  rw [project_call_exact] at hargs
  cases hargs
  let args := astList a e.c 0 (list_len a e.c).toNat
  let params := astList a f.params 0 (list_len a f.params).toNat
  have hlenL : args.length = params.length := by
    simp [args, params, astList_length, hlen]
  have heq : (args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).map
        (fun id => (argument a id).expr) =
      (project (astCallSlots a args params)).map Slot.key :=
    astCallSlots_args_eq a args params hlenL
  change ((args.filter (fun id => runtime_slot (marked a (argument a id).expr a.ghost_arg_sym))).map
        (fun id => (argument a id).expr)).map
        (fun k => if ghostExpr k then Option.none else some (read k)) = _
  rw [heq, List.map_map]
  exact relevance (astCallSlots a args params) hslots read

theorem source_checked_traces {S V A : Type}
    (a1 a2 : Ast) (calls1 calls2 : Array ProofCall)
    (fuel1 fuel2 : Nat) (e1 e1' e2 e2' : Option GateDiagnostic)
    (ops1 ops1' ops2 ops2' : Array ExprNode)
    (m1 m2 : Machine S UInt32 V A)
    (hfns1 : a1.fns.size ≤ Vesper.none.toNat) (hcalls1 : calls1.size < 2^64)
    (hfns2 : a2.fns.size ≤ Vesper.none.toNat) (hcalls2 : calls2.size < 2^64)
    (hchk1 : «check_proof_calls$fuel» (m := Option) fuel1 a1 calls1 e1 ops1 = some (false, e1', ops1'))
    (hchk2 : «check_proof_calls$fuel» (m := Option) fuel2 a2 calls2 e2 ops2 = some (false, e2', ops2'))
    (hslots1 : ∀ s, (m1.slots s).all (checkedSlot (m1.ghost s)) = true)
    (hslots2 : ∀ s, (m2.slots s).all (checkedSlot (m2.ghost s)) = true)
    (hsched1 : ∀ s, ∀ site ∈ m1.schedule s, site ∈ roots (astProgram a1 calls1))
    (hsched2 : ∀ s, ∀ site ∈ m2.schedule s, site ∈ roots (astProgram a2 calls2))
    (hsame : SameRuntime m1 m2) (s t : S) (actions : List A) :
    Source (astProgram a1 calls1) m1 s (m1.schedule s) actions t ↔
      Source (astProgram a2 calls2) m2 s (m2.schedule s) actions t :=
  same_traces
    ⟨(check_proof_calls_sound fuel1 a1 calls1 e1 e1' ops1 ops1' hfns1 hcalls1 hchk1).2, hslots1, hsched1⟩
    ⟨(check_proof_calls_sound fuel2 a2 calls2 e2 e2' ops2 ops2' hfns2 hcalls2 hchk2).2, hslots2, hsched2⟩
    hsame s t actions

theorem source_checked_streams {S V A : Type}
    (a1 a2 : Ast) (calls1 calls2 : Array ProofCall)
    (fuel1 fuel2 : Nat) (e1 e1' e2 e2' : Option GateDiagnostic)
    (ops1 ops1' ops2 ops2' : Array ExprNode)
    (m1 m2 : Machine S UInt32 V A)
    (hfns1 : a1.fns.size ≤ Vesper.none.toNat) (hcalls1 : calls1.size < 2^64)
    (hfns2 : a2.fns.size ≤ Vesper.none.toNat) (hcalls2 : calls2.size < 2^64)
    (hchk1 : «check_proof_calls$fuel» (m := Option) fuel1 a1 calls1 e1 ops1 = some (false, e1', ops1'))
    (hchk2 : «check_proof_calls$fuel» (m := Option) fuel2 a2 calls2 e2 ops2 = some (false, e2', ops2'))
    (hslots1 : ∀ s, (m1.slots s).all (checkedSlot (m1.ghost s)) = true)
    (hslots2 : ∀ s, (m2.slots s).all (checkedSlot (m2.ghost s)) = true)
    (hsched1 : ∀ s, ∀ site ∈ m1.schedule s, site ∈ roots (astProgram a1 calls1))
    (hsched2 : ∀ s, ∀ site ∈ m2.schedule s, site ∈ roots (astProgram a2 calls2))
    (hsame : SameRuntime m1 m2) (states : Nat → S) (events : Nat → A) :
    SourceStream (astProgram a1 calls1) m1 states events ↔
      SourceStream (astProgram a2 calls2) m2 states events :=
  same_streams
    ⟨(check_proof_calls_sound fuel1 a1 calls1 e1 e1' ops1 ops1' hfns1 hcalls1 hchk1).2, hslots1, hsched1⟩
    ⟨(check_proof_calls_sound fuel2 a2 calls2 e2 e2' ops2 ops2' hfns2 hcalls2 hchk2).2, hslots2, hsched2⟩
    hsame states events

end Vesper.GhostCorrespondence
