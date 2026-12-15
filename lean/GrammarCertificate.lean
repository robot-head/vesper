import GrammarNonMalleability
import Std.Data.HashSet
import Std.Data.HashMap

/-! Check finite FIRST, FOLLOW and decision rows independently of the
number or order of fixed-point sweeps. The certificate may overapproximate
FIRST or FOLLOW, but no required prediction may be absent or ambiguous. -/

namespace Vesper.GrammarNonMalleability.LL
namespace Certificate

variable {T N : Type} [DecidableEq T] [Hashable T]

abbrev Words (T : Type) := List (List T)
abbrev Facts (T N : Type) := N → Words T

def denotes (facts : Facts T N) : Table T N := fun name word => word ∈ facts name

def concat (k : Nat) (left right : Words T) : Words T :=
  (Std.HashSet.ofList (left.flatMap fun u =>
    if k ≤ u.length then [u] else right.map fun v => (u ++ v).take k)).toList

theorem concat_iff (k : Nat) (left right : Words T) (word : List T) :
    word ∈ concat k left right ↔ concatSets k (· ∈ left) (· ∈ right) word := by
  simp only [concat, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_flatMap,
    concatSets]
  apply exists_congr
  intro u
  by_cases long : k ≤ u.length
  · simp [long, Nat.not_lt.mpr long]
  · simp [long, Nat.lt_of_not_ge long, eq_comm]

def symbols (facts : Facts T N) : Symbol T N → Words T
  | .terminal t => [[t]]
  | .ref name => facts name

def body (k : Nat) (facts : Facts T N) (rhs : List (Symbol T N)) : Words T :=
  rhs.foldl (fun acc sym => concat k acc (symbols facts sym)) [[]]

theorem body_iff (k : Nat) (facts : Facts T N) (rhs : List (Symbol T N)) (word : List T) :
    word ∈ body k facts rhs ↔ firstSeq k (denotes facts) rhs word := by
  have fold (xs : List (Symbol T N)) (acc : Words T) :
      word ∈ xs.foldl (fun cur sym => concat k cur (symbols facts sym)) acc ↔
      firstFold k (denotes facts) (· ∈ acc) xs word := by
    induction xs generalizing acc with
    | nil => rfl
    | cons sym rest ih =>
      rw [List.foldl_cons, ih]
      have same : (fun w => w ∈ concat k acc (symbols facts sym)) =
          concatSets k (· ∈ acc) (symbolSet (denotes facts) sym) := by
        funext w
        apply propext
        rw [concat_iff]
        cases sym <;> simp [symbols, symbolSet] <;> rfl
      rw [same]
      rfl
  unfold body firstSeq
  rw [fold]
  simp
  rfl

def includes (big small : Words T) : Bool :=
  let set := Std.HashSet.ofList big
  small.all fun word => set.contains word

theorem included {big small : Words T} (ok : includes big small) {word : List T}
    (member : word ∈ small) : word ∈ big := by
  simpa [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList] using
    List.all_eq_true.mp ok word member

def predictions (k : Nat) (f h : Facts T N) (name : N) (rhs : List (Symbol T N)) : Words T :=
  concat k (body k f rhs) (h name)

theorem predictions_iff (k : Nat) (f h : Facts T N) (name : N) (rhs : List (Symbol T N))
    (word : List T) :
    word ∈ predictions k f h name rhs ↔ predict k (denotes f) (denotes h) name rhs word := by
  simp only [predictions, concat_iff, predict, concatSets, body_iff, denotes]

-- Check the suffix after *each* reference, including adjacent repetitions.
def occurrences (k : Nat) (f h : Facts T N) (parent : N) : List (Symbol T N) → Bool
  | [] => true
  | .terminal _ :: rest => occurrences k f h parent rest
  | .ref name :: rest =>
      includes (h name) (predictions k f h parent rest) && occurrences k f h parent rest

theorem occurrence_checked {k : Nat} {f h : Facts T N} {parent name : N}
    {before after : List (Symbol T N)} {word : List T}
    (ok : occurrences k f h parent (before ++ .ref name :: after))
    (mem : predict k (denotes f) (denotes h) parent after word) : word ∈ h name := by
  induction before with
  | nil =>
    exact included (Bool.and_eq_true_iff.mp ok).1 ((predictions_iff ..).mpr mem)
  | cons sym rest ih =>
    cases sym with
    | terminal => exact ih ok
    | ref => exact ih (Bool.and_eq_true_iff.mp ok).2

variable [DecidableEq N]
variable {k : Nat} {start : N} {eof : T} {rows : List (Row T N)}
  {f h : Facts T N} {pick : Selector T N}

def validRule (k : Nat) (f h : Facts T N) (pick : Selector T N) (name : N)
    (i : Nat) (rhs : List (Symbol T N)) : Bool :=
  includes (f name) (body k f rhs) &&
  occurrences k f h name rhs &&
  (predictions k f h name rhs).all fun word => pick name word == some i

def check (start : N) (eof : T) (rows : List (Row T N)) (k : Nat) (f h : Facts T N)
    (pick : Selector T N) : Bool :=
  (h start).contains [eof] &&
  (rows.map Prod.fst).eraseDups.all fun name =>
    let rules := (fromRows start eof rows).rules name
    (List.range rules.length).all fun i =>
      match rules[i]? with
      | some rhs => validRule k f h pick name i rhs
      | none => false

theorem rule_checked (ok : check start eof rows k f h pick)
    {name : N} {i : Nat} {rhs : List (Symbol T N)}
    (rule : ((fromRows start eof rows).rules name)[i]? = some rhs) :
    validRule k f h pick name i rhs := by
  obtain ⟨⟨lhs, xs⟩, member, selected⟩ := List.mem_filterMap.mp (List.mem_of_getElem? rule)
  simp at selected
  obtain ⟨rfl, rfl⟩ := selected
  have nameMem := List.mem_map_of_mem (f := Prod.fst) member
  have inRange := List.mem_range.mpr (List.getElem?_eq_some_iff.mp rule).choose
  have choices := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 lhs
    (List.mem_eraseDups.mpr nameMem)
  have selected := List.all_eq_true.mp choices i inRange
  simp only [rule] at selected
  exact selected

theorem closed (ok : check start eof rows k f h pick) :
    Closed (fromRows start eof rows) k (denotes f) (denotes h) := by
  constructor
  · intro name i rhs word rule mem
    have pass := rule_checked ok rule
    simp only [validRule, Bool.and_eq_true] at pass
    exact included pass.1.1 ((body_iff ..).mpr mem)
  · exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1
  · intro parent i before name after word rule mem
    have pass := rule_checked ok rule
    simp only [validRule, Bool.and_eq_true] at pass
    exact occurrence_checked pass.1.2 mem

theorem selected (ok : check start eof rows k f h pick)
    {name : N} {i : Nat} {rhs : List (Symbol T N)} {word : List T}
    (rule : ((fromRows start eof rows).rules name)[i]? = some rhs)
    (mem : predict k (denotes f) (denotes h) name rhs word) :
    pick name word = some i := by
  have pass := rule_checked ok rule
  simp only [validRule, Bool.and_eq_true] at pass
  exact eq_of_beq (List.all_eq_true.mp pass.2 word ((predictions_iff ..).mpr mem))

theorem disjoint (ok : check start eof rows k f h pick) :
    NoConflicts (fromRows start eof rows) k (denotes f) (denotes h) := by
  intro name i j left right word lt li rj l r
  exact (Nat.ne_of_lt lt) (Option.some.inj ((selected ok li l).symm.trans (selected ok rj r)))

theorem complete (ok : check start eof rows k f h pick) :
    CompleteTable (fromRows start eof rows) k (denotes f) (denotes h) pick :=
  fun {_ i rhs _} rule mem => ⟨i, rhs, selected ok rule mem, rule, mem⟩

theorem checked_parser (ok : check start eof rows k f h pick)
    (fuel : Nat) (input : List T) (trace : List Nat) :
    parseTrace (fromRows start eof rows) k pick fuel [.ref start] input = some trace ↔
      Derives (fromRows start eof rows) [.ref start] input trace ∧
        input.length + trace.length ≤ fuel :=
  parse_exact (closed ok) (disjoint ok) (complete ok) fuel input trace

section DecisionTable

variable [Hashable N]

abbrev Decisions (T N : Type) [DecidableEq T] [DecidableEq N] [Hashable T] [Hashable N] :=
  Std.HashMap N (Std.HashMap (List T) Nat)

def choose (table : Decisions T N) : Selector T N := fun name word => do
  let row ← table[name]?
  row[word]?

-- A total scan in the other direction rejects additional decisions even
-- if they could never participate in a successful trace.
def exactKeys (g : Grammar T N) (k : Nat) (f h : Facts T N) (table : Decisions T N) : Bool :=
  table.toList.all fun (name, entries) =>
    let sets := ((g.rules name).map fun rhs =>
      Std.HashSet.ofList (predictions k f h name rhs)).toArray
    entries.toList.all fun (word, i) =>
      match sets[i]? with
      | none => false
      | some keys => keys.contains word

def certify (start : N) (eof : T) (rows : List (Row T N)) (k : Nat) (f h : Facts T N)
    (table : Decisions T N) : Bool :=
  check start eof rows k f h (choose table) &&
  exactKeys (fromRows start eof rows) k f h table

theorem decision_iff {table : Decisions T N} (ok : certify start eof rows k f h table)
    (name : N) (word : List T) (i : Nat) :
    choose table name word = some i ↔
      ∃ rhs, ((fromRows start eof rows).rules name)[i]? = some rhs ∧
        predict k (denotes f) (denotes h) name rhs word := by
  obtain ⟨covered, exact⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_, fun ⟨_, rule, mem⟩ => selected covered rule mem⟩
  intro hit
  cases outer : table[name]? with
  | none => simp [choose, outer] at hit
  | some entries =>
    have inner : entries[word]? = some i := by simpa [choose, outer] using hit
    have listed := List.all_eq_true.mp exact (name, entries)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr outer)
    have atKey := List.all_eq_true.mp listed (word, i)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr inner)
    simp only [List.getElem?_toArray, List.getElem?_map] at atKey
    cases rule : ((fromRows start eof rows).rules name)[i]? with
    | none => simp [rule] at atKey
    | some rhs =>
      refine ⟨rhs, rfl, (predictions_iff ..).mp ?_⟩
      simpa [rule, Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList] using atKey

end DecisionTable

-- The fixed-size lookahead buffer in Predictions::parse_trace starts filled
-- with EOF. Only one sentinel survives the final slice, even on empty input.
def lookahead (k : Nat) (eof : T) (tokens : List T) : List T :=
  let n := min tokens.length k
  (tokens.take n ++ List.replicate (k - n) eof).take (min (n + 1) k)

omit [DecidableEq T] [Hashable T] in
theorem prefix_eq (k : Nat) (eof : T) (tokens : List T) :
    lookahead k eof tokens = (tokens ++ [eof]).take k := by
  simp only [lookahead]
  by_cases enough : k ≤ tokens.length
  · simp [Nat.min_eq_right enough, Nat.min_eq_right (Nat.le_succ k),
      List.take_append_of_le_length enough, List.take_take]
  · have short : tokens.length < k := Nat.lt_of_not_ge enough
    have le : tokens.length + 1 ≤ k := short
    rw [Nat.min_eq_left (Nat.le_of_lt short), Nat.min_eq_left le]
    rw [List.take_length, List.take_append, List.take_of_length_le (by omega)]
    rw [show tokens.length + 1 - tokens.length = 1 by omega,
      List.take_replicate, Nat.min_eq_left (by omega : 1 ≤ k - tokens.length)]
    simp [List.take_of_length_le, le]

inductive TraceError where
  | exhausted
  | rejected
  deriving DecidableEq, Repr

-- Keep the stack in push order and the trace in output order. Empty
-- productions pop a symbol and append an index, consuming one unit.
def execute (g : Grammar T N) (k : Nat) (pick : Selector T N) :
    Nat → Array (Symbol T N) → List T → Array Nat → Except TraceError (Array Nat)
  | fuel, stack, input, trace =>
    match stack.back? with
    | none => if input.isEmpty then .ok trace else .error .rejected
    | some sym =>
      match fuel with
      | 0 => .error .exhausted
      | n + 1 =>
        match sym with
        | .terminal t =>
          match input with
          | [] => .error .rejected
          | a :: rest =>
            if t = a then execute g k pick n stack.pop rest trace else .error .rejected
        | .ref name =>
          match pick name (lookahead k g.eof input) with
          | none => .error .rejected
          | some i =>
            match (g.rules name)[i]? with
            | none => .error .rejected
            | some rhs =>
              execute g k pick n (stack.pop ++ rhs.reverse.toArray) input (trace.push i)

omit [DecidableEq N] [Hashable T] in
theorem execute_eq (g : Grammar T N) (k : Nat) (pick : Selector T N)
    (fuel : Nat) (stack : List (Symbol T N)) (input : List T) (trace : Array Nat) :
    (execute g k pick fuel stack.reverse.toArray input trace).toOption =
      (parseTrace g k pick fuel stack input).map (fun taken => trace ++ taken.toArray) := by
  induction fuel generalizing stack input trace with
  | zero =>
    cases stack <;> cases input <;> simp [execute, parseTrace] <;> rfl
  | succ n ih =>
    cases stack with
    | nil => cases input <;> simp [execute, parseTrace] <;> rfl
    | cons head tail =>
      rw [execute, List.reverse_cons, ← List.append_toArray,
        Array.append_singleton, Array.back?_push, Array.pop_push]
      cases head with
      | terminal t =>
        cases input with
        | nil => simp [parseTrace] <;> rfl
        | cons a rest =>
          by_cases hit : t = a
          · simp [hit, parseTrace, ih]
          · simp [hit, parseTrace] <;> rfl
      | ref name =>
        simp only [prefix_eq, parseTrace]
        cases choice : pick name ((input ++ [g.eof]).take k) with
        | none => rfl
        | some i =>
          cases rule : (g.rules name)[i]? with
          | none => simp [rule] <;> rfl
          | some rhs =>
            have next := ih (rhs ++ tail) input (trace.push i)
            rw [List.reverse_append, ← List.append_toArray] at next
            simp only [next, Option.bind_eq_bind, Option.bind_some, rule]
            cases parseTrace g k pick n (rhs ++ tail) input <;> simp

theorem checked_execution (ok : check start eof rows k f h pick)
    (fuel : Nat) (input : List T) (trace : List Nat) :
    (execute (fromRows start eof rows) k pick fuel #[.ref start] input #[]).toOption =
      some trace.toArray ↔
    Derives (fromRows start eof rows) [.ref start] input trace ∧
      input.length + trace.length ≤ fuel := by
  rw [← checked_parser ok]
  have eq := execute_eq (fromRows start eof rows) k pick fuel [.ref start] input #[]
  simp only [List.reverse_singleton, Array.empty_append] at eq
  rw [eq]
  cases parseTrace (fromRows start eof rows) k pick fuel [.ref start] input <;> simp

theorem certified_execution [Hashable N] {table : Decisions T N}
    (ok : certify start eof rows k f h table)
    (fuel : Nat) (input : List T) (trace : List Nat) :
    (execute (fromRows start eof rows) k (choose table) fuel #[.ref start] input #[]).toOption =
      some trace.toArray ↔
    Derives (fromRows start eof rows) [.ref start] input trace ∧
      input.length + trace.length ≤ fuel :=
  checked_execution (Bool.and_eq_true_iff.mp ok).1 fuel input trace

end Certificate
end Vesper.GrammarNonMalleability.LL
