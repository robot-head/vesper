namespace Lookup.Vesper.InternerProof

def visible (t : Tokens) (i : Nat) : Bool := !trivia_kind (token_kind t i.toUInt64)

def beforePos (t : Tokens) (n : Nat) := (List.range n).filter (visible t)

/-- This list uses the raw kind column, independent of the two index arrays. -/
def upcoming (t : Tokens) (pos : UInt64) :=
  (List.range' pos.toNat (t.kind.size - pos.toNat)).filter (visible t)

theorem visible_split (t : Tokens) (pos : UInt64) (within : pos.toNat ≤ t.kind.size) :
    beforePos t t.kind.size = beforePos t pos.toNat ++ upcoming t pos := by
  have split : List.range t.kind.size =
      List.range pos.toNat ++ List.range' pos.toNat (t.kind.size - pos.toNat) := by
    have join := List.range'_append (s := 0) (step := 1) (m := pos.toNat) (n := t.kind.size - pos.toNat)
    simpa only [List.range_eq_range', Nat.one_mul, Nat.zero_add, Nat.add_sub_of_le within] using join.symm
  unfold beforePos upcoming
  rw [split, List.filter_append]

theorem visible_count (t : Tokens) (n : Nat) :
    (beforePos t n).length = significantBefore t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold beforePos at *
    cases tag : trivia_kind (token_kind t n.toUInt64) <;>
      simp [List.range_succ, List.filter_append, visible, tag, significantBefore, ih]

theorem visible_rows {p : P} {t : Tokens} (initial : Initial p t) (n : Nat) :
    (indexed p n).sig.toList = (beforePos t n).map (fun i => narrow i.toUInt64) := by
  induction n with
  | zero =>
    rw [indexed, Array.size_eq_zero_iff.mp initial.sig]
    rfl
  | succ n ih =>
    rw [indexed, indexOne, tk_exact, (ranked_rows initial n).tokens]
    unfold beforePos at *
    cases tag : trivia_kind (token_kind t n.toUInt64) <;>
      simp [List.range_succ, List.filter_append, visible, tag, rankPush, ih]

def atOffset (t : Tokens) (pos off : UInt64) : UInt64 :=
  ((upcoming t pos)[off.toNat]?.map Nat.toUInt64).getD (t.kind.size.toUInt64 - 1)

theorem rank_at {p : P} {t : Tokens} (initial : Initial p t)
    (size : t.kind.size < 2^32) (pos : UInt64) (within : pos.toNat ≤ t.kind.size) :
    w32 (indexResult p).rank pos = (significantBefore t pos.toNat).toUInt64 := by
  have len : p.ntok.toNat = t.kind.size := by
    rw [initial.bound]
    exact Nat.mod_eq_of_lt (by omega)
  have rows := ranked_rows initial p.ntok.toNat
  have rank : (indexResult p).rank[pos.toNat]? = some (narrow (significantBefore t pos.toNat).toUInt64) := by
    change ((indexed p p.ntok.toNat).rank.push _)[pos.toNat]? = _
    rw [Array.getElem?_push, rows.rank]
    split
    · rename_i h
      rw [rows.sig, h]
    · exact rows.earlier _ (by omega)
  rw [(at_exact ..).2, rank]
  have le := sig_bound t pos.toNat
  exact narrow_back _ (by change (significantBefore t pos.toNat) % 2^64 < _; omega)

theorem lookahead_exact {p : P} {t : Tokens} (initial : Initial p t)
    (size : t.kind.size < 2^32) (pos off : UInt64) (within : pos.toNat ≤ t.kind.size)
    (small : off.toNat < 2^32) :
    let view := { indexResult p with pos := pos }
    idx view off = atOffset t pos off ∧
      nth view off = token_kind t (atOffset t pos off) ∧
      tword view (idx view off) = token_word t (atOffset t pos off) := by
  intro view
  have len : p.ntok.toNat = t.kind.size := by
    rw [initial.bound]
    exact Nat.mod_eq_of_lt (by omega)
  have rows := ranked_rows initial p.ntok.toNat
  let i := significantBefore t pos.toNat
  let j := i + off.toNat
  have count : i ≤ pos.toNat := sig_bound _ _
  have plus : (add i.toUInt64 off).toNat = j := by
    change (i % 2^64 + off.toNat) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  have sigSize : view.sig.size = i + (upcoming t pos).length := by
    change (indexed p p.ntok.toNat).sig.size = _
    rw [rows.sig, len, ← visible_count, visible_split t pos within, List.length_append, visible_count]
  have sigSmall : view.sig.size ≤ t.kind.size := by
    change (indexed p p.ntok.toNat).sig.size ≤ _
    rw [rows.sig, len]
    exact sig_bound ..
  have sigNat : view.sig.size.toUInt64.toNat = view.sig.size := Nat.mod_eq_of_lt (by omega)
  have rank : w32 view.rank pos = i.toUInt64 := rank_at initial size pos within
  have jumped : idx view off = atOffset t pos off := by
    change token_index view pos off = _
    simp only [token_index, «$block_token_index_0», rank, decide_eq_true_eq]
    split
    · rename_i isLt
      rw [UInt64.lt_iff_toNat_lt, plus, sigNat] at isLt
      let raw := (upcoming t pos)[off.toNat]'(by unfold j at isLt; omega)
      have seen : (upcoming t pos)[off.toNat]? = some raw := List.getElem?_eq_getElem _
      have valid := (List.mem_filter.mp (List.mem_of_getElem? seen)).1
      obtain ⟨q, lt, eq⟩ := List.mem_range'.mp valid
      have located : view.sig.toList[j]? = some (narrow raw.toUInt64) := by
        change (indexed p p.ntok.toNat).sig.toList[j]? = _
        rw [visible_rows initial, len, visible_split t pos within, List.getElem?_map,
          List.getElem?_append_right (by rw [visible_count]; exact Nat.le_add_right _ _),
          visible_count, show j - significantBefore t pos.toNat = off.toNat from Nat.add_sub_cancel_left _ _, seen]
        rfl
      change w32 view.sig (add i.toUInt64 off) = _
      rw [(at_exact ..).2, plus, ← Array.getElem?_toList, located]
      simp only [atOffset, seen, Option.map_some, Option.getD_some]
      apply narrow_back
      change raw % 2^64 < _
      omega
    · rename_i out
      rw [UInt64.lt_iff_toNat_lt, plus, sigNat] at out
      have absent : (upcoming t pos)[off.toNat]? = none :=
        List.getElem?_eq_none_iff.mpr (by unfold j at out; omega)
      change (indexed p p.ntok.toNat).ntok - 1 = _
      rw [rows.count]
      simp [atOffset, absent]
  have tokens : view.t = t := rows.tokens
  refine ⟨jumped, ?_, ?_⟩
  · change tk view (idx view off) = _
    rw [jumped, tk_exact, tokens]
  · change token_word view.t (idx view off) = _
    rw [jumped, tokens]

open LookupEquations

def tokenWordShift : UInt32 := 24
def storedWord (t : Tokens) (i : UInt64) : UInt8 :=
  (t.sym[i.toNat]?.getD 0 >>> tokenWordShift).toUInt8

theorem token_bits (t : Tokens) (i : UInt64) : token_word t i = storedWord t i := by
  simp only [token_word, «$block_token_word_0», (at_exact ..).1, Id.run, pure]
  let value := t.sym[i.toNat]?.getD 0 >>> tokenWordShift
  change UInt8.ofInt (Int.ofNat value.toNat) = value.toUInt8
  apply UInt8.toNat_inj.mp
  rw [UInt8.ofInt, UInt8.toNat_ofNat', Int.ofNat_eq_natCast]
  rw [Int.toNat_emod (Int.natCast_nonneg _) (by decide)]
  simp

/- A parenthesized argument is a type when its parentheses hold a unit or a
   tuple. The loop walks the raw kind column to the matching close. -/
abbrev TupleLoop := UInt64 → UInt64 → UInt64 → UInt8 → Tokens → Bool

def tupleLoop (base : TupleLoop) : Nat → TupleLoop
  | 0 => base
  | n+1 => opentt1 (tupleLoop base n)

def tupleNext (row : Option UInt8) (depth : UInt64) (last : UInt8)
    (next : UInt64 → UInt8 → Bool) : Bool :=
  match row with
  | none => false
  | some k =>
    if trivia_kind k then next depth last
    else if k == k_l_paren || k == k_l_bracket || k == k_l_brace then next (depth + 1) k
    else if k == k_r_paren || k == k_r_bracket || k == k_r_brace then
      if depth - 1 == 0 then last == k_l_paren else next (depth - 1) k
    else if k == k_comma && depth == 1 then true
    else next depth k

theorem tuple_open (step : TupleLoop) (i stop depth : UInt64) (last : UInt8) (t : Tokens)
    (lt : i < stop) :
    opentt1 step i stop depth last t =
      tupleNext t.kind[i.toNat]? depth last (fun d l => step (i+1) stop d l t) := by
  simp only [opentt1, lt, decide_true, ite_true, Id.run, pure, inc]
  cases t.kind[i.toNat]? with
  | none => rfl
  | some k =>
    dsimp only [tupleNext]
    cases trivia_kind k <;> cases k == k_l_paren <;> cases k == k_l_bracket <;>
      cases k == k_l_brace <;> cases k == k_r_paren <;> cases k == k_r_bracket <;>
      cases k == k_r_brace <;> cases depth - 1 == 0 <;> cases k == k_comma <;>
      cases depth == 1 <;> rfl

/-- Finish one branch of the loop body with the result of the next iteration. -/
local macro "tupleStep " later:ident : tactic =>
  `(tactic| simp (disch := omega) only [$later:ident, Bool.or_true, Bool.true_or, Bool.or_false,
    Bool.false_or, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    ite_true, ite_false, Option.getD_some])

/-- At least as long as any control-flow path back to the loop header. -/
def tupleCost := 40

theorem tuple_fuel (next : UInt64 → UInt8 → Bool) (i stop depth : UInt64) (last : UInt8)
    (t : Tokens) (n : Nat) (lt : i < stop)
    (later : ∀ m ≥ n, ∀ d l, «$block_tuple_type_at_1$fuel» (m := Option)
      m (i+1) stop d l t = some (next d l)) :
    «$block_tuple_type_at_1$fuel» (m := Option) (n+tupleCost) i stop depth last t =
      some (tupleNext t.kind[i.toNat]? depth last next) := by
  unfold tupleCost
  rw [«$block_tuple_type_at_1$fuel»]
  simp only [
    «$block_tuple_type_at_2$fuel», «$block_tuple_type_at_4$fuel», «$block_tuple_type_at_5$fuel»,
    «$block_tuple_type_at_6$fuel», «$block_tuple_type_at_8$fuel», «$block_tuple_type_at_9$fuel»,
    «$block_tuple_type_at_10$fuel», «$block_tuple_type_at_12$fuel», «$block_tuple_type_at_13$fuel»,
    «$block_tuple_type_at_14$fuel», «$block_tuple_type_at_15$fuel», «$block_tuple_type_at_16$fuel»,
    «$block_tuple_type_at_17$fuel», «$block_tuple_type_at_18$fuel», «$block_tuple_type_at_19$fuel»,
    «$block_tuple_type_at_20$fuel», «$block_tuple_type_at_21$fuel», «$block_tuple_type_at_22$fuel»,
    «$block_tuple_type_at_23$fuel», «$block_tuple_type_at_24$fuel», «$block_tuple_type_at_25$fuel»,
    «$block_tuple_type_at_26$fuel», «$block_tuple_type_at_27$fuel», «$block_tuple_type_at_28$fuel»,
    «$block_tuple_type_at_29$fuel», «$block_tuple_type_at_30$fuel», «$block_tuple_type_at_31$fuel»,
    «$block_tuple_type_at_32$fuel», «$block_tuple_type_at_34$fuel», «$block_tuple_type_at_35$fuel»,
    «$block_tuple_type_at_36$fuel», «$block_tuple_type_at_37$fuel», «$block_tuple_type_at_38$fuel»,
    «$block_tuple_type_at_39$fuel», «$block_tuple_type_at_41$fuel», «$block_tuple_type_at_42$fuel»,
    «$block_inc_0», Id.run, lt, decide_true, ite_true, pure, inc]
  cases t.kind[i.toNat]? with
  | none => rfl
  | some k =>
    simp only [tupleNext]
    cases trivia_kind k
    case true => tupleStep later
    cases k == k_l_paren
    case true => tupleStep later
    cases k == k_l_bracket
    case true => tupleStep later
    cases k == k_l_brace
    case true => tupleStep later
    cases k == k_r_paren
    case true => cases depth - 1 == 0 <;> tupleStep later
    cases k == k_r_bracket
    case true => cases depth - 1 == 0 <;> tupleStep later
    cases k == k_r_brace
    case true => cases depth - 1 == 0 <;> tupleStep later
    cases k == k_comma
    case false => tupleStep later
    cases depth == 1 <;> tupleStep later

def tupleRows (t : Tokens) (i : UInt64) (n : Nat) := (List.range' i.toNat n).map (t.kind[·]?)

def tupleScan : List (Option UInt8) → UInt64 → UInt8 → Bool
  | [], _, _ => false
  | row :: rows, depth, last => tupleNext row depth last (tupleScan rows)

theorem tuple_runs (base : TupleLoop) (t : Tokens) (stop : UInt64) (length : Nat)
    (i : UInt64) (remaining : stop.toNat - i.toNat = length) :
    ∀ depth last, ∀ n ≥ tupleCost * (length + 1),
      tupleLoop base n i stop depth last t = tupleScan (tupleRows t i length) depth last ∧
      «$block_tuple_type_at_1$fuel» (m := Option) n i stop depth last t =
        some (tupleScan (tupleRows t i length) depth last) := by
  induction length generalizing i with
  | zero =>
    intro d l n hn
    have out : ¬ i < stop := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨n, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by unfold tupleCost at hn; omega⟩
    rw [tupleLoop, «$block_tuple_type_at_1$fuel»]
    simp only [opentt1, out, decide_false, Bool.false_eq_true, ite_false, «$block_tuple_type_at_3$fuel»]
    exact ⟨rfl, rfl⟩
  | succ count ih =>
    intro d l n hn
    have lt : i < stop := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have cap := stop.toNat_lt
    have inc : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have rows : tupleRows t i (count+1) = t.kind[i.toNat]? :: tupleRows t (i+1) count := by
      simp [tupleRows, List.range'_succ, inc]
    rw [rows, tupleScan]
    specialize ih (i+1) (by omega)
    rw [Nat.mul_succ] at hn
    constructor
    · obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by unfold tupleCost at hn; omega⟩
      rw [tupleLoop, tuple_open _ _ _ _ _ _ lt]
      have step : (fun d l => tupleLoop base n (i+1) stop d l t) =
          tupleScan (tupleRows t (i+1) count) :=
        funext fun d => funext fun l => (ih d l n (by unfold tupleCost at *; omega)).1
      rw [step]
    · obtain ⟨n, rfl⟩ : ∃ m, n = m+tupleCost := ⟨n-tupleCost, by omega⟩
      exact tuple_fuel _ _ _ _ _ _ _ lt fun m ge d l => (ih d l m (by omega)).2

def tupleResult (t : Tokens) (i stop : UInt64) : Bool :=
  tupleScan (tupleRows t i (stop.toNat - i.toNat)) 0 k_eof

theorem tuple_exact (base : TupleLoop) (t : Tokens) (i stop : UInt64) :
    Settles (fun n => some (opentt (tupleLoop base n) t i stop)) (tupleResult t i stop) ∧
    Settles (fun n => «tuple_type_at$fuel» n t i stop) (tupleResult t i stop) := by
  let cut := tupleCost * (stop.toNat - i.toNat + 1)
  have runs := tuple_runs base t stop _ i rfl 0 k_eof
  refine ⟨⟨cut, fun n hn => congrArg some (runs n hn).1⟩, ⟨cut+2, ?_⟩⟩
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  simp only [«tuple_type_at$fuel», «$block_tuple_type_at_0$fuel»]
  exact (runs n (show cut ≤ n by omega)).2

/- Brackets that a capitalised name heads hold generic arguments only when a
   call, a member or a struct literal follows. The loop walks the raw kind
   column to the matching close; missing or unclosed brackets count. -/
abbrev UseLoop := UInt64 → UInt64 → UInt64 → Bool → Bool → Tokens → Bool

def useLoop (base : UseLoop) : Nat → UseLoop
  | 0 => base
  | n+1 => openbu1 (useLoop base n)

/-- What can follow generic arguments; `literal` admits a struct literal. -/
def takesArguments (literal : Bool) (k : UInt8) : Bool :=
  k == k_l_paren || k == k_colon_colon || k == k_l_brace && literal

def useNext (literal : Bool) (k : UInt8) (depth : UInt64) (closed : Bool)
    (next : UInt64 → Bool → Bool) : Bool :=
  if trivia_kind k then next depth closed
  else if closed then takesArguments literal k
  else if k == k_l_bracket then next (depth + 1) false
  else if k == k_r_bracket then next (depth - 1) (depth - 1 == 0)
  else if k == k_eof then true
  else next depth false

theorem use_kind (t : Tokens) (i : UInt64) : token_kind t i = t.kind[i.toNat]?.getD k_eof := by
  change «Option::unwrap_or» t.kind[i.toNat]? k_eof = _
  cases t.kind[i.toNat]? <;> rfl

theorem use_open (step : UseLoop) (i stop depth : UInt64) (closed literal : Bool) (t : Tokens)
    (lt : i < stop) :
    openbu1 step i stop depth closed literal t =
      useNext literal (token_kind t i) depth closed (fun d c => step (i+1) stop d c literal t) := by
  simp only [openbu1, lt, decide_true, ite_true, Id.run, pure, use_kind, inc]
  cases t.kind[i.toNat]? with
  | none => cases closed <;> cases literal <;> rfl
  | some k =>
    dsimp only [useNext, takesArguments, Option.getD_some]
    cases trivia_kind k <;> cases closed <;> cases k == k_l_paren <;> cases k == k_colon_colon <;>
      cases k == k_l_brace <;> cases literal <;> cases k == k_l_bracket <;>
      cases k == k_r_bracket <;> cases k == k_eof <;> rfl

/-- The longest control-flow path back to the loop header is the ordinary-token branch. -/
def useCost := 16

theorem use_fuel (next : UInt64 → Bool → Bool) (i stop depth : UInt64) (closed literal : Bool)
    (t : Tokens) (n : Nat) (lt : i < stop)
    (later : ∀ m ≥ n, ∀ d c, «$block_bracket_use_at_1$fuel» (m := Option)
      m (i+1) stop d c literal t = some (next d c)) :
    «$block_bracket_use_at_1$fuel» (m := Option) (n+useCost) i stop depth closed literal t =
      some (useNext literal (token_kind t i) depth closed next) := by
  unfold useCost
  rw [«$block_bracket_use_at_1$fuel»]
  simp only [
    «$block_bracket_use_at_2$fuel», «$block_bracket_use_at_3$fuel», «$block_inc_0», «$block_bracket_use_at_4$fuel», «$block_bracket_use_at_5$fuel»,
    «$block_bracket_use_at_6$fuel», «$block_bracket_use_at_7$fuel», «$block_bracket_use_at_8$fuel»,
    «$block_bracket_use_at_9$fuel», «$block_bracket_use_at_11$fuel»,
    «$block_bracket_use_at_12$fuel», «$block_bracket_use_at_13$fuel»,
    «$block_bracket_use_at_14$fuel», «$block_bracket_use_at_15$fuel»,
    «$block_bracket_use_at_16$fuel», «$block_bracket_use_at_17$fuel»,
    «$block_bracket_use_at_18$fuel», «$block_bracket_use_at_19$fuel»,
    «$block_bracket_use_at_20$fuel», «$block_bracket_use_at_21$fuel»,
    «$block_bracket_use_at_22$fuel», «$block_bracket_use_at_24$fuel»,
    «$block_bracket_use_at_25$fuel», «$block_bracket_use_at_26$fuel»,
    «$block_bracket_use_at_27$fuel», «$block_bracket_use_at_28$fuel»,
    «$block_bracket_use_at_29$fuel», «$block_bracket_use_at_30$fuel»,
    «$block_bracket_use_at_31$fuel», «$block_bracket_use_at_32$fuel»,
    «$block_bracket_use_at_34$fuel», «$block_bracket_use_at_35$fuel»,
    lt, decide_true, ite_true, Id.run, pure, use_kind, inc]
  cases t.kind[i.toNat]? with
  | none =>
    cases closed <;> cases literal <;>
      simp (disch := omega) only [later, Option.getD_none, useNext, takesArguments,
        Bool.false_eq_true, ite_false, ite_true] <;> rfl
  | some k =>
    simp only [useNext, takesArguments, Option.getD_some]
    cases trivia_kind k
    case true => tupleStep later
    cases closed
    case true =>
      cases k == k_l_paren <;> cases k == k_colon_colon <;> cases k == k_l_brace <;>
        cases literal <;> rfl
    cases k == k_l_bracket
    case true => tupleStep later
    cases k == k_r_bracket
    case true => tupleStep later
    by_cases eof : (k == k_eof) = true
    · simp (disch := omega) only [eof, later, Bool.false_eq_true, ite_true, ite_false]
    · simp (disch := omega) only [eof, later, Bool.false_eq_true, ite_true, ite_false]

def useRows (t : Tokens) (i : UInt64) (n : Nat) :=
  (List.range' i.toNat n).map (fun j => token_kind t j.toUInt64)

def useScan (literal : Bool) : List UInt8 → UInt64 → Bool → Bool
  | [], _, _ => true
  | k :: ks, d, c => useNext literal k d c (useScan literal ks)

theorem use_runs (base : UseLoop) (literal : Bool) (t : Tokens) (stop : UInt64) (length : Nat)
    (i : UInt64) (remaining : stop.toNat - i.toNat = length) :
    ∀ depth closed, ∀ n ≥ useCost * (length + 1),
      useLoop base n i stop depth closed literal t =
        useScan literal (useRows t i length) depth closed ∧
      «$block_bracket_use_at_1$fuel» (m := Option) n i stop depth closed literal t =
        some (useScan literal (useRows t i length) depth closed) := by
  induction length generalizing i with
  | zero =>
    intro d c n hn
    have out : ¬ i < stop := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨n, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by unfold useCost at hn; omega⟩
    rw [useLoop, «$block_bracket_use_at_1$fuel»]
    simp only [openbu1, out, decide_false, Bool.false_eq_true, ite_false, «$block_bracket_use_at_3$fuel»]
    exact ⟨rfl, rfl⟩
  | succ count ih =>
    intro d c n hn
    have lt : i < stop := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have cap := stop.toNat_lt
    have inc : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have rows : useRows t i (count+1) = token_kind t i :: useRows t (i+1) count := by
      simp [useRows, List.range'_succ, inc]
    rw [rows, useScan]
    specialize ih (i+1) (by omega)
    rw [Nat.mul_succ] at hn
    constructor
    · obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by unfold useCost at hn; omega⟩
      rw [useLoop, use_open _ _ _ _ _ _ _ lt]
      have step : (fun d c => useLoop base n (i+1) stop d c literal t) =
          useScan literal (useRows t (i+1) count) :=
        funext fun d => funext fun c => (ih d c n (by unfold useCost at *; omega)).1
      rw [step]
    · obtain ⟨n, rfl⟩ : ∃ m, n = m+useCost := ⟨n-useCost, by omega⟩
      exact use_fuel _ _ _ _ _ _ _ _ lt fun m ge d c => (ih d c m (by omega)).2

def useResult (literal : Bool) (t : Tokens) (i stop : UInt64) : Bool :=
  useScan literal (useRows t i (stop.toNat - i.toNat)) 0 false

theorem use_exact (base : UseLoop) (literal : Bool) (t : Tokens) (i stop : UInt64) :
    Settles (fun n => some (openbu (useLoop base n) t i stop literal))
      (useResult literal t i stop) ∧
    Settles (fun n => «bracket_use_at$fuel» n t i stop literal) (useResult literal t i stop) := by
  let cut := useCost * (stop.toNat - i.toNat + 1)
  have runs := use_runs base literal t stop _ i rfl 0 false
  refine ⟨⟨cut, fun n hn => congrArg some (runs n hn).1⟩, ⟨cut+2, ?_⟩⟩
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  simp only [«bracket_use_at$fuel», «$block_bracket_use_at_0$fuel»]
  exact (runs n (show cut ≤ n by omega)).2

def useKinds (ks : List UInt8) : List UInt8 :=
  ks.filter fun k => !trivia_kind k

theorem use_trivia (literal : Bool) (ks : List UInt8) (d : UInt64) (closed : Bool) :
    useScan literal ks d closed = useScan literal (useKinds ks) d closed := by
  induction ks generalizing d closed with
  | nil => rfl
  | cons k ks ih =>
    have tails : useScan literal ks = useScan literal (useKinds ks) :=
      funext fun d => funext fun c => ih d c
    cases tag : trivia_kind k <;>
      simp only [useKinds, List.filter_cons, tag, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, useScan, useNext, tails]

/-- Count unmatched brackets in unbounded arithmetic. At zero, inspect only
    the next significant kind. The first opening bracket is already consumed. -/
def useAfter (literal : Bool) : List UInt8 → Nat → Bool
  | [], _ => true
  | k :: ks, depth =>
    if depth = 0 then takesArguments literal k
    else if k = k_l_bracket then useAfter literal ks (depth + 1)
    else if k = k_r_bracket then useAfter literal ks (depth - 1)
    else if k = k_eof then true
    else useAfter literal ks depth

theorem use_depth (literal : Bool) (ks : List UInt8) (sig : ∀ k ∈ ks, trivia_kind k = false)
    (depth : Nat) (small : depth + ks.length < 2^64) :
    useScan literal ks depth.toUInt64 (depth == 0) = useAfter literal ks depth := by
  induction ks generalizing depth with
  | nil => rfl
  | cons k ks ih =>
    have tag := sig k (by simp)
    specialize ih (fun x hx => sig x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons] at small
    cases depth with
    | zero => simp [useScan, useNext, tag, useAfter]
    | succ d =>
      have plus (n : Nat) : (n+1).toUInt64 = n.toUInt64 + 1 := UInt64.ofNat_add n 1
      have nz (n : Nat) : (n+1 == 0) = false := by simp
      have zero : (d.toUInt64 == 0) = (d == 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
        rw [show d.toUInt64.toNat = d from Nat.mod_eq_of_lt (by omega)]
      simp only [useScan, useNext, useAfter, tag, Bool.false_eq_true, ite_false,
        beq_iff_eq, Nat.succ_ne_zero, plus, UInt64.add_sub_cancel, zero, Nat.add_sub_cancel]
      split
      · simpa only [plus, nz] using ih (d+1+1) (by omega)
      split
      · exact ih d (by omega)
      split
      · rfl
      simpa only [plus, nz] using ih (d+1) (by omega)

theorem use_opening (literal : Bool) (t : Tokens) (i stop : UInt64) (lt : i < stop)
    (tag : token_kind t i = k_l_bracket) :
    useResult literal t i stop =
      useAfter literal (useKinds (useRows t (i+1) (stop.toNat - (i.toNat+1)))) 1 := by
  have cap := stop.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at lt
  have inc : (i+1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have step : stop.toNat - i.toNat = (stop.toNat - (i.toNat + 1)) + 1 := by omega
  have opening : useKinds (useRows t i (stop.toNat - i.toNat)) =
      k_l_bracket :: useKinds (useRows t (i+1) (stop.toNat - (i.toNat+1))) := by
    rw [step]
    simp [useRows, List.range'_succ, inc, tag, useKinds,
      show trivia_kind k_l_bracket = false from by decide]
  let ks := useKinds (useRows t (i+1) (stop.toNat - (i.toNat+1)))
  have bound : 1 + ks.length < 2^64 := by
    have len := List.length_filter_le (fun k => !trivia_kind k)
      (useRows t (i+1) (stop.toNat - (i.toNat+1)))
    change ks.length ≤ _ at len
    simp only [useRows, List.length_map, List.length_range'] at len
    omega
  have sig : ∀ k ∈ ks, trivia_kind k = false := by
    intro k hk
    simpa using (List.mem_filter.mp hk).2
  unfold useResult
  rw [use_trivia, opening]
  exact use_depth literal ks sig 1 bound

def firstArg : UInt64 := 1
def secondArg : UInt64 := firstArg + 1
def thirdArg : UInt64 := secondArg + 1
def fourthArg : UInt64 := thirdArg + 1

def operand (t : Tokens) (pos off : UInt64) := token_kind t (atOffset t pos off)
def argumentWord (t : Tokens) (pos off : UInt64) := storedWord t (atOffset t pos off)

/-- The test the emitted code makes when the argument does not open a parenthesis. -/
def namedStart (t : Tokens) (pos : UInt64) : Bool :=
  generic_arguments (operand t pos firstArg) (operand t pos secondArg) (operand t pos thirdArg)
    (operand t pos fourthArg) (argumentWord t pos firstArg) (argumentWord t pos thirdArg)

/-- The decision at the opening bracket of a freshly parsed module, where a
    struct literal may follow the brackets. -/
def bracketStart (t : Tokens) (pos : UInt64) : Bool :=
  if operand t pos firstArg == k_l_paren then
    tupleResult t (atOffset t pos firstArg) t.kind.size.toUInt64
  else if namedStart t pos && operand t pos firstArg == k_upper then
    useResult true t (atOffset t pos 0) t.kind.size.toUInt64
  else namedStart t pos

/-- The raw kind column from a row, filtered for trivia. -/
def tupleKinds (t : Tokens) (i : UInt64) (n : Nat) :=
  ((List.range' i.toNat n).map (fun j => t.kind[j]?.getD k_eof)).filter (fun k => !trivia_kind k)

/-- Whether the parentheses that these significant kinds open hold a unit (the
    close follows the open) or a tuple (a comma at the outer depth). -/
def holdsTuple : List UInt8 → UInt64 → UInt8 → Bool
  | [], _, _ => false
  | k :: ks, depth, last =>
    if k = k_l_paren ∨ k = k_l_bracket ∨ k = k_l_brace then holdsTuple ks (depth + 1) k
    else if k = k_r_paren ∨ k = k_r_bracket ∨ k = k_r_brace then
      if depth - 1 = 0 then last == k_l_paren else holdsTuple ks (depth - 1) k
    else if k = k_comma ∧ depth = 1 then true
    else holdsTuple ks depth k

theorem tuple_trivia (t : Tokens) (i : UInt64) (n : Nat) (within : i.toNat + n ≤ t.kind.size)
    (small : t.kind.size < 2^64) (depth : UInt64) (last : UInt8) :
    tupleScan (tupleRows t i n) depth last = holdsTuple (tupleKinds t i n) depth last := by
  induction n generalizing i depth last with
  | zero => rfl
  | succ n ih =>
    have inc : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have found : t.kind[i.toNat]? = some (t.kind[i.toNat]'(by omega)) := Array.getElem?_eq_getElem _
    have rows : tupleRows t i (n+1) = t.kind[i.toNat]? :: tupleRows t (i+1) n := by
      simp [tupleRows, List.range'_succ, inc]
    have later : tupleScan (tupleRows t (i+1) n) =
        holdsTuple (tupleKinds t (i+1) n) :=
      funext fun d => funext fun l => ih (i+1) (by omega) d l
    have kinds : tupleKinds t i (n+1) =
        if trivia_kind (t.kind[i.toNat]'(by omega)) then tupleKinds t (i+1) n
        else t.kind[i.toNat]'(by omega) :: tupleKinds t (i+1) n := by
      cases tag : trivia_kind (t.kind[i.toNat]'(by omega)) <;>
        simp [tupleKinds, List.range'_succ, inc, found, tag]
    rw [rows, tupleScan, kinds, found, later]
    cases tag : trivia_kind (t.kind[i.toNat]'(by omega)) <;>
      simp [tupleNext, tag, holdsTuple, or_assoc]

/-- `T::f(` and `T::f[` name an associated function or operation, so the
    brackets that such a call opens hold an index. -/
def AssociatedCall (second third fourth : UInt8) : Prop :=
  second = k_colon_colon ∧ third = k_lower ∧ (fourth = k_l_paren ∨ fourth = k_l_bracket)

def ArgumentsAt (t : Tokens) (pos : UInt64) : Prop :=
  let first := operand t pos firstArg
  let second := operand t pos secondArg
  let third := operand t pos thirdArg
  let fourth := operand t pos fourthArg
  let word := argumentWord t pos firstArg
  let tail := argumentWord t pos thirdArg
  if first = k_l_paren then
    holdsTuple (tupleKinds t (atOffset t pos firstArg)
      (t.kind.size.toUInt64.toNat - (atOffset t pos firstArg).toNat)) 0 k_eof = true
  else if first = k_lower then
    ¬((is_primitive_word word = true ∨ word = w_wire_type) ∧ is_binary_operator_kind second = true) ∧
    (second = k_colon ∨ (word = w_super ∧ second = k_colon_colon) ∨
    (word = w_dyn ∧ (second = k_upper ∨ second = k_at ∨
      ((second = k_lower ∨ second = k_self_kw) ∧ third = k_colon_colon))) ∨
    ((is_primitive_word word = true ∨ word = w_wire_type) ∧
      ¬(is_float_kind_word word = true ∧ second = k_colon_colon ∧ third = k_lower ∧ tail = w_from_bits)))
  else
    (first = k_upper ∧ ¬AssociatedCall second third fourth ∧
      useResult true t (atOffset t pos 0) t.kind.size.toUInt64 = true) ∨
    first = k_l_bracket ∨ first = k_fn ∨ first = k_at ∨
    (first = k_eff ∧ (second = k_lower ∨ second = k_l_bracket)) ∨
    ((first = k_copy ∨ first = k_affine ∨ first = k_linear) ∧ second = k_fn) ∨
    (first = k_self_kw ∧ second = k_colon_colon)

/-- The argument predicate on the significant kinds, over any values the
    scan for what follows a capitalised name may settle on. -/
theorem named_arguments (first second third fourth word tail : UInt8) (used : Bool) :
    (if generic_arguments first second third fourth word tail && first == k_upper then used
      else generic_arguments first second third fourth word tail) = true ↔
    if first = k_lower then
      ¬((is_primitive_word word = true ∨ word = w_wire_type) ∧ is_binary_operator_kind second = true) ∧
      (second = k_colon ∨ (word = w_super ∧ second = k_colon_colon) ∨
      (word = w_dyn ∧ (second = k_upper ∨ second = k_at ∨
        ((second = k_lower ∨ second = k_self_kw) ∧ third = k_colon_colon))) ∨
      ((is_primitive_word word = true ∨ word = w_wire_type) ∧
        ¬(is_float_kind_word word = true ∧ second = k_colon_colon ∧ third = k_lower ∧ tail = w_from_bits)))
    else
      (first = k_upper ∧ ¬AssociatedCall second third fourth ∧ used = true) ∨
      first = k_l_bracket ∨ first = k_fn ∨ first = k_at ∨
      (first = k_eff ∧ (second = k_lower ∨ second = k_l_bracket)) ∨
      ((first = k_copy ∨ first = k_affine ∨ first = k_linear) ∧ second = k_fn) ∨
      (first = k_self_kw ∧ second = k_colon_colon) := by
  by_cases head : first = k_lower
  · have lower : (k_lower == k_upper) = false := by decide
    have word : (k_lower = k_upper) = False := by decide
    simp [generic_arguments, head, lower, word, dyn_trait_start, is_argument_word, Id.run, pure]
    grind
  by_cases upper : first = k_upper
  · have named : (k_upper == k_lower) = false := by decide
    have distinct : k_upper ≠ k_lower ∧ k_upper ≠ k_l_bracket ∧ k_upper ≠ k_fn ∧ k_upper ≠ k_at ∧
        k_upper ≠ k_eff ∧ k_upper ≠ k_copy ∧ k_upper ≠ k_affine ∧ k_upper ≠ k_linear ∧
        k_upper ≠ k_self_kw := by decide
    rw [upper]
    by_cases associated : second = k_colon_colon ∧ third = k_lower
    · obtain ⟨rfl, rfl⟩ := associated
      by_cases paren : fourth = k_l_paren <;>
        simp [generic_arguments, AssociatedCall, named, distinct, paren, Id.run, pure]
    · simp [generic_arguments, AssociatedCall, named, distinct, is_mode_kind, Id.run, pure]
      grind
  · simp [generic_arguments, head, upper, is_mode_kind, Id.run, pure]
    grind

theorem arguments_at (t : Tokens) (pos : UInt64) (size : t.kind.size < 2^32) :
    bracketStart t pos = true ↔ ArgumentsAt t pos := by
  by_cases paren : operand t pos firstArg = k_l_paren
  · have bound : t.kind.size.toUInt64.toNat = t.kind.size := Nat.mod_eq_of_lt (by omega)
    simp only [bracketStart, ArgumentsAt, paren, beq_self_eq_true, ite_true, tupleResult]
    by_cases inside : (atOffset t pos firstArg).toNat ≤ t.kind.size
    · rw [tuple_trivia _ _ _ (by rw [bound]; omega) (by omega)]
    · have empty : t.kind.size.toUInt64.toNat - (atOffset t pos firstArg).toNat = 0 := by omega
      rw [empty]
      rfl
  have other : (operand t pos firstArg == k_l_paren) = false := by simpa using paren
  simp only [bracketStart, ArgumentsAt, namedStart, other, Bool.false_eq_true, ite_false, if_neg paren]
  exact named_arguments ..

/-- The generic-call test with settled scans in place of its loops. -/
def genericResult (p : P) : Bool :=
  if tk p (idx p firstArg) == k_l_paren then tupleResult p.t (idx p firstArg) p.ntok
  else
    let generic := generic_arguments (tk p (idx p firstArg)) (nth p secondArg)
      (tk p (idx p thirdArg)) (nth p fourthArg) (tword p (idx p firstArg))
      (tword p (idx p thirdArg))
    if generic && tk p (idx p firstArg) == k_upper then
      useResult (!p.no_struct) p.t (idx p 0) p.ntok
    else generic

theorem generic_open (tuple : Tokens → UInt64 → UInt64 → Bool)
    (use : Tokens → UInt64 → UInt64 → Bool → Bool) (p : P) :
    opengc tuple use p =
      if tk p (idx p firstArg) == k_l_paren then tuple p.t (idx p firstArg) p.ntok
      else
        let generic := generic_arguments (tk p (idx p firstArg)) (nth p secondArg)
          (tk p (idx p thirdArg)) (nth p fourthArg) (tword p (idx p firstArg))
          (tword p (idx p thirdArg))
        if generic && tk p (idx p firstArg) == k_upper then
          use p.t (idx p 0) p.ntok (!p.no_struct)
        else generic := by
  cases opening : tk p (idx p 1) == k_l_paren <;>
    simp only [opengc, firstArg, fourthArg, thirdArg, secondArg, opening, Bool.false_eq_true, ite_false,
      ite_true, Id.run, pure]
  all_goals try rfl
  all_goals
    simp only [show (1:UInt64)+1 = 2 from rfl, show (2:UInt64)+1 = 3 from rfl,
      show (3:UInt64)+1 = 4 from rfl]
    cases generic_arguments (tk p (idx p 1)) (nth p 2) (tk p (idx p 3)) (nth p 4)
        (tword p (idx p 1)) (tword p (idx p 3)) <;>
      cases tk p (idx p 1) == k_upper <;> rfl

/-- The blocks from the function entry to the deepest scan it calls. -/
def genericCost := 10

theorem generic_exact (base : TupleLoop) (scan : UseLoop) (p : P) :
    Settles (fun n => some (opengc (opentt (tupleLoop base n))
      (openbu (useLoop scan n)) p)) (genericResult p) ∧
    Settles (fun n => «generic_call$fuel» n p) (genericResult p) := by
  obtain ⟨⟨a, code⟩, ⟨b, fuel⟩⟩ := tuple_exact base p.t (idx p firstArg) p.ntok
  obtain ⟨⟨c, used⟩, ⟨f, companion⟩⟩ :=
    use_exact scan (!p.no_struct) p.t (idx p 0) p.ntok
  refine ⟨⟨max a c, fun n hn => ?_⟩, ⟨max b f + genericCost, fun n hn => ?_⟩⟩
  · dsimp only
    rw [generic_open, Option.some.inj (code n (by omega)), Option.some.inj (used n (by omega))]
    rfl
  · obtain ⟨n, rfl⟩ : ∃ m, n = m+genericCost := ⟨n-genericCost, by omega⟩
    have scanned : ∀ m ≥ b, «tuple_type_at$fuel» (m := Option) m p.t (idx p 1) p.ntok =
        some (tupleResult p.t (idx p 1) p.ntok) := fuel
    have ready : ∀ m ≥ f, «bracket_use_at$fuel» (m := Option) m p.t (idx p 0) p.ntok (!p.no_struct) =
        some (useResult (!p.no_struct) p.t (idx p 0) p.ntok) := companion
    unfold genericCost
    cases opening : tk p (idx p 1) == k_l_paren
    case true =>
      simp (disch := omega) only [«generic_call$fuel», «$block_generic_call_0$fuel»,
        «$block_generic_call_1$fuel», genericResult, firstArg, opening, ite_true, pure, scanned]
    cases generic : generic_arguments (tk p (idx p 1)) (nth p 2) (tk p (idx p 3)) (nth p 4)
        (tword p (idx p 1)) (tword p (idx p 3)) <;>
      cases upper : tk p (idx p 1) == k_upper <;>
      simp (disch := omega) only [«generic_call$fuel», «$block_generic_call_0$fuel»,
        «$block_generic_call_2$fuel», «$block_generic_call_3$fuel», «$block_generic_call_5$fuel»,
        «$block_generic_call_6$fuel», «$block_generic_call_7$fuel», «$block_generic_call_8$fuel»,
        «$block_generic_call_9$fuel», «$block_generic_call_10$fuel», genericResult, firstArg,
        secondArg, thirdArg, fourthArg, show (1:UInt64)+1 = 2 from rfl,
        show (2:UInt64)+1 = 3 from rfl, show (3:UInt64)+1 = 4 from rfl, opening, generic, upper, ready, Bool.and_false, Bool.and_true,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, pure] <;> rfl

/-- Indexing leaves the parser's restriction on struct literals alone. -/
theorem indexed_literal (p : P) (n : Nat) : (indexed p n).no_struct = p.no_struct := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [indexed, indexOne]
    split <;> exact ih

theorem bracket_lookahead {p : P} {t : Tokens} (initial : Initial p t)
    (size : t.kind.size < 2^32) (pos : UInt64) (within : pos.toNat ≤ t.kind.size)
    (fresh : p.no_struct = false) :
    genericResult { indexResult p with pos := pos } = bracketStart t pos := by
  let view := { indexResult p with pos := pos }
  obtain ⟨at1, one, x⟩ := lookahead_exact initial size pos firstArg within (by decide)
  obtain ⟨_, two, _⟩ := lookahead_exact initial size pos secondArg within (by decide)
  obtain ⟨_, three, y⟩ := lookahead_exact initial size pos thirdArg within (by decide)
  obtain ⟨_, four, _⟩ := lookahead_exact initial size pos fourthArg within (by decide)
  have rows := ranked_rows initial p.ntok.toNat
  have tokens : view.t = t := rows.tokens
  have bound : view.ntok = t.kind.size.toUInt64 := rows.count
  have first : tk view (idx view firstArg) = operand t pos firstArg := by
    rw [at1, tk_exact, tokens]
    rfl
  have third : tk view (idx view thirdArg) = operand t pos thirdArg := by
    rw [(lookahead_exact initial size pos thirdArg within (by decide)).1, tk_exact, tokens]
    rfl
  have opened : idx view 0 = atOffset t pos 0 :=
    (lookahead_exact initial size pos 0 within (by decide)).1
  have middle : nth view secondArg = operand t pos secondArg := two
  have outer : nth view fourthArg = operand t pos fourthArg := four
  have word : tword view (idx view firstArg) = argumentWord t pos firstArg := by
    refine x.trans ?_
    exact token_bits ..
  have tail : tword view (idx view thirdArg) = argumentWord t pos thirdArg := by
    refine y.trans ?_
    exact token_bits ..
  have literal : (!view.no_struct) = true := by
    change (!(indexed p p.ntok.toNat).no_struct) = true
    rw [indexed_literal, fresh]
    rfl
  change genericResult view = _
  unfold genericResult bracketStart namedStart
  rw [first, third, middle, outer, word, tail, opened, tokens, bound, literal, at1]

theorem parsed_bracket (base : Indexing) (scan : TupleLoop) (use : UseLoop)
    (source : Array UInt8) (t : Tokens)
    (d : Diags) (syms diagnostics depth pos : UInt64) (size : t.kind.size < 2^32)
    (within : pos.toNat ≤ t.kind.size) :
    Settles (fun n =>
      let p := openA (openQ (indexLoop base n)) source t d syms diagnostics depth
      some (opengc (opentt (tupleLoop scan n)) (openbu (useLoop use n))
        { p with pos := pos })) (bracketStart t pos) ∧
    Settles (fun n => do
      let p ← «parse_tokens_new$fuel» n source t d syms diagnostics depth
      «generic_call$fuel» n { p with pos := pos }) (bracketStart t pos) := by
  obtain ⟨initial, ⟨a, emitted⟩, ⟨b, fuel⟩⟩ := parser_input base source t d syms diagnostics depth
  let view := { indexResult (parseInput source t d syms diagnostics depth) with pos := pos }
  obtain ⟨⟨c, call⟩, ⟨f, companion⟩⟩ := generic_exact scan use view
  rw [← bracket_lookahead initial size pos within rfl]
  refine ⟨⟨max a c, fun n ge => ?_⟩, ⟨max b f, fun n ge => ?_⟩⟩
  · dsimp only
    rw [Option.some.inj (emitted n (by omega))]
    exact call n (by omega)
  · dsimp only
    have ready := fuel n (by omega)
    dsimp only at ready
    rw [ready]
    exact companion n (by omega)

/-- Both generated forms compute the independent raw-column predicate at large enough fuel. -/
theorem argument_decision (base : Indexing) (scan : TupleLoop) (use : UseLoop)
    (source : Array UInt8) (t : Tokens)
    (d : Diags) (syms diagnostics depth pos : UInt64) (size : t.kind.size < 2^32)
    (within : pos.toNat ≤ t.kind.size) :
    ∃ bound, ∀ n ≥ bound,
      let p := openA (openQ (indexLoop base n)) source t d syms diagnostics depth
      let answer := opengc (opentt (tupleLoop scan n)) (openbu (useLoop use n))
        { p with pos := pos }
      (do
        let p ← «parse_tokens_new$fuel» n source t d syms diagnostics depth
        «generic_call$fuel» n { p with pos := pos } : Option Bool) = some answer ∧
      (answer = true ↔ ArgumentsAt t pos) := by
  obtain ⟨⟨a, code⟩, ⟨b, fuel⟩⟩ := parsed_bracket base scan use source t d syms diagnostics depth pos size within
  refine ⟨max a b, fun n ge => ?_⟩
  have expected := Option.some.inj (code n (by omega))
  dsimp only at expected ⊢
  rw [expected]
  exact ⟨fuel n (by omega), arguments_at t pos size⟩

end Lookup.Vesper.InternerProof
