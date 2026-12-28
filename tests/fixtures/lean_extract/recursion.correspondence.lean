import ExtractorSoundness
import VesperExtracted.Recursion
import VesperExtracted.RecursionInput

namespace VesperProofs.Recursion

open Vesper.Generator.OwnedIR

private def sourceDrain (fuel : Nat) (n : UInt64) : Option Result :=
  invoke sourceProgram fuel "drain_state" [.word n]

private def output (n : UInt64) : Result := ⟨.word n, [.word n], []⟩

private def resume (result : Result) : Option Result :=
  match result.outputs with
  | [value] => some ⟨result.value, [value], result.calls⟩
  | _ => none

private theorem assign_word (a b : UInt64) :
    put [("n", .word a)] ("n", []) (.word b) = some [("n", .word b)] := rfl

private theorem subtract_one (n : UInt64) :
    WordWidth.apply .bits64 (.wrap .sub) n 1 = n - 1 := rfl

private theorem source_step (fuel : Nat) (n : UInt64) :
    sourceDrain (fuel + 3) n =
      if n = 0 then some (output 0)
      else (sourceDrain (fuel + 1) (n - 1)).bind resume := by
  by_cases zero : n = 0
  · subst n
    rfl
  · rw [ite_eq_right zero]
    conv =>
      lhs
      simp [sourceDrain, invoke, invokeWith, invokeWithSemantics, sourceProgram, Option.bind, guard]
      rw [run_succ]
      simp [runStep, evalSourceBlock, blockStep, field, List.lookup, Option.bind, guard, zero]
      rw [run_succ]
      simp [runStep, evalSourceBlock, blockStep, field, List.lookup, Option.bind, guard, assign_word,
        subtract_one, show (Access.inoutArg == Access.inoutArg) = true from rfl] <;> rfl
    conv =>
      lhs
      pattern run _ _ _ _ (fuel + 1) _ 0 _
      change sourceDrain (fuel + 1) (n - 1)
    generalize sourceDrain (fuel + 1) (n - 1) = child
    cases child with
    | none => rfl
    | some result =>
      rcases result with ⟨value, outputs, calls⟩
      rcases outputs with _ | ⟨updated, _ | ⟨extra, rest⟩⟩
      · rfl
      · rfl
      · rfl

private theorem source_small (fuel : Nat) (n : UInt64) (small : fuel < 3) :
    sourceDrain fuel n = none := by
  have casesFuel : fuel = 0 ∨ fuel = 1 ∨ fuel = 2 := by omega
  rcases casesFuel with rfl | rfl | rfl
  · rfl
  all_goals
    by_cases zero : n = 0
    · subst n
      rfl
    · simp [sourceDrain, invoke, invokeWith, invokeWithSemantics, sourceProgram,
        run_succ, runStep, evalSourceBlock, blockStep, field, List.lookup, Option.bind, guard,
        returnValues, assign_word, subtract_one, zero,
        show (Access.inoutArg == Access.inoutArg) = true from rfl] <;> rfl

/-- The branch and recursive call lower the next call's fuel by two.
The base case needs fuel three for its branch, jump and return. -/
private theorem source_fuel_exact (fuel : Nat) (n : UInt64) :
    sourceDrain fuel n = if 2 * n.toNat + 3 ≤ fuel then some (output 0) else none := by
  induction fuel using Nat.strongRecOn generalizing n with
  | ind fuel ih =>
    by_cases small : fuel < 3
    · rw [source_small fuel n small, ite_eq_right]
      omega
    · obtain ⟨remaining, rfl⟩ : ∃ remaining, fuel = remaining + 3 :=
        ⟨fuel - 3, by omega⟩
      rw [source_step]
      by_cases zero : n = 0
      · subst n
        simp
      · rw [ite_eq_right zero, ih (remaining + 1) (by omega)]
        have nonzero : n.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
        have threshold : 2 * (n - 1).toNat + 3 ≤ remaining + 1 ↔
            2 * n.toNat + 3 ≤ remaining + 3 := by
          rw [countdown_sub n zero]
          omega
        simp only [threshold]
        split <;> rfl

private theorem measured_zero (n : UInt64) : drainMeasured n = 0 := by
  induction n using drainMeasured.induct <;> rw [drainMeasured] <;> simp_all

private def returnedTuple (result : Result) : Option (UInt64 × UInt64) :=
  match result.value, result.outputs with
  | .word answer, [.word counter] => some (answer, counter)
  | _, _ => none

theorem source_completes_iff (fuel : Nat) (n : UInt64) :
    (invoke sourceProgram fuel "drain_state" [.word n]).isSome ↔
      2 * n.toNat + 3 ≤ fuel := by
  change (sourceDrain fuel n).isSome ↔ _
  rw [source_fuel_exact]
  split <;> simp_all

/-- One extracted recursion step accounts for two PlaceIR steps, with one
additional step for the PlaceIR return continuation. -/
theorem source_matches_extracted (fuel : Nat) (n : UInt64) :
    (invoke sourceProgram (2 * fuel + 1) "drain_state" [.word n]).bind returnedTuple =
      Vesper.«drain_state$fuel» (m := Option) fuel n := by
  change (sourceDrain (2 * fuel + 1) n).bind returnedTuple = _
  rw [source_fuel_exact, drain_state_fuel_exact, measured_zero]
  have threshold : 2 * n.toNat + 3 ≤ 2 * fuel + 1 ↔ n.toNat < fuel := by omega
  simp only [threshold]
  split <;> rfl

theorem model_matches_extracted (fuel : Nat) (n : UInt64) :
    (Vesper.ExtractorSoundness.invokeEmitted sourceProgram (2 * fuel + 1) "drain_state"
      [.word n]).bind returnedTuple = Vesper.«drain_state$fuel» (m := Option) fuel n := by
  rw [Vesper.ExtractorSoundness.invocation_correspondence]
  exact source_matches_extracted fuel n

/-- The non-tail recursive length function consumes its list and resumes
the caller with the result of the recursive call. Its activation depth is
the number of constructors, and each tail is held in a box. -/
noncomputable def listRank : Vesper.List → Nat :=
  Vesper.List.rec (motive := fun _ => Nat) 0 (fun _ _ depth => depth + 1)

noncomputable def listLength : Vesper.List → UInt64 :=
  Vesper.List.rec (motive := fun _ => UInt64) 0 (fun _ _ len => 1 + len)

private noncomputable def listWord : Vesper.List → Value :=
  Vesper.List.rec (motive := fun _ => Value) (.data "List::Nil" [])
    (fun head _ tail =>
      .data "List::Cons" [("head", .word head), ("tail", .data "Box" [("0", tail)])])

private def lengthResult (len : UInt64) : Result := ⟨.word len, [], []⟩

private def lengthFn : Function :=
  (sourceProgram.lookup "length").getD ⟨"", [], []⟩

private theorem length_call_block : lengthFn.blocks[3]? = some
    ⟨[], [(6, .bind (.data "List::Cons"
            [("head", .bind "$slot4_head"), ("tail", .bind "$slot5_tail")]) 0),
          (7, .read .sink ("$slot5_tail", [])),
          (9, .bind (.data "Box" [("0", .bind "$slot8_rest")]) 7),
          (10, .word 1), (11, .read .sink ("$slot8_rest", [])),
          (12, .call "length" [⟨.sink, 11, some ("$slot8_rest", [])⟩]),
          (13, .arithmetic .bits64 (.wrap .add) 10 12)], .jump 1 [13]⟩ := rfl

private theorem bind_list (fuel : Nat) (head : UInt64) (tail : Vesper.List) :
    bindPat (fuel + 2)
      (.data "List::Cons" [("head", .bind "$slot4_head"), ("tail", .bind "$slot5_tail")])
      (listWord (.Cons head tail)) =
    some [("$slot4_head", .word head), ("$slot5_tail", .data "Box" [("0", listWord tail)])] := rfl

private theorem bind_box (fuel : Nat) (tail : Vesper.List) :
    bindPat (fuel + 2) (.data "Box" [("0", .bind "$slot8_rest")])
      (.data "Box" [("0", listWord tail)]) =
    some [("$slot8_rest", listWord tail)] := rfl

/-- Each activation of the source program costs two steps of fuel and the
return continuation one more. With enough fuel for every activation the
source program returns the length of the list, and otherwise it runs out of
fuel. -/
theorem list_source_returns (fuel : Nat) (xs : Vesper.List) :
    invoke sourceProgram (2 * fuel + 1) "length" [listWord xs] =
      if listRank xs < fuel then some (lengthResult (listLength xs)) else none := by
  induction fuel generalizing xs with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    cases xs <;> rfl
  | succ fuel ih =>
    rw [show 2 * (fuel + 1) + 1 = (2 * fuel + 1) + 2 by omega]
    cases xs with
    | Nil => rfl
    | Cons head tail =>
      change run evalSourceBlock returnValues sourceProgram (fun _ _ => false)
        (2 * fuel + 2) lengthFn 3 ⟨[], [(0, listWord (.Cons head tail))], []⟩ = _
      rw [run_succ]
      have fn : sourceProgram.lookup "length" = some lengthFn := rfl
      have params : lengthFn.params = [("l", .sink)] := rfl
      simp [runStep, length_call_block, evalSourceBlock, blockStep, bind_list, bind_box, List.lookup_cons, guard,
        field, fn, params, show ("$slot5_tail" == "$slot4_head") = false from rfl,
        show (Access.sink == Access.sink) = true from rfl, Option.bind]
      have child := ih tail
      change run evalSourceBlock returnValues sourceProgram (fun _ _ => false)
        (2 * fuel + 1) lengthFn 0 ⟨[("l", listWord tail)], [], []⟩ = _ at child
      rw [child]
      have rank : listRank (.Cons head tail) = listRank tail + 1 := rfl
      have total : listLength (.Cons head tail) = 1 + listLength tail := rfl
      rw [rank, total]
      by_cases enough : listRank tail < fuel
      · rw [ite_eq_left enough, ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right enough, ite_eq_right (by omega)]

/-- The emitted companion of `length` answers at the same activation depth. -/
theorem length_fuel_exact (fuel : Nat) (xs : Vesper.List) :
    Vesper.«length$fuel» (m := Option) fuel xs =
      if listRank xs < fuel then some (listLength xs) else none := by
  induction fuel generalizing xs with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    cases xs <;> simp [Vesper.«length$fuel», Vesper.VesperDiverge.diverge]
  | succ fuel ih =>
    cases xs with
    | Nil => rfl
    | Cons head tail =>
      have step : Vesper.«length$fuel» (m := Option) (fuel + 1) (.Cons head tail) =
          (Vesper.«length$fuel» (m := Option) fuel tail).bind (fun len => some (1 + len)) := by
        simp only [Vesper.«length$fuel»]
        rfl
      rw [step, ih]
      have rank : listRank (.Cons head tail) = listRank tail + 1 := rfl
      have total : listLength (.Cons head tail) = 1 + listLength tail := rfl
      rw [rank, total]
      by_cases enough : listRank tail < fuel
      · rw [ite_eq_left enough, ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right enough, ite_eq_right (by omega)]
        rfl

private def returnedWord (result : Result) : Option UInt64 :=
  match result.value with
  | .word answer => some answer
  | _ => none

theorem list_source_matches_extracted (fuel : Nat) (xs : Vesper.List) :
    (invoke sourceProgram (2 * fuel + 1) "length" [listWord xs]).bind returnedWord =
      Vesper.«length$fuel» (m := Option) fuel xs := by
  rw [list_source_returns, length_fuel_exact]
  split <;> rfl

theorem list_tree_matches_extracted (fuel : Nat) (xs : Vesper.List) :
    Vesper.ExtractorSoundness.invokeInput sourceTree sourceNames (2 * fuel + 1)
      "length" [listWord xs] =
      .ok (if listRank xs < fuel then some (lengthResult (listLength xs)) else none) := by
  rw [Vesper.ExtractorSoundness.invocation_checked (Validation.input_decoded sourceProgram_validated),
    Vesper.ExtractorSoundness.invocation_correspondence, list_source_returns]

end VesperProofs.Recursion
