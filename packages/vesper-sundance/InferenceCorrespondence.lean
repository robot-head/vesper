import DecisionExtracted
import QualifierInference

/- The executable primitives here come from src/refine.ves. -/
namespace Vesper.DecisionCorrespondence

/-! ## Bounded invariant inference (`refine.ves`)

The extracted storage, retirement and round operations drive a modeled
scan over supplied solver answers. Each pass sees a fixed set of live
assumptions. Soundness of individual queries is a separate premise. -/
namespace Sundance

open QualifierInference (InferenceState InfStatus Verdict Candidate retirePass
  aliveCandidates runRounds runInference)
open LoopQualifiers (Loop Valid InductiveFamily Models Reaches)

-- Tags from INFERRING and CONVERGED. Every other status fails closed.
private abbrev runningTag : UInt64 := 0
private abbrev convergedTag : UInt64 := 1

def stage (s : UInt64) : InfStatus :=
  if s = runningTag then .inferring else if s = convergedTag then .converged else .gaveUp

def decode (inf : Inference) : InferenceState :=
  ⟨inf.alive.toList.map (· == 1), inf.rounds.toNat, inf.changed, stage inf.status⟩

def bounds (limits : Limits) : QualifierInference.Limits :=
  ⟨limits.max_qualifiers.toNat, limits.max_rounds.toNat⟩

/-- No candidate is lost to the word conversion. Truncation at generation
puts the entire set in the failure state. -/
theorem initial (c : Candidates) (lim : Limits) (fits : c.shape.size < UInt64.size) :
    decode (inference c lim) = QualifierInference.initInference c.shape.size c.truncated := by
  cases h : c.truncated <;>
    simp [decode, inference, Id.run, pure, h, QualifierInference.initInference, stage,
      runningTag, convergedTag, Nat.mod_eq_of_lt fits]

theorem accepted (inf : Inference) :
    admits (conclude inf) = true ↔ QualifierInference.conclude (decode inf) = .valid := by
  by_cases ok : inf.status = 1
  · simp [admits, conclude, outcome, Id.run, pure, QualifierInference.conclude, decode, stage,
      runningTag, convergedTag, ok]
  · by_cases active : inf.status = 0 <;>
      simp [admits, conclude, outcome, Id.run, pure, QualifierInference.conclude, decode, stage,
        runningTag, convergedTag, ok, active]

/-- A round with no retirements closes even at the limit. The round
counter advances only while strictly below the limit. -/
theorem next (inf : Inference) (lim : Limits) :
    let step := next_round inf lim
    let st := decode inf
    (step.1, decode step.2) =
      if st.status ≠ .inferring then (false, st)
      else if !st.changed then (false, { st with status := .converged })
      else if st.rounds ≥ (bounds lim).maxRounds then (false, { st with status := .gaveUp })
      else (true, { st with rounds := st.rounds + 1, changed := false }) := by
  have add (h : inf.rounds.toNat < lim.max_rounds.toNat) :
      (inf.rounds + 1).toNat = inf.rounds.toNat + 1 := by
    have room := lim.max_rounds.toNat_lt_size
    simp only [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h room)
  by_cases active : inf.status = 0
  · cases changed : inf.changed
    · simp [next_round, decode, stage, Id.run, pure, active, changed, runningTag, convergedTag]
    · by_cases spent : lim.max_rounds ≤ inf.rounds
      · have le := UInt64.le_iff_toNat_le.mp spent
        simp [next_round, decode, stage, bounds, Id.run, pure, active, changed,
          runningTag, convergedTag, spent, le]
      · have lt := Nat.lt_of_not_ge (mt UInt64.le_iff_toNat_le.mpr spent)
        simp [next_round, decode, stage, bounds, Id.run, pure, active, changed,
          runningTag, spent, Nat.not_le.mpr lt, add lt]
  · simp [next_round, decode, stage, Id.run, pure, active, runningTag, convergedTag]
    split <;> simp

theorem read_bit (inf : Inference) (i : UInt64) :
    is_alive inf i = ((decode inf).alive[i.toNat]?).getD false := by
  simp [is_alive, decode, «Option::unwrap_or», Id.run, pure]
  cases inf.alive[i.toNat]? <;> rfl

theorem retire_bit (inf : Inference) (i : UInt64) (live : is_alive inf i = true) :
    decode (retire inf i).2 =
      { decode inf with alive := (decode inf).alive.set i.toNat false, changed := true } := by
  simp [is_alive, Id.run, pure] at live
  simp [retire, decode, Id.run, pure, live]

/-- One scan in source order. An unproved active candidate is retired
once. The caller supplies the verdict of each attempted query. -/
def sweep {Q : Type} (oracle : Q → Verdict) : List Q → Nat → Inference → Inference
  | [], _, inf => inf
  | q :: qs, i, inf =>
    let active := is_alive inf i.toUInt64
    let step := if active && !QualifierInference.admits (oracle q)
                then (retire inf i.toUInt64).2 else inf
    sweep oracle qs (i + 1) step

theorem sweep_suffix {Q : Type} (oracle : Q → Verdict) (qs : List Q)
    (inf : Inference) (pre bits : List Bool)
    (splitAt : (decode inf).alive = pre ++ bits)
    (size : qs.length = bits.length)
    (fits : pre.length + bits.length ≤ UInt64.size) :
    decode (sweep oracle qs pre.length inf) =
      { decode inf with
        alive := pre ++ (retirePass oracle qs bits).1
        changed := inf.changed || (retirePass oracle qs bits).2 } := by
  induction qs generalizing pre bits inf with
  | nil =>
    cases bits with
    | nil =>
      rw [sweep, retirePass]
      simp only [List.append_nil, Bool.or_false]
      simp only [List.append_nil] at splitAt
      rw [← splitAt]
      rfl
    | cons => simp at size
  | cons q qs ih =>
    cases bits with
    | nil => simp at size
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at size fits
      have index : pre.length.toUInt64.toNat = pre.length := by
        exact Nat.mod_eq_of_lt (show pre.length < UInt64.size by omega)
      have read : is_alive inf pre.length.toUInt64 = b := by
        rw [read_bit, index, splitAt, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have room (x : Bool) : (pre ++ [x]).length + bs.length ≤ UInt64.size := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have keep := ih inf (pre ++ [b]) bs (by simpa using splitAt) size (room b)
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.append_assoc, List.cons_append, List.nil_append] at keep
      rw [sweep, read, retirePass]
      cases b with
      | false => simpa using keep
      | true =>
        cases answer : QualifierInference.admits (oracle q) with
        | true => simpa using keep
        | false =>
          have dropped := retire_bit inf pre.length.toUInt64 read
          rw [index, splitAt, List.set_append_right _ _ (Nat.le_refl _)] at dropped
          simp only [Nat.sub_self, List.set_cons_zero] at dropped
          have rest := ih (retire inf pre.length.toUInt64).2 (pre ++ [false]) bs
            (by rw [dropped]; simp) size (room false)
          have changed : (retire inf pre.length.toUInt64).2.changed = true :=
            congrArg InferenceState.changed dropped
          simp [dropped, changed] at rest
          simpa using rest

theorem sweep_all {Q : Type} (oracle : Q → Verdict) (qs : List Q) (inf : Inference)
    (size : qs.length = (decode inf).alive.length) (fits : qs.length ≤ UInt64.size) :
    decode (sweep oracle qs 0 inf) =
      { decode inf with
        alive := (retirePass oracle qs (decode inf).alive).1
        changed := inf.changed || (retirePass oracle qs (decode inf).alive).2 } :=
  sweep_suffix oracle qs inf [] (decode inf).alive rfl size (by simpa [← size] using fits)

/-- A preservation pass uses exactly the live hypotheses at its start. -/
def rounds {Q : Type} (oracle : Option (List Q) → Q → Verdict) (qs : List Q)
    (lim : Limits) : Nat → Inference → Inference
  | 0, inf => inf
  | fuel + 1, inf =>
    let step := next_round inf lim
    if step.1 then
      let current := aliveCandidates qs (decode inf).alive
      rounds oracle qs lim fuel (sweep (oracle (some current)) qs 0 step.2)
    else step.2

theorem round_sequence {Q : Type} (oracle : Option (List Q) → Q → Verdict) (qs : List Q)
    (lim : Limits) (fuel : Nat) (inf : Inference) (size : qs.length = (decode inf).alive.length)
    (fits : qs.length ≤ UInt64.size) :
    decode (rounds oracle qs lim fuel inf) =
      runRounds oracle qs (bounds lim) fuel (decode inf) := by
  induction fuel generalizing inf with
  | zero => rfl
  | succ fuel ih =>
    have gate := next inf lim
    dsimp only at gate
    rw [rounds, runRounds]
    generalize next_round inf lim = step at gate ⊢
    dsimp only
    by_cases advance : step.1 = true
    · rw [ite_eq_left advance]
      rw [advance] at gate
      split at gate
      · simp at gate
      · rename_i active
        split at gate
        · simp at gate
        · rename_i changed
          split at gate
          · simp at gate
          · rename_i remaining
            have started := (Prod.mk.inj gate).2
            have count : qs.length = (decode step.2).alive.length := by rw [started]; exact size
            let oracle' := oracle (some (aliveCandidates qs (decode inf).alive))
            have pass := sweep_all oracle' qs step.2 count fits
            have fresh : step.2.changed = false := congrArg InferenceState.changed started
            rw [started, fresh] at pass
            simp only [Bool.false_or] at pass
            have len := QualifierInference.retirePass_length oracle' qs _ size
            have count' : qs.length = (decode (sweep oracle' qs 0 step.2)).alive.length := by
              rw [pass]
              exact size.trans len.symm
            rw [ih _ count', pass]
            simp only [ite_eq_right active, ite_eq_right changed, ite_eq_right remaining, oracle']
            have still : (decode inf).status = .inferring := Classical.byContradiction active
            simp only [still]
    · rw [ite_eq_right advance]
      have off : step.1 = false := Bool.eq_false_iff.mpr advance
      rw [off] at gate
      split
      · rename_i inactive
        rw [ite_eq_left inactive] at gate
        exact (Prod.mk.inj gate).2
      · rename_i active
        rw [ite_eq_right active] at gate
        split
        · rename_i done
          rw [ite_eq_left done] at gate
          exact (Prod.mk.inj gate).2
        · rename_i more
          rw [ite_eq_right more] at gate
          split
          · rename_i exhausted
            rw [ite_eq_left exhausted] at gate
            exact (Prod.mk.inj gate).2
          · rename_i available
            rw [ite_eq_right available] at gate
            simp at gate

/-- The entry pass also runs for a truncated vector. In that case its
contents cannot affect admission. Two extra steps suffice to observe a
stop at the round limit, as in `runInference`. -/
def drive {Q : Type} (oracle : Option (List Q) → Q → Verdict) (qs : List Q)
    (c : Candidates) (lim : Limits) : Inference :=
  let start := sweep (oracle none) qs 0 (inference c lim)
  rounds oracle qs lim (lim.max_rounds.toNat + 2) start

theorem entry {Q : Type} (oracle : Q → Verdict) (qs : List Q) (c : Candidates)
    (lim : Limits) (size : qs.length = c.shape.size) (fits : c.shape.size < UInt64.size) :
    decode (sweep oracle qs 0 (inference c lim)) =
      { QualifierInference.initInference qs.length c.truncated with
        alive := (retirePass oracle qs (List.replicate qs.length true)).1 } := by
  have started := initial c lim fits
  rw [← size] at started
  have count : qs.length = (decode (inference c lim)).alive.length := by
    rw [started]
    exact (List.length_replicate ..).symm
  have changed : (inference c lim).changed = true := congrArg InferenceState.changed started
  rw [sweep_all oracle qs _ count (by omega), started, changed]
  rfl

theorem drive_exact (oracle : Option (List Candidate) → Candidate → Verdict)
    (qs : List Candidate) (c : Candidates) (lim : Limits)
    (size : qs.length = c.shape.size) (fits : c.shape.size < UInt64.size) :
    let result := decode (drive oracle qs c lim)
    if c.truncated then result.status = .gaveUp else
      result = runInference oracle ⟨qs, c.truncated⟩ qs (bounds lim) := by
  let first := sweep (oracle none) qs 0 (inference c lim)
  have pass := entry (oracle none) qs c lim size fits
  have len := QualifierInference.retirePass_length (oracle none) qs
    (List.replicate qs.length true) (List.length_replicate ..).symm
  have count : qs.length = (decode first).alive.length := by
    unfold first
    rw [pass]
    exact ((List.length_replicate ..).symm.trans len.symm)
  simp only [drive]
  rw [round_sequence oracle qs lim _ _ count (by omega), pass]
  cases cut : c.truncated with
  | true =>
    rw [runRounds]
    simp [QualifierInference.initInference]
  | false =>
    simp only [runInference, QualifierInference.initInference, Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, bounds]

theorem admission (oracle : Option (List Candidate) → Candidate → Verdict)
    (qs : List Candidate) (c : Candidates) (lim : Limits)
    (size : qs.length = c.shape.size) (fits : c.shape.size < UInt64.size) :
    admits (conclude (drive oracle qs c lim)) = true ↔
      QualifierInference.conclude (runInference oracle ⟨qs, c.truncated⟩ qs (bounds lim)) = .valid := by
  have run := drive_exact oracle qs c lim size fits
  rw [accepted]
  dsimp only at run
  split at run
  · rename_i cut
    have stop := QualifierInference.truncated_gives_up oracle ⟨qs, c.truncated⟩ qs (bounds lim) cut
    simp only [stop, iff_false]
    unfold QualifierInference.conclude
    rw [run]
    decide
  · rw [run]

theorem invariant {S : Type} (L : Loop S Candidate)
    (oracle : Option (List Candidate) → Candidate → Verdict)
    (sound : ∀ phase q, oracle phase q = .valid → Valid L phase q)
    (qs : List Candidate) (c : Candidates) (lim : Limits)
    (size : qs.length = c.shape.size) (fits : c.shape.size < UInt64.size)
    (admit : admits (conclude (drive oracle qs c lim)) = true) :
    let kept := aliveCandidates qs (decode (drive oracle qs c lim)).alive
    InductiveFamily L kept ∧ ∀ s, Reaches L s → Models L kept s := by
  have go := (admission oracle qs c lim size fits).mp admit
  have run := drive_exact oracle qs c lim size fits
  dsimp only at run ⊢
  split at run
  · rename_i cut
    exact False.elim (QualifierInference.truncated_gives_up oracle ⟨qs, c.truncated⟩ qs (bounds lim) cut go)
  · rw [run]
    exact QualifierInference.converged_inductive_sound L oracle sound _ qs _ go

theorem greatest {S : Type} (L : Loop S Candidate)
    (oracle : Option (List Candidate) → Candidate → Verdict)
    (sound : ∀ phase q, oracle phase q = .valid → Valid L phase q)
    (complete : ∀ phase q, Valid L phase q → oracle phase q = .valid)
    (qs : List Candidate) (c : Candidates) (lim : Limits)
    (size : qs.length = c.shape.size) (fits : c.shape.size < UInt64.size)
    (full : c.truncated = false) (room : qs.length < lim.max_rounds.toNat) :
    let kept := aliveCandidates qs (decode (drive oracle qs c lim)).alive
    admits (conclude (drive oracle qs c lim)) = true ∧
    kept.Sublist qs ∧ InductiveFamily L kept ∧
    ∀ rival, rival ⊆ qs → InductiveFamily L rival → rival ⊆ kept := by
  have run := drive_exact oracle qs c lim size fits
  simp only [full, Bool.false_eq_true, ↓reduceIte] at run
  dsimp only
  rw [accepted, run]
  have done := QualifierInference.inference_terminates_bounded oracle ⟨qs, false⟩ qs (bounds lim) rfl room
  exact ⟨by simp [QualifierInference.conclude, done.1],
    QualifierInference.converged_greatest_when_exact L oracle sound complete ⟨qs, false⟩ qs
      (bounds lim) rfl room⟩

/-- The checker builds three parallel vectors. The tag function accounts
for the numbering of qualifiers at the call site. Word conversion of the
two arguments is explicit. -/
def packed (tag : QualifierInference.QualShape → UInt64)
    (qs : List Candidate) (truncated : Bool) : Candidates :=
  ⟨(qs.map fun q => tag q.shape).toArray, (qs.map fun q => q.left.toUInt64).toArray,
    (qs.map fun q => q.right.toUInt64).toArray, truncated⟩

def collect (tag : QualifierInference.QualShape → UInt64)
    (lim : Limits) (qs : List Candidate) : Candidates :=
  qs.foldl (fun acc q =>
    (add_shape acc (tag q.shape) q.left.toUInt64 q.right.toUInt64 lim).2) candidates

theorem push (tag : QualifierInference.QualShape → UInt64) (lim : Limits)
    (qs : List Candidate) (truncated : Bool) (q : Candidate)
    (fits : qs.length < UInt64.size) :
    (add_shape (packed tag qs truncated) (tag q.shape) q.left.toUInt64 q.right.toUInt64 lim).2 =
      if lim.max_qualifiers.toNat ≤ qs.length then packed tag qs true
      else packed tag (qs ++ [q]) truncated := by
  have same : (lim.max_qualifiers ≤ qs.length.toUInt64) ↔
      lim.max_qualifiers.toNat ≤ qs.length := by
    rw [UInt64.le_iff_toNat_le]
    simp [Nat.mod_eq_of_lt fits]
  simp [add_shape, packed, Id.run, pure, same]
  split <;> simp

theorem collect_prefix (tag : QualifierInference.QualShape → UInt64)
    (lim : Limits) (qs : List Candidate) :
    collect tag lim qs = packed tag (qs.take lim.max_qualifiers.toNat)
      (decide (lim.max_qualifiers.toNat < qs.length)) := by
  rw [← List.reverse_reverse qs]
  generalize qs.reverse = rev
  induction rev with
  | nil => simp [collect, candidates, packed]
  | cons q rest ih =>
    rw [List.reverse_cons]
    generalize rest.reverse = qs at ih ⊢
    have step : collect tag lim (qs ++ [q]) =
        (add_shape (collect tag lim qs) (tag q.shape) q.left.toUInt64 q.right.toUInt64 lim).2 := by
      simp [collect]
    rw [step, ih, push _ _ _ _ _ (by
      rw [List.length_take]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) lim.max_qualifiers.toNat_lt_size)]
    by_cases cap : lim.max_qualifiers.toNat ≤ qs.length
    · rw [List.take_append_of_le_length cap]
      simp [List.length_take, Nat.min_eq_left cap, Nat.lt_succ_of_le cap]
    · have room : (qs ++ [q]).length ≤ lim.max_qualifiers.toNat := by simp; omega
      rw [List.take_of_length_le room, List.take_of_length_le (Nat.le_of_not_ge cap)]
      have enough : qs.length + 1 ≤ lim.max_qualifiers.toNat := by omega
      simp [cap, Nat.not_lt.mpr enough, Nat.not_lt.mpr (Nat.le_of_not_ge cap)]

theorem count (tag : QualifierInference.QualShape → UInt64)
    (lim : Limits) (qs : List Candidate) :
    (candidate_count (collect tag lim qs)).toNat = min lim.max_qualifiers.toNat qs.length := by
  have fit := Nat.lt_of_le_of_lt (Nat.min_le_left lim.max_qualifiers.toNat qs.length)
    lim.max_qualifiers.toNat_lt_size
  simp [candidate_count, collect_prefix, packed, Id.run, pure, Nat.mod_eq_of_lt fit]

/-- The candidates actually stored by the checker. The scan consumes
only the corresponding prefix of the supplied queries. -/
def infer (tag : QualifierInference.QualShape → UInt64)
    (oracle : Option (List Candidate) → Candidate → Verdict)
    (lim : Limits) (qs : List Candidate) : Inference :=
  drive oracle (qs.take lim.max_qualifiers.toNat) (collect tag lim qs) lim

theorem admitted_list {S : Type} (L : Loop S Candidate)
    (tag : QualifierInference.QualShape → UInt64)
    (oracle : Option (List Candidate) → Candidate → Verdict)
    (sound : ∀ phase q, oracle phase q = .valid → Valid L phase q)
    (lim : Limits) (qs : List Candidate)
    (admit : admits (conclude (infer tag oracle lim qs)) = true) :
    let kept := aliveCandidates qs (decode (infer tag oracle lim qs)).alive
    qs.length ≤ lim.max_qualifiers.toNat ∧ kept.Sublist qs ∧
      InductiveFamily L kept ∧ ∀ s, Reaches L s → Models L kept s := by
  let prefixQs := qs.take lim.max_qualifiers.toNat
  let c := collect tag lim qs
  have size : prefixQs.length = c.shape.size := by
    simp [prefixQs, c, collect_prefix, packed]
  have fits : c.shape.size < UInt64.size := by
    rw [← size, List.length_take]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) lim.max_qualifiers.toNat_lt_size
  have complete : qs.length ≤ lim.max_qualifiers.toNat := by
    apply Nat.le_of_not_gt
    intro over
    have cut : c.truncated = true := by
      simp [c, collect_prefix, packed, over]
    have go := (admission oracle prefixQs c lim size fits).mp admit
    exact QualifierInference.truncated_gives_up oracle ⟨prefixQs, c.truncated⟩ prefixQs
      (bounds lim) cut go
  have valid := invariant L oracle sound prefixQs c lim size fits admit
  dsimp only [infer]
  refine ⟨complete, QualifierInference.aliveCandidates_sublist _ _, ?_⟩
  simpa only [prefixQs, List.take_of_length_le complete] using valid

/-- At a reachable loop state all surviving checks in the extended
circuit hold together. The supplied solver must justify each positive
answer. No exactness premise is needed. -/
theorem reached_circuit {w : Nat}
    (L : Loop (QualifierInference.ScalarState w) Candidate)
    (meaning : ∀ q s, L.holds q s ↔ QualifierInference.evalCandidate s q)
    (tag : QualifierInference.QualShape → UInt64)
    (oracle : Option (List Candidate) → Candidate → Verdict)
    (sound : ∀ phase q, oracle phase q = .valid → Valid L phase q)
    (lim : Limits) (qs : List Candidate)
    (admit : admits (conclude (infer tag oracle lim qs)) = true)
    (s : QualifierInference.ScalarState w) (seen : Reaches L s)
    (g : CircuitTranslation.AIG) (wf : CircuitTranslation.WellFormed g) (input : 1 ≤ g.inputs)
    (words : Nat → List Nat) (flags : Nat → Nat) (env : Nat → Bool)
    (assigned : ∀ q ∈ qs, QualifierInference.Inputs g env words flags s q) :
    let kept := aliveCandidates qs (decode (infer tag oracle lim qs)).alive
    ∃ out ls, QualifierInference.instantiateFamily words flags kept g = some (out, ls) ∧
      CircuitTranslation.Extends g out ∧ CircuitTranslation.WellFormed out ∧
      CircuitTranslation.ValidWord out ls ∧ ls.length = kept.length ∧
      ls.all (CircuitTranslation.evalLit out env) = true := by
  obtain ⟨_, sub, _, models⟩ := admitted_list L tag oracle sound lim qs admit
  obtain ⟨out, ls, built, ext, formed, ok, len, _, all⟩ :=
    QualifierInference.family wf input words flags env s _
      (fun q h => assigned q (sub.subset h))
  exact ⟨out, ls, built, ext, formed, ok, len, all.mpr fun q h => (meaning q s).mp (models s seen q h)⟩

end Sundance

end Vesper.DecisionCorrespondence
