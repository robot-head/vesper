import QualifierRetireExtract
open Vesper
namespace QualifierRetire
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def live (inf : Inference) (i : UInt64) : Bool :=
  inf.alive[i.toNat]? == some 1

def proved (ctx : Context) (i : UInt64) : Bool :=
  ctx.answers[i.toNat]? == some (some 0)

def cleared (inf : Inference) (i : UInt64) : Inference :=
  {inf with alive := inf.alive.setIfInBounds i.toNat 0, changed := true}

def sweep (ctx : Context) (i count : UInt64) (inf : Inference) : Nat → UInt64 × Inference
  | 0 => (count,inf)
  | n+1 =>
    if live inf i && !proved ctx i then sweep ctx (i+1) (count+1) (cleared inf i) n
    else sweep ctx (i+1) count inf n

theorem live_exact (inf : Inference) (i : UInt64) : is_alive inf i = live inf i := by
  unfold is_alive live
  cases h : inf.alive[i.toNat]? <;> simp [h,Vesper.«Option::unwrap_or»]

theorem retire_exact (inf : Inference) (i : UInt64) :
    retire inf i = ((), if live inf i then cleared inf i else inf) := by
  unfold retire live
  cases h : inf.alive[i.toNat]? <;>
    simp [h,Vesper.«Option::unwrap_or»,cleared]
  split <;> rfl

theorem instantiate_exact (ctx : Context) (c : Candidates) (i : UInt64) (vars : TermList) :
    instantiate ctx c i vars = ((ctx.answers[i.toNat]?.getD none).map Term.mk,ctx) := by
  unfold instantiate
  cases h : ctx.answers[i.toNat]? with
  | none => simp [h]
  | some answer =>
    cases answer <;> simp [h] <;> rfl

theorem check_exact (ctx : Context) (fs : Functions) (reach : UInt64) (q : Term) (lim : Limits) :
    check_under ctx fs reach q lim = (⟨q.verdict,none⟩,ctx) := by rfl

theorem admits_exact (outcome : Outcome) : admits outcome = (outcome.verdict == 0) := by rfl

theorem sweep_exact (n extra : Nat) (ctx : Context) (fs : Functions) (c : Candidates)
    (vars : TermList) (lim : Limits) (reach i bound count : UInt64) (inf : Inference)
    (hRange : i.toNat+n = bound.toNat) :
    Vesper.«$block_retire_unproved_under_1$fuel» (m:=Option) (extra+3+12*n)
      i bound count c ctx fs inf lim reach vars =
      some ((sweep ctx i count inf n).1,(sweep ctx i count inf n).2,ctx) := by
  induction n generalizing extra i count inf with
  | zero =>
    have hlt : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [Vesper.«$block_retire_unproved_under_1$fuel»,Vesper.«$block_retire_unproved_under_3$fuel»,hlt,sweep]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb := bound.toNat_lt
    have hn : (i+1).toNat+n = bound.toNat := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat+1 < 2^64)]
      omega
    rw [show extra+3+12*(n+1) = (extra+3+12*n)+12 by omega]
    rw [Vesper.«$block_retire_unproved_under_1$fuel»]
    simp only [hlt,decide_true,ite_true,Vesper.«$block_retire_unproved_under_2$fuel»,live_exact,sweep]
    cases hL : live inf i
    · simp only [hL,Bool.not_false,Bool.false_and,Bool.false_eq_true,ite_true,ite_false,
        Vesper.«$block_retire_unproved_under_4$fuel»,Vesper.«$block_retire_unproved_under_14$fuel»,Vesper.«$block_retire_unproved_under_15$fuel»]
      rw [show extra+3+12*n+7 = (extra+7)+3+12*n by omega]
      exact ih _ _ _ _ hn
    · simp only [hL,Bool.not_true,Bool.true_and,Bool.false_eq_true,ite_false,
        Vesper.«$block_retire_unproved_under_5$fuel»,Vesper.«$block_retire_unproved_under_6$fuel»,instantiate_exact]
      cases hA : ctx.answers[i.toNat]? with
      | none =>
        simp only [hA,proved,Option.getD,Option.map,Vesper.«$block_retire_unproved_under_10$fuel»,Vesper.«$block_retire_unproved_under_8$fuel»,Vesper.«$block_retire_unproved_under_11$fuel»,Vesper.«$block_retire_unproved_under_13$fuel»,Vesper.«$block_retire_unproved_under_14$fuel»,Vesper.«$block_retire_unproved_under_15$fuel»,
          Bool.not_false,ite_true,retire_exact,hL]
        simp only [show (none == some (some (0:UInt64))) = false by decide,Bool.not_false,ite_true]
        rw [show extra+3+12*n+2 = (extra+2)+3+12*n by omega]
        exact ih _ _ _ _ hn
      | some answer =>
        cases answer with
        | none =>
          simp only [hA,proved,Option.getD,Option.map,Vesper.«$block_retire_unproved_under_10$fuel»,Vesper.«$block_retire_unproved_under_8$fuel»,Vesper.«$block_retire_unproved_under_11$fuel»,Vesper.«$block_retire_unproved_under_13$fuel»,Vesper.«$block_retire_unproved_under_14$fuel»,Vesper.«$block_retire_unproved_under_15$fuel»,
            Bool.not_false,ite_true,retire_exact,hL]
          simp only [show (some none == some (some (0:UInt64))) = false by decide,Bool.not_false,ite_true]
          rw [show extra+3+12*n+2 = (extra+2)+3+12*n by omega]
          exact ih _ _ _ _ hn
        | some verdict =>
          cases hV : (verdict == 0) <;>
            simp only [hA,proved,Option.getD,Option.map,Vesper.«$block_retire_unproved_under_9$fuel»,Vesper.«$block_retire_unproved_under_8$fuel»,Vesper.«$block_retire_unproved_under_11$fuel»,Vesper.«$block_retire_unproved_under_12$fuel»,Vesper.«$block_retire_unproved_under_13$fuel»,Vesper.«$block_retire_unproved_under_14$fuel»,Vesper.«$block_retire_unproved_under_15$fuel»,
              check_exact,admits_exact,Term.verdict,hV, Bool.not_false,Bool.not_true,Bool.false_eq_true,
              ite_true,ite_false,retire_exact,hL]
          all_goals simp only [show (some (some verdict) == some (some (0:UInt64))) = (verdict == 0) by rfl,hV,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
          all_goals rw [show extra+3+12*n+2 = (extra+2)+3+12*n by omega]
          all_goals exact ih _ _ _ _ hn

theorem entry_exact (extra : Nat) (ctx : Context) (fs : Functions) (c : Candidates)
    (vars : TermList) (lim : Limits) (reach : UInt64) (inf : Inference)
    (hSize : c.shape.size < 2^64) :
    Vesper.«retire_unproved_under$fuel» (m:=Option) (extra+5+12*c.shape.size)
      inf ctx reach fs c vars lim =
      some ((sweep ctx 0 0 inf c.shape.size).1,(sweep ctx 0 0 inf c.shape.size).2,ctx) := by
  rw [show extra+5+12*c.shape.size = (extra+3+12*c.shape.size)+2 by omega]
  rw [Vesper.«retire_unproved_under$fuel»,Vesper.«$block_retire_unproved_under_0$fuel»]
  apply sweep_exact
  simp [Nat.toUInt64,Nat.mod_eq_of_lt hSize]

def rejectedAt (ctx : Context) (inf : Inference) (j : Nat) : Bool :=
  (inf.alive[j]? == some 1) && !(ctx.answers[j]? == some (some 0))

theorem cleared_others (inf : Inference) (i : UInt64) (j : Nat)
    (h : j ≠ i.toNat) : (cleared inf i).alive[j]? = inf.alive[j]? := by
  simp [cleared,Array.getElem?_setIfInBounds,Ne.symm h]

theorem cleared_here (inf : Inference) (i : UInt64) (hLive : live inf i=true) :
    (cleared inf i).alive[i.toNat]? = some 0 := by
  have hb : i.toNat < inf.alive.size := by
    have hEq : inf.alive[i.toNat]? = some 1 := by simpa [live] using hLive
    exact (Array.getElem?_eq_some_iff.mp hEq).1
  simp [cleared,Array.getElem?_setIfInBounds,hb]

theorem sweep_row (n : Nat) (ctx : Context) (i count : UInt64) (inf : Inference) (j : Nat)
    (hBound : i.toNat+n < 2^64) :
    (sweep ctx i count inf n).2.alive[j]? =
      if i.toNat ≤ j ∧ j < i.toNat+n ∧ rejectedAt ctx inf j = true then some 0 else inf.alive[j]? := by
  induction n generalizing i count inf with
  | zero => simp [sweep]; omega
  | succ n ih =>
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    have hn : (i+1).toNat+n < 2^64 := by omega
    rw [sweep]
    by_cases hR : (rejectedAt ctx inf i.toNat) = true
    · have hR' : (live inf i && !proved ctx i) = true := hR
      rw [ite_eq_left hR',ih _ _ _ hn,hi]
      by_cases he : j=i.toNat
      · subst j
        have hLive : live inf i = true := by cases h : live inf i <;> simp [h] at hR' ⊢
        rw [cleared_here _ _ hLive]
        simp [hR]
      · have hc := cleared_others inf i j he
        have hr : rejectedAt ctx (cleared inf i) j = rejectedAt ctx inf j := by simp [rejectedAt,hc]
        rw [hc,hr]
        have hEq : i.toNat+1 ≤ j ∧ j < i.toNat+1+n ↔ i.toNat ≤ j ∧ j < i.toNat+(n+1) := by omega
        simp [hEq,← and_assoc]
    · have hR' : ¬(live inf i && !proved ctx i) = true := hR
      rw [ite_eq_right hR',ih _ _ _ hn,hi]
      by_cases he : j=i.toNat
      · subst j; simp [hR]
      · have hEq : i.toNat+1 ≤ j ∧ j < i.toNat+1+n ↔ i.toNat ≤ j ∧ j < i.toNat+(n+1) := by omega
        simp [hEq,← and_assoc]

theorem sweep_fields (n : Nat) (ctx : Context) (i count : UInt64) (inf : Inference) :
    let q := (sweep ctx i count inf n).2
    q.alive.size = inf.alive.size ∧ q.rounds = inf.rounds ∧ q.status = inf.status ∧ q.why = inf.why := by
  induction n generalizing i count inf with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep]
    split
    · simpa [cleared,Array.size_setIfInBounds] using ih (i+1) (count+1) (cleared inf i)
    · exact ih (i+1) count inf

def countRejected (ctx : Context) (inf : Inference) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if rejectedAt ctx inf i then 1 else 0) + countRejected ctx inf (i+1) n

theorem count_congr (n : Nat) (ctx : Context) (a b : Inference) (i : Nat)
    (h : ∀ j, i ≤ j → j < i+n → rejectedAt ctx a j = rejectedAt ctx b j) :
    countRejected ctx a i n = countRejected ctx b i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [countRejected,countRejected,h i (by omega) (by omega),ih (i+1) (by
      intro j hj hb; exact h j (by omega) (by omega))]

theorem count_cleared_suffix (n : Nat) (ctx : Context) (inf : Inference) (i : UInt64) :
    countRejected ctx (cleared inf i) (i.toNat+1) n =
      countRejected ctx inf (i.toNat+1) n := by
  apply count_congr
  intro j hj _
  simp [rejectedAt,cleared_others inf i j (by omega)]

theorem sweep_count (n : Nat) (ctx : Context) (i count : UInt64) (inf : Inference)
    (hBound : i.toNat+n < 2^64) (hCount : count.toNat+n < 2^64) :
    (sweep ctx i count inf n).1.toNat = count.toNat + countRejected ctx inf i.toNat n := by
  induction n generalizing i count inf with
  | zero => simp [sweep,countRejected]
  | succ n ih =>
    have hi : (i+1).toNat=i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    have hc : (count+1).toNat=count.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [sweep,countRejected]
    by_cases hR : rejectedAt ctx inf i.toNat = true
    · have hR' : (live inf i && !proved ctx i) = true := hR
      rw [ite_eq_left hR',ih _ _ _ (by omega) (by omega),hi,hc,count_cleared_suffix]
      simp [hR]
      omega
    · have hR' : ¬(live inf i && !proved ctx i) = true := hR
      rw [ite_eq_right hR',ih _ _ _ (by omega) (by omega),hi]
      simp [hR]

theorem sweep_changed (n : Nat) (ctx : Context) (i count : UInt64) (inf : Inference)
    (hBound : i.toNat+n < 2^64) :
    (sweep ctx i count inf n).2.changed = (inf.changed || decide (0 < countRejected ctx inf i.toNat n)) := by
  induction n generalizing i count inf with
  | zero => simp [sweep,countRejected]
  | succ n ih =>
    have hi : (i+1).toNat=i.toNat+1 := by
      rw [UInt64.toNat_add]
      simp only [show (1:UInt64).toNat=1 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [sweep,countRejected]
    by_cases hR : rejectedAt ctx inf i.toNat = true
    · have hR' : (live inf i && !proved ctx i) = true := hR
      rw [ite_eq_left hR',ih _ _ _ (by omega)]
      simp [hR,cleared]
      right; omega
    · have hR' : ¬(live inf i && !proved ctx i) = true := hR
      rw [ite_eq_right hR',ih _ _ _ (by omega),hi]
      simp [hR]

theorem entry_observation (extra : Nat) (ctx : Context) (fs : Functions) (c : Candidates)
    (vars : TermList) (lim : Limits) (reach : UInt64) (inf : Inference)
    (hSize : c.shape.size < 2^64) :
    ∃ out : Inference,
      Vesper.«retire_unproved_under$fuel» (m:=Option) (extra+5+12*c.shape.size)
        inf ctx reach fs c vars lim =
        some (UInt64.ofNat (countRejected ctx inf 0 c.shape.size),out,ctx) ∧
      (∀ j, out.alive[j]? = if j<c.shape.size ∧ rejectedAt ctx inf j = true then some 0 else inf.alive[j]?) ∧
      out.alive.size=inf.alive.size ∧ out.rounds=inf.rounds ∧ out.status=inf.status ∧ out.why=inf.why ∧
      out.changed=(inf.changed || decide (0<countRejected ctx inf 0 c.shape.size)) := by
  let r := sweep ctx 0 0 inf c.shape.size
  have hb : (0:UInt64).toNat+c.shape.size < 2^64 := by simpa using hSize
  have hcount := sweep_count c.shape.size ctx 0 0 inf hb hb
  have hn : r.1.toNat = countRejected ctx inf 0 c.shape.size := by simpa [r] using hcount
  have hword : r.1 = UInt64.ofNat (countRejected ctx inf 0 c.shape.size) := by
    calc
      r.1 = UInt64.ofNat r.1.toNat := UInt64.ofNat_toNat.symm
      _ = _ := congrArg UInt64.ofNat hn
  refine ⟨r.2,?_,?_,?_⟩
  · rw [entry_exact _ _ _ _ _ _ _ _ hSize]
    exact congrArg (fun w => some (w,r.2,ctx)) hword
  · intro j
    simpa [r] using sweep_row c.shape.size ctx 0 0 inf j hb
  · obtain ⟨ha,hr,hs,hw⟩ := sweep_fields c.shape.size ctx 0 0 inf
    exact ⟨ha,hr,hs,hw,by simpa [r] using sweep_changed c.shape.size ctx 0 0 inf hb⟩

#print axioms live_exact
#print axioms retire_exact
#print axioms instantiate_exact
#print axioms check_exact
#print axioms admits_exact
#print axioms sweep_exact
#print axioms entry_exact
#print axioms cleared_others
#print axioms cleared_here
#print axioms sweep_row
#print axioms sweep_fields
#print axioms count_congr
#print axioms count_cleared_suffix
#print axioms sweep_count
#print axioms sweep_changed
#print axioms entry_observation
end QualifierRetire

open Vesper
namespace QualifierRetireControls

def fs : Functions := ⟨#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],false⟩
def vars : TermList := ⟨#[],#[],#[],#[],#[]⟩
def limits : Limits := ⟨100,100,100,100,100⟩
def candidates (n : Nat) : Candidates := ⟨Array.replicate n 0,Array.replicate n 0,Array.replicate n 0,false⟩
def whyFlag (i : Inference) : Bool := match i.why with | some .RoundLimit => true | _ => false
def run (initial : Array UInt64) (answers : Array (Option UInt64)) (n : Nat) (changed : Bool) :
    Option (UInt64 × Array UInt64 × Bool × UInt64 × UInt64 × Bool) :=
  (Vesper.«retire_unproved_under$fuel» (m:=Option) 200
    ⟨initial,3,changed,2,some .RoundLimit⟩ ⟨answers⟩ 0 fs (candidates n) vars limits).map
    (fun r => (r.1,#[r.2.1.alive[0]?.getD 99,r.2.1.alive[1]?.getD 99,r.2.1.alive[2]?.getD 99,
      r.2.1.alive[3]?.getD 99,r.2.1.alive[4]?.getD 99],r.2.1.changed,r.2.1.rounds,r.2.1.status,whyFlag r.2.1))

def mixed := run #[1,1,0,1,1] #[some 0,some 2,some 1,none,some 1] 5 false
theorem mixed_sweep : mixed = some (3,#[1,0,0,0,0],true,3,2,true) := by decide
theorem all_valid : run #[1,1,1,1,1] #[some 0,some 0,some 0,some 0,some 0] 5 false =
  some (0,#[1,1,1,1,1],false,3,2,true) := by decide
theorem already_dead : run #[0,0,0,0,0] #[some 1,some 2,none,none,some 1] 5 false =
  some (0,#[0,0,0,0,0],false,3,2,true) := by decide
theorem prior_change : run #[0,0,0,0,0] #[] 5 true =
  some (0,#[0,0,0,0,0],true,3,2,true) := by decide
theorem missing_answers : run #[1,1,1,1,1] #[] 5 false =
  some (5,#[0,0,0,0,0],true,3,2,true) := by decide
theorem short_sweep : run #[1,1,1,1,1] #[] 2 false =
  some (2,#[0,0,1,1,1],true,3,2,true) := by decide
theorem empty_sweep : run #[1,1,1,1,1] #[] 0 false =
  some (0,#[1,1,1,1,1],false,3,2,true) := by decide
#print axioms mixed_sweep
#print axioms all_valid
#print axioms already_dead
#print axioms prior_change
#print axioms missing_answers
#print axioms short_sweep
#print axioms empty_sweep
end QualifierRetireControls

