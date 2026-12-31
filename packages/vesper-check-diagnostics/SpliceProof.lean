import SpliceExtract

namespace Vesper.SpliceProof

set_option linter.unusedSimpArgs false

def spliceStepFuel : Nat := 9
def spliceFinishFuel : Nat := 2
def rejectFuel : Nat := 8
def newLine : UInt8 := 10

theorem add_exact (p : Plan) (start stop : UInt64) (text : Array UInt8) :
    (add_edit p start stop text).2 =
      {p with blob := p.blob ++ text, edits :=
        p.edits.push ⟨start,stop,p.blob.size.toUInt64,(p.blob ++ text).size.toUInt64⟩} := rfl

theorem word_eq (n : Nat) (h : n < 2^64) : n.toUInt64.toNat = n := Nat.mod_eq_of_lt h
theorem word_step (i : Nat) (h : i+1 < 2^64) :
    i.toUInt64 + 1 = (i+1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, word_eq i (by omega), word_eq (i+1) h]
  change (i+1) % (2^64) = i+1
  exact Nat.mod_eq_of_lt h

def splicePart (src o : Array UInt8) (p : Plan) (cursor : UInt64) (r : Edit) :=
  o ++ src.extract cursor.toNat r.start.toNat ++ p.blob.extract r.from.toNat r.to.toNat

def finishBytes (src o : Array UInt8) (p : Plan) (cursor : UInt64) :=
  (o ++ src.extract cursor.toNat src.size.toUInt64.toNat).push newLine ++ p.tail

theorem splice_step (f : Nat) (p : Plan) (src o : Array UInt8) (cursor i n : UInt64)
    (r : Edit) (more : i < n) (row : p.edits[i.toNat]? = some r)
    (forward : cursor ≤ r.start) (ordered : r.start ≤ r.end) :
    «$block_apply_23$fuel» (m := Option) (f+spliceStepFuel) i n o cursor p src =
      «$block_apply_23$fuel» (m := Option) f (i+1) n (splicePart src o p cursor r) r.end p src := by
  have h1 : ¬r.start < cursor := by exact UInt64.not_lt.mpr forward
  have h2 : ¬r.end < r.start := by exact UInt64.not_lt.mpr ordered
  unfold spliceStepFuel
  rw [«$block_apply_23$fuel»]
  simp only [decide_eq_true_eq,more,↓reduceIte,«$block_apply_24$fuel»,row,
    «$block_apply_27$fuel»,«$block_apply_26$fuel»,h1,«$block_apply_31$fuel»,h2,
    «$block_apply_32$fuel»,«$block_apply_34$fuel»,«$block_apply_35$fuel»,«$block_apply_37$fuel»]
  rfl

theorem splice_reject (f : Nat) (p : Plan) (src o : Array UInt8) (cursor i n : UInt64)
    (r : Edit) (more : i < n) (row : p.edits[i.toNat]? = some r)
    (bad : r.start < cursor ∨ r.end < r.start) :
    «$block_apply_23$fuel» (m := Option) (f+rejectFuel) i n o cursor p src =
      some (.none,p) := by
  unfold rejectFuel
  rw [«$block_apply_23$fuel»]
  by_cases h : r.start < cursor
  · simp [more,row,h,«$block_apply_24$fuel»,«$block_apply_27$fuel»,«$block_apply_26$fuel»,
      «$block_apply_30$fuel»,«$block_apply_32$fuel»]
  · have other := bad.resolve_left h
    simp [more,row,h,other,«$block_apply_24$fuel»,«$block_apply_27$fuel»,«$block_apply_26$fuel»,
      «$block_apply_31$fuel»,«$block_apply_32$fuel»]

theorem splice_missing (f : Nat) (p : Plan) (src o : Array UInt8) (cursor i n : UInt64)
    (more : i < n) (row : p.edits[i.toNat]? = .none) :
    «$block_apply_23$fuel» (m := Option) (f+rejectFuel) i n o cursor p src = some (.none,p) := by
  unfold rejectFuel
  rw [«$block_apply_23$fuel»]
  simp [more,row,«$block_apply_24$fuel»]

theorem splice_done (f : Nat) (p : Plan) (src o : Array UInt8) (cursor n : UInt64) :
    «$block_apply_23$fuel» (m := Option) (f+spliceFinishFuel) n n o cursor p src =
      (fun result => (result,p)) <$> «String::from_utf8$fuel» (m := Option) f (finishBytes src o p cursor) := by
  unfold spliceFinishFuel
  rw [«$block_apply_23$fuel»]
  simp [finishBytes,newLine]
  generalize «String::from_utf8$fuel» (m := Option) f (o ++ ((src.extract cursor.toNat (src.size % (2^64))).push 10 ++ p.tail)) = result
  cases result <;> rfl

def Splice (src : Array UInt8) (p : Plan) : Nat → Nat → Array UInt8 → UInt64 → Option (Array UInt8 × UInt64)
  | 0, _, o, cursor => some (o,cursor)
  | k+1, i, o, cursor => do
    let r ← p.edits[i]?
    if r.start < cursor ∨ r.end < r.start then .none
    else Splice src p k (i+1) (splicePart src o p cursor r) r.end

def spliceBudget (k : Nat) := rejectFuel + spliceStepFuel*k

theorem splice_run (src : Array UInt8) (p : Plan) (o : Array UInt8) (cursor n : UInt64) (k i f : Nat)
    (fits : i+k = n.toNat) :
    «$block_apply_23$fuel» (m := Option) (f+spliceBudget k) i.toUInt64 n o cursor p src =
      match Splice src p k i o cursor with
      | .none => some (.none,p)
      | some (bytes,at') => (fun result => (result,p)) <$>
          «String::from_utf8$fuel» (m := Option) (f+rejectFuel-spliceFinishFuel) (finishBytes src bytes p at') := by
  induction k generalizing i o cursor with
  | zero =>
    have eq : i.toUInt64 = n := by simpa using congrArg Nat.toUInt64 (show i = n.toNat by omega)
    rw [eq]
    simp only [Splice, spliceBudget, Nat.mul_zero, Nat.add_zero]
    have fuelEq : f+rejectFuel = (f+rejectFuel-spliceFinishFuel)+spliceFinishFuel := by
      simp [rejectFuel,spliceFinishFuel]
    rw [fuelEq]
    exact splice_done _ _ _ _ _ _
  | succ k ih =>
    have bound := n.toNat_lt
    have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
    simp only [Splice]
    cases row : p.edits[i]? with
    | none =>
      try simp only [row, Option.bind_none]
      rw [show f+spliceBudget (k+1) = (f+spliceStepFuel*(k+1))+rejectFuel by simp only [spliceBudget]; omega]
      apply splice_missing _ _ _ _ _ _ _ more
      rw [word_eq i (by omega)]; exact row
    | some r =>
      try simp only [row, Option.bind_some]
      by_cases bad : r.start < cursor ∨ r.end < r.start
      · simp [Bind.bind, Option.bind, bad]
        rw [show f+spliceBudget (k+1) = (f+spliceStepFuel*(k+1))+rejectFuel by simp only [spliceBudget]; omega]
        apply splice_reject _ _ _ _ _ _ _ r more _ bad
        rw [word_eq i (by omega)]; exact row
      · simp [Bind.bind, Option.bind, bad]
        have h1 : cursor ≤ r.start := UInt64.not_lt.mp (fun h => bad (Or.inl h))
        have h2 : r.start ≤ r.end := UInt64.not_lt.mp (fun h => bad (Or.inr h))
        rw [show f+spliceBudget (k+1) = (f+spliceBudget k)+spliceStepFuel by simp [spliceBudget,Nat.mul_succ,Nat.add_assoc],
          splice_step _ _ _ _ _ _ _ r more (by rw [word_eq i (by omega)]; exact row) h1 h2,
          word_step i (by omega)]
        exact ih (splicePart src o p cursor r) r.end (i+1) (by omega)

theorem splice_from_start (src : Array UInt8) (p : Plan) (result : Array UInt8) (f : Nat)
    (fits : p.edits.size < 2^64) :
    «$block_apply_3$fuel» (m := Option) (f+spliceBudget p.edits.size+1) p result src =
      match Splice src p p.edits.size 0 #[] 0 with
      | .none => some (.none,p)
      | some (bytes,at') => (fun value => (value,p)) <$>
          «String::from_utf8$fuel» (m := Option) (f+rejectFuel-spliceFinishFuel) (finishBytes src bytes p at') := by
  simp only [«$block_apply_3$fuel»]
  change «$block_apply_23$fuel» (m := Option) _ (Nat.toUInt64 0) _ #[] 0 _ _ = _
  exact splice_run src p #[] 0 p.edits.size.toUInt64 p.edits.size 0 f (by rw [word_eq _ fits]; omega)


def swapRows (p : Plan) (j : Nat) (a b : Edit) : Plan :=
  {p with edits := (p.edits.setIfInBounds (j-1) b).setIfInBounds j a}

def sortSwapFuel : Nat := 9
def sortBreakFuel : Nat := 9
def sortZeroFuel : Nat := 4
def sortEnterFuel : Nat := 2
def sortExitFuel : Nat := 1

theorem word_back (j : Nat) (positive : 0 < j) (fits : j < 2^64) :
    j.toUInt64 - 1 = (j-1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub,word_eq j fits,word_eq (j-1) (by omega)]
  change ((2^64-1)+j) % (2^64) = j-1
  have eq : (2^64-1)+j = 2^64+(j-1) := by omega
  rw [eq,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem sort_swap (f : Nat) (p : Plan) (src result : Array UInt8) (i n j : UInt64)
    (a b : Edit) (positive : 0 < j)
    (old : p.edits[(j-1).toNat]? = some a) (new : p.edits[j.toNat]? = some b)
    (order : ¬ a.start ≤ b.start) :
    «$block_apply_4$fuel» (m := Option) (f+sortSwapFuel) i n j p result src =
      «$block_apply_4$fuel» (m := Option) f i n (j-1)
        {p with edits := (p.edits.setIfInBounds (j-1).toNat b).setIfInBounds j.toNat a} result src := by
  unfold sortSwapFuel
  rw [«$block_apply_4$fuel»]
  simp only [decide_eq_true_eq,positive,↓reduceIte,«$block_apply_6$fuel»,old,
    «$block_apply_10$fuel»,«$block_apply_9$fuel»,new,«$block_apply_14$fuel»,«$block_apply_13$fuel»,
    order,«$block_apply_18$fuel»,«$block_apply_19$fuel»,«$block_apply_8$fuel»]

theorem sort_break (f : Nat) (p : Plan) (src result : Array UInt8) (i n j : UInt64)
    (a b : Edit) (positive : 0 < j)
    (old : p.edits[(j-1).toNat]? = some a) (new : p.edits[j.toNat]? = some b)
    (order : a.start ≤ b.start) :
    «$block_apply_4$fuel» (m := Option) (f+sortBreakFuel) i n j p result src =
      «$block_apply_1$fuel» (m := Option) f (i+1) n p result src := by
  unfold sortBreakFuel
  rw [«$block_apply_4$fuel»]
  simp only [decide_eq_true_eq,positive,↓reduceIte,«$block_apply_6$fuel»,old,
    «$block_apply_10$fuel»,«$block_apply_9$fuel»,new,«$block_apply_14$fuel»,«$block_apply_13$fuel»,
    order,«$block_apply_17$fuel»,«$block_apply_5$fuel»,«$block_apply_22$fuel»]

theorem sort_zero (f : Nat) (p : Plan) (src result : Array UInt8) (i n : UInt64) :
    «$block_apply_4$fuel» (m := Option) (f+sortZeroFuel) i n 0 p result src =
      «$block_apply_1$fuel» (m := Option) f (i+1) n p result src := by
  unfold sortZeroFuel
  rw [«$block_apply_4$fuel»]
  simp [«$block_apply_7$fuel»,«$block_apply_5$fuel»,«$block_apply_22$fuel»]

theorem sort_enter (f : Nat) (p : Plan) (src result : Array UInt8) (i n : UInt64) (more : i < n) :
    «$block_apply_1$fuel» (m := Option) (f+sortEnterFuel) i n p result src =
      «$block_apply_4$fuel» (m := Option) f i n i p result src := by
  unfold sortEnterFuel
  rw [«$block_apply_1$fuel»]
  simp [more,«$block_apply_2$fuel»]

theorem sort_exit (f : Nat) (p : Plan) (src result : Array UInt8) (i n : UInt64) (finished : ¬ i < n) :
    «$block_apply_1$fuel» (m := Option) (f+sortExitFuel) i n p result src =
      «$block_apply_3$fuel» (m := Option) f p result src := by
  unfold sortExitFuel
  rw [«$block_apply_1$fuel»]
  simp [finished]

def Insert : Nat → Plan → Option (Nat × Plan)
  | 0,p => some (sortZeroFuel,p)
  | j+1,p => do
    let a ← p.edits[j]?
    let b ← p.edits[j+1]?
    if a.start ≤ b.start then some (sortBreakFuel,p)
    else
      let (cost,q) ← Insert j (swapRows p (j+1) a b)
      some (cost+sortSwapFuel,q)

theorem swap_size (p : Plan) (j : Nat) (a b : Edit) :
    (swapRows p j a b).edits.size = p.edits.size := by simp [swapRows]

theorem insert_total (p : Plan) (j : Nat) (within : j < p.edits.size) :
    ∃ cost q, Insert j p = some (cost,q) ∧ q.edits.size = p.edits.size := by
  induction j generalizing p with
  | zero => exact ⟨sortZeroFuel,p,rfl,rfl⟩
  | succ j ih =>
    have left : j < p.edits.size := by omega
    let a := p.edits[j]
    let b := p.edits[j+1]
    by_cases order : a.start ≤ b.start
    · exact ⟨sortBreakFuel,p,by simp [Insert,left,within,a,b,order],rfl⟩
    · let swapped := swapRows p (j+1) a b
      have size := swap_size p (j+1) a b
      obtain ⟨cost,q,ih',qsize⟩ := ih swapped (by dsimp [swapped]; rw [size]; omega)
      refine ⟨cost+sortSwapFuel,q,?_,qsize.trans size⟩
      simp [Insert,left,within,a,b,order,swapped,ih']

theorem insert_run (p q : Plan) (j f cost : Nat) (src result : Array UInt8) (i n : UInt64)
    (fits : j < 2^64) (plan : Insert j p = some (cost,q)) :
    «$block_apply_4$fuel» (m := Option) (f+cost) i n j.toUInt64 p result src =
      «$block_apply_1$fuel» (m := Option) f (i+1) n q result src := by
  induction j generalizing p q cost with
  | zero =>
    simp [Insert] at plan
    rcases plan with ⟨rfl,rfl⟩
    exact sort_zero f p src result i n
  | succ j ih =>
    simp only [Insert] at plan
    cases old : p.edits[j]? with
    | none => simp [old] at plan
    | some a =>
      cases new : p.edits[j+1]? with
      | none => simp [old,new] at plan
      | some b =>
        have positive : 0 < (j+1).toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq _ fits]; change 0 < j+1; omega)
        have prev : p.edits[((j+1).toUInt64-1).toNat]? = some a := by
          rw [word_back (j+1) (by omega) fits,word_eq _ (by omega)]
          exact old
        have curr : p.edits[(j+1).toUInt64.toNat]? = some b := by rw [word_eq _ fits]; exact new
        by_cases order : a.start ≤ b.start
        · simp [old,new,order] at plan
          rcases plan with ⟨rfl,rfl⟩
          exact sort_break f p src result i n (j+1).toUInt64 a b positive prev curr order
        · let swapped := swapRows p (j+1) a b
          cases heq : Insert j swapped with
          | none => simp [old,new,order,swapped,heq] at plan
          | some pair =>
            rcases pair with ⟨c,next⟩
            simp [old,new,order,swapped,heq] at plan
            rcases plan with ⟨rfl,rfl⟩
            rw [show f+(c+sortSwapFuel) = (f+c)+sortSwapFuel by omega,
              sort_swap _ _ _ _ _ _ _ a b positive prev curr order,word_back (j+1) (by omega) fits,
              word_eq _ (by omega),word_eq _ fits]
            exact ih swapped next c (by omega) heq


def SortPlan : Nat → Nat → Plan → Option (Nat × Plan)
  | 0, _, p => some (sortExitFuel,p)
  | k+1,i,p => do
    let (cost,q) ← Insert i p
    let (tail,final) ← SortPlan k (i+1) q
    some (tail+cost+sortEnterFuel,final)

theorem sort_total (p : Plan) (i k : Nat) (fits : i+k ≤ p.edits.size) :
    ∃ cost q, SortPlan k i p = some (cost,q) ∧ q.edits.size = p.edits.size := by
  induction k generalizing i p with
  | zero => exact ⟨sortExitFuel,p,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨cost,q,ins,qsize⟩ := insert_total p i (by omega)
    obtain ⟨tail,final,sort,finalSize⟩ := ih q (i+1) (by rw [qsize]; omega)
    exact ⟨tail+cost+sortEnterFuel,final,by simp [SortPlan,ins,sort],finalSize.trans qsize⟩

theorem sort_run (p final : Plan) (i k f cost : Nat) (src result : Array UInt8) (n : UInt64)
    (fits : i+k = n.toNat) (plan : SortPlan k i p = some (cost,final)) :
    «$block_apply_1$fuel» (m := Option) (f+cost) i.toUInt64 n p result src =
      «$block_apply_3$fuel» (m := Option) f final result src := by
  induction k generalizing i p final cost with
  | zero =>
    simp [SortPlan] at plan
    rcases plan with ⟨rfl,rfl⟩
    have eq : i.toUInt64 = n := by simpa using congrArg Nat.toUInt64 (show i = n.toNat by omega)
    rw [eq]
    exact sort_exit f p src result n n (by simp)
  | succ k ih =>
    simp only [SortPlan] at plan
    cases ins : Insert i p with
    | none => simp [ins] at plan
    | some pair =>
      rcases pair with ⟨c,q⟩
      cases tail : SortPlan k (i+1) q with
      | none => simp [ins,tail] at plan
      | some pair =>
        rcases pair with ⟨b,R⟩
        simp [ins,tail] at plan
        rcases plan with ⟨rfl,rfl⟩
        have bound := n.toNat_lt
        have more : i.toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by rw [word_eq i (by omega)]; omega)
        rw [show f+(b+c+sortEnterFuel) = (f+b+c)+sortEnterFuel by omega,
          sort_enter _ _ _ _ _ _ more,insert_run p q i (f+b) c src result i.toUInt64 n (by omega) ins,
          word_step i (by omega)]
        exact ih q R (i+1) b (by omega) tail

theorem apply_empty (src result : Array UInt8) (p : Plan) (f : Nat) (empty : p.edits.size = 0) :
    «apply$fuel» (m := Option) (f+sortExitFuel+2) src p result =
      «$block_apply_3$fuel» (m := Option) f p result src := by
  simp only [«apply$fuel»,«$block_apply_0$fuel»]
  rw [empty]
  exact sort_exit f p src result 1 0 (by decide)

theorem apply_nonempty (src result : Array UInt8) (p final : Plan) (f cost : Nat)
    (fits : p.edits.size < 2^64) (nonempty : p.edits.size > 0)
    (plan : SortPlan (p.edits.size-1) 1 p = some (cost,final)) :
    «apply$fuel» (m := Option) (f+cost+2) src p result =
      «$block_apply_3$fuel» (m := Option) f final result src := by
  simp only [«apply$fuel»,«$block_apply_0$fuel»]
  exact sort_run p final 1 (p.edits.size-1) f cost src result p.edits.size.toUInt64
    (by rw [word_eq _ fits]; omega) plan

theorem apply_splice (src result : Array UInt8) (p : Plan) (f : Nat)
    (fits : p.edits.size < 2^64) (nonempty : p.edits.size > 0) :
    ∃ cost final, SortPlan (p.edits.size-1) 1 p = some (cost,final) ∧
      final.edits.size = p.edits.size ∧
      «apply$fuel» (m := Option) (f+spliceBudget final.edits.size+1+cost+2) src p result =
        match Splice src final final.edits.size 0 #[] 0 with
        | .none => some (.none,final)
        | some (bytes,cursor) => (fun v => (v,final)) <$>
            «String::from_utf8$fuel» (m := Option) (f+rejectFuel-spliceFinishFuel) (finishBytes src bytes final cursor) := by
  obtain ⟨cost,final,sort,size⟩ := sort_total p 1 (p.edits.size-1) (by omega)
  refine ⟨cost,final,sort,size,?_⟩
  rw [apply_nonempty src result p final (f+spliceBudget final.edits.size+1) cost fits nonempty sort]
  exact splice_from_start src final result f (by rw [size]; exact fits)


def Stable (p q : Plan) : Prop :=
  q.blob = p.blob ∧ q.tail = p.tail ∧ p.edits.toList.Perm q.edits.toList ∧
  ∀ key : UInt64, (q.edits.toList.filter (fun r => r.start == key)) =
    p.edits.toList.filter (fun r => r.start == key)

theorem stable_refl (p : Plan) : Stable p p :=
  ⟨rfl,rfl,List.Perm.refl _,fun _ => rfl⟩
theorem stable_trans (p q r : Plan) (pq : Stable p q) (qr : Stable q r) : Stable p r :=
  ⟨qr.1.trans pq.1,qr.2.1.trans pq.2.1,pq.2.2.1.trans qr.2.2.1,
    fun key => (qr.2.2.2 key).trans (pq.2.2.2 key)⟩

theorem swap_adjacent (p : Plan) (k : Nat) (a b : Edit)
    (old : p.edits[k]? = some a) (new : p.edits[k+1]? = some b) :
    ∃ pre post : List Edit, pre.length = k ∧
      p.edits.toList = pre ++ a::b::post ∧
      (swapRows p (k+1) a b).edits.toList = pre ++ b::a::post := by
  let xs := p.edits.toList
  have left : k < xs.length := by simpa [xs] using (Array.getElem?_eq_some_iff.mp old).1
  have right : k+1 < xs.length := by simpa [xs] using (Array.getElem?_eq_some_iff.mp new).1
  have aeq : xs[k] = a := by
    have h := (Array.getElem?_eq_some_iff.mp old).2
    simpa [xs] using h
  have beq : xs[k+1] = b := by
    have h := (Array.getElem?_eq_some_iff.mp new).2
    simpa [xs] using h
  let pre := xs.take k
  let post := xs.drop (k+2)
  have plen : pre.length = k := by simp [pre,Nat.min_eq_left (by omega : k ≤ xs.length)]
  have pieces : xs = pre ++ a::b::post := by
    rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons left, aeq,
      List.drop_eq_getElem_cons right, beq]
  refine ⟨pre,post,plen,pieces,?_⟩
  simp only [swapRows, Array.toList_setIfInBounds, Nat.add_sub_cancel]
  change (xs.set k b).set (k+1) a = _
  rw [pieces,List.set_append_right k b (by omega),plen]
  simp only [Nat.sub_self,List.set_cons_zero]
  rw [List.set_append_right (k+1) a (by omega),plen]
  simp

theorem swap_stable (p : Plan) (k : Nat) (a b : Edit)
    (old : p.edits[k]? = some a) (new : p.edits[k+1]? = some b)
    (strict : ¬ a.start ≤ b.start) :
    Stable p (swapRows p (k+1) a b) := by
  obtain ⟨pre,post,plen,original,updated⟩ := swap_adjacent p k a b old new
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [original,updated]
    exact List.Perm.append_left pre (List.Perm.swap b a post)
  · intro key
    rw [original,updated]
    simp only [List.filter_append,List.filter_cons]
    by_cases ka : a.start = key <;> by_cases kb : b.start = key
    · exfalso
      apply strict
      rw [ka,kb]
      exact UInt64.le_refl _
    · simp [ka,kb]
    · simp [ka,kb]
    · simp [ka,kb]

theorem insert_stable (p q : Plan) (j cost : Nat)
    (plan : Insert j p = some (cost,q)) : Stable p q := by
  induction j generalizing p q cost with
  | zero =>
    simp [Insert] at plan
    rcases plan with ⟨rfl,rfl⟩
    exact stable_refl _
  | succ j ih =>
    simp only [Insert] at plan
    cases old : p.edits[j]? with
    | none => simp [old] at plan
    | some a =>
      cases new : p.edits[j+1]? with
      | none => simp [old,new] at plan
      | some b =>
        by_cases order : a.start ≤ b.start
        · simp [old,new,order] at plan
          rcases plan with ⟨rfl,rfl⟩
          exact stable_refl _
        · let swapped := swapRows p (j+1) a b
          cases heq : Insert j swapped with
          | none => simp [old,new,order,swapped,heq] at plan
          | some pair =>
            rcases pair with ⟨c,next⟩
            simp [old,new,order,swapped,heq] at plan
            rcases plan with ⟨rfl,rfl⟩
            exact stable_trans p swapped next (swap_stable p j a b old new order)
              (ih swapped next c heq)

theorem sort_stable (p q : Plan) (i k cost : Nat)
    (plan : SortPlan k i p = some (cost,q)) : Stable p q := by
  induction k generalizing i p q cost with
  | zero =>
    simp [SortPlan] at plan
    rcases plan with ⟨rfl,rfl⟩
    exact stable_refl _
  | succ k ih =>
    simp only [SortPlan] at plan
    cases ins : Insert i p with
    | none => simp [ins] at plan
    | some pair =>
      rcases pair with ⟨c,next⟩
      cases rest : SortPlan k (i+1) next with
      | none => simp [ins,rest] at plan
      | some pair =>
        rcases pair with ⟨b,final⟩
        simp [ins,rest] at plan
        rcases plan with ⟨rfl,rfl⟩
        exact stable_trans p next final (insert_stable p next i c ins)
          (ih next final (i+1) b rest)


theorem swap_suffix (p : Plan) (j k : Nat) (a b : Edit)
    (old : p.edits[j]? = some a) (new : p.edits[j+1]? = some b)
    (outside : j+2 ≤ k) :
    (swapRows p (j+1) a b).edits.toList.drop k = p.edits.toList.drop k := by
  obtain ⟨pre,post,plen,original,updated⟩ := swap_adjacent p j a b old new
  rw [original,updated]
  simp [List.drop_append,plen, Nat.sub_eq_zero_of_le (by omega : j ≤ k)]
  have h : 2 ≤ k-j := by omega
  cases d : k-j with
  | zero => omega
  | succ t =>
    cases t with
    | zero => omega
    | succ t => simp

theorem insert_suffix (p q : Plan) (j cost k : Nat)
    (plan : Insert j p = some (cost,q)) (outside : j+1 ≤ k) :
    q.edits.toList.drop k = p.edits.toList.drop k := by
  induction j generalizing p q cost with
  | zero =>
    simp [Insert] at plan
    rcases plan with ⟨rfl,rfl⟩
    rfl
  | succ j ih =>
    simp only [Insert] at plan
    cases old : p.edits[j]? with
    | none => simp [old] at plan
    | some a =>
      cases new : p.edits[j+1]? with
      | none => simp [old,new] at plan
      | some b =>
        by_cases order : a.start ≤ b.start
        · simp [old,new,order] at plan
          rcases plan with ⟨rfl,rfl⟩
          rfl
        · let swapped := swapRows p (j+1) a b
          cases heq : Insert j swapped with
          | none => simp [old,new,order,swapped,heq] at plan
          | some pair =>
            rcases pair with ⟨c,next⟩
            simp [old,new,order,swapped,heq] at plan
            rcases plan with ⟨rfl,rfl⟩
            exact (ih swapped next c heq (by omega)).trans
              (swap_suffix p j k a b old new (by omega))

theorem insert_prefix_perm (p q : Plan) (j cost k : Nat)
    (plan : Insert j p = some (cost,q)) (outside : j+1 ≤ k) :
    (p.edits.toList.take k).Perm (q.edits.toList.take k) := by
  have all := (insert_stable p q j cost plan).2.2.1
  have suffix := insert_suffix p q j cost k plan outside
  have both : (p.edits.toList.take k ++ p.edits.toList.drop k).Perm
      (q.edits.toList.take k ++ q.edits.toList.drop k) := by
    simpa only [List.take_append_drop] using all
  rw [suffix] at both
  exact (List.perm_append_right_iff _).mp both

def Ordered (rows : List Edit) : Prop := rows.Pairwise (fun a b => a.start ≤ b.start)

theorem take_pre (pre post : List Edit) (a b : Edit) :
    (pre ++ a::b::post).take (pre.length+1) = pre ++ [a] := by
  simp [List.take_append, List.take_of_length_le (by omega : pre.length ≤ pre.length+1)]

theorem take_two (pre post : List Edit) (a b : Edit) :
    (pre ++ a::b::post).take (pre.length+2) = pre ++ [a,b] := by
  simp [List.take_append, List.take_of_length_le (by omega : pre.length ≤ pre.length+2)]

theorem order_take (rows : List Edit) (n : Nat) (h : Ordered rows) : Ordered (rows.take n) :=
  List.Pairwise.take h

theorem order_append_one (rows : List Edit) (e : Edit) (h : Ordered rows)
    (upper : ∀ a, a ∈ rows → a.start ≤ e.start) : Ordered (rows ++ [e]) := by
  unfold Ordered at *
  exact List.pairwise_append.mpr ⟨h,by simp,by simpa using upper⟩

theorem insert_sorted (p q : Plan) (j cost : Nat) (within : j < p.edits.size)
    (plan : Insert j p = some (cost,q)) (sorted : Ordered (p.edits.toList.take j)) :
    Ordered (q.edits.toList.take (j+1)) := by
  induction j generalizing p q cost with
  | zero =>
    simp [Insert] at plan
    rcases plan with ⟨rfl,rfl⟩
    cases p.edits.toList <;> simp [Ordered]
  | succ j ih =>
    simp only [Insert] at plan
    cases old : p.edits[j]? with
    | none => simp [old] at plan
    | some a =>
      cases new : p.edits[j+1]? with
      | none => simp [old,new] at plan
      | some b =>
        obtain ⟨pre,post,plen,original,updated⟩ := swap_adjacent p j a b old new
        have prior : Ordered (pre ++ [a]) := by
          rw [original,← plen,take_pre] at sorted
          exact sorted
        have preOrd : Ordered pre := (List.pairwise_append.mp prior).1
        have preUpper : ∀ x, x ∈ pre → x.start ≤ a.start := by
          intro x hx
          exact (List.pairwise_append.mp prior).2.2 x hx a (by simp)
        by_cases order : a.start ≤ b.start
        · simp [old,new,order] at plan
          rcases plan with ⟨rfl,rfl⟩
          rw [original,← plen,take_two]
          rw [show pre ++ [a,b] = (pre ++ [a]) ++ [b] by simp]
          apply order_append_one (pre ++ [a]) b prior
          intro x hx
          simp only [List.mem_append,List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact UInt64.le_trans (preUpper x hx) order
          · exact order
        · let swapped := swapRows p (j+1) a b
          have swapWithin : j < swapped.edits.size := by dsimp [swapped]; rw [swap_size]; omega
          cases heq : Insert j swapped with
          | none => simp [old,new,order,swapped,heq] at plan
          | some pair =>
            rcases pair with ⟨c,next⟩
            simp [old,new,order,swapped,heq] at plan
            rcases plan with ⟨rfl,rfl⟩
            have sortedPrev : Ordered (swapped.edits.toList.take j) := by
              dsimp [swapped]
              rw [updated,← plen]
              simpa using preOrd
            have orderedPrefix := ih swapped next c swapWithin heq sortedPrev
            have frame := insert_suffix swapped next j c (j+1) heq (by omega)
            have prefPerm := insert_prefix_perm swapped next j c (j+1) heq (by omega)
            have firstPart : swapped.edits.toList.take (j+1) = pre ++ [b] := by
              dsimp [swapped]
              rw [updated,← plen,take_pre]
            have restPart : swapped.edits.toList.drop (j+1) = a::post := by
              dsimp [swapped]
              rw [updated,← plen]
              simp [List.drop_append]
            rw [restPart] at frame
            rw [firstPart] at prefPerm
            have takeNext : next.edits.toList.take (j+2) = next.edits.toList.take (j+1) ++ [a] := by
              have atRow := congrArg List.head? frame
              simp at atRow
              rw [List.take_add_one, Array.getElem?_toList, atRow]
              rfl
            rw [takeNext]
            apply order_append_one _ _ orderedPrefix
            intro x hx
            have mem := prefPerm.mem_iff.mpr hx
            simp only [List.mem_append,List.mem_singleton] at mem
            rcases mem with mx | rfl
            · exact preUpper x mx
            · exact UInt64.le_of_lt (UInt64.not_le.mp order)


theorem sort_sorted (p q : Plan) (i k cost : Nat)
    (fits : i+k ≤ p.edits.size) (plan : SortPlan k i p = some (cost,q))
    (sorted : Ordered (p.edits.toList.take i)) :
    Ordered (q.edits.toList.take (i+k)) := by
  induction k generalizing i p q cost with
  | zero =>
    simp [SortPlan] at plan
    rcases plan with ⟨rfl,rfl⟩
    simpa using sorted
  | succ k ih =>
    simp only [SortPlan] at plan
    cases ins : Insert i p with
    | none => simp [ins] at plan
    | some pair =>
      rcases pair with ⟨c,next⟩
      cases rest : SortPlan k (i+1) next with
      | none => simp [ins,rest] at plan
      | some pair =>
        rcases pair with ⟨b,final⟩
        simp [ins,rest] at plan
        rcases plan with ⟨rfl,rfl⟩
        have nextSorted := insert_sorted p next i c (by omega) ins sorted
        have size : next.edits.size = p.edits.size := by
          have h := (insert_stable p next i c ins).2.2.1.length_eq
          simpa using h.symm
        have done := ih next final (i+1) b (by rw [size]; omega) rest nextSorted
        rw [show i+1+k = i+(k+1) by omega] at done
        exact done

theorem full_sort (p final : Plan) (cost : Nat) (nonempty : p.edits.size > 0)
    (plan : SortPlan (p.edits.size-1) 1 p = some (cost,final)) :
    Stable p final ∧ Ordered final.edits.toList := by
  have stable := sort_stable p final 1 (p.edits.size-1) cost plan
  refine ⟨stable,?_⟩
  have size : final.edits.size = p.edits.size := by
    simpa using stable.2.2.1.length_eq.symm
  have first : Ordered (p.edits.toList.take 1) := by
    cases p.edits.toList <;> simp [Ordered]
  have all := sort_sorted p final 1 (p.edits.size-1) cost (by omega) plan first
  rw [show 1+(p.edits.size-1) = final.edits.toList.length by simp [size]; omega, List.take_length] at all
  exact all

theorem actual_apply_stable (src result : Array UInt8) (p : Plan) (f : Nat)
    (fits : p.edits.size < 2^64) (nonempty : p.edits.size > 0) :
    ∃ cost final, Stable p final ∧ Ordered final.edits.toList ∧
      «apply$fuel» (m := Option) (f+spliceBudget final.edits.size+1+cost+2) src p result =
        match Splice src final final.edits.size 0 #[] 0 with
        | .none => some (.none,final)
        | some (bytes,cursor) => (fun v => (v,final)) <$>
            «String::from_utf8$fuel» (m := Option) (f+rejectFuel-spliceFinishFuel) (finishBytes src bytes final cursor) := by
  obtain ⟨cost,final,plan,_,eq⟩ := apply_splice src result p f fits nonempty
  obtain ⟨stable,sorted⟩ := full_sort p final cost nonempty plan
  exact ⟨cost,final,stable,sorted,eq⟩


def replayFuel : Nat := 900
def base : Plan := ⟨#[],#[],#[]⟩
def source : Array UInt8 := #[97,98,99,100]
def add (p : Plan) (start stop : UInt64) (text : Array UInt8) : Plan :=
  (add_edit p start stop text).2
def run (src : Array UInt8) (p : Plan) :=
  «apply$fuel» (m := Option) replayFuel src p #[33]
def output (src : Array UInt8) (p : Plan) := Prod.fst <$> run src p
def reversePlan := add (add base 3 4 #[90]) 1 2 #[88]
def equalPlan := {add (add base 2 2 #[88]) 2 2 #[89] with tail := #[116,97,105,108]}
def edgePlan := add (add base 0 1 #[]) 4 4 #[81]
def overlapPlan := add (add base 0 2 #[88]) 1 3 #[89]
def backwardsPlan := add base 3 1 #[89]
def invalidPlan := add base 1 1 #[255]
def utfPlan := add base 0 2 #[195,169]
def packedRows (p : Plan) : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  p.edits.toList.map (fun r => (r.start,r.end,r.from,r.to))

theorem empty_control : output source base = some (some "abcd\n") := by decide +kernel
theorem reverse_control : output source reversePlan = some (some "aXcZ\n") := by decide +kernel
theorem sorted_control : (run source reversePlan).map (fun r => packedRows r.2) =
    some [(1,2,1,2),(3,4,0,1)] := by decide +kernel
theorem packed_control : reversePlan.blob = #[90,88] := by decide +kernel
theorem stable_control : output source equalPlan = some (some "abXYcd\ntail") := by decide +kernel
theorem equal_rows : (run source equalPlan).map (fun r => packedRows r.2) =
    some [(2,2,0,1),(2,2,1,2)] := by decide +kernel
theorem edge_control : output source edgePlan = some (some "bcdQ\n") := by decide +kernel
theorem overlap_control : output source overlapPlan = some .none := by decide +kernel
theorem reversed_control : output source backwardsPlan = some .none := by decide +kernel
theorem invalid_utf8 : output #[97,98] invalidPlan = some .none := by decide +kernel
theorem unicode_control : output #[97,98] utfPlan = some (some "é\n") := by decide +kernel

end Vesper.SpliceProof

#print axioms Vesper.SpliceProof.add_exact
#print axioms Vesper.SpliceProof.word_eq
#print axioms Vesper.SpliceProof.word_step
#print axioms Vesper.SpliceProof.splice_step
#print axioms Vesper.SpliceProof.splice_reject
#print axioms Vesper.SpliceProof.splice_missing
#print axioms Vesper.SpliceProof.splice_done
#print axioms Vesper.SpliceProof.splice_run
#print axioms Vesper.SpliceProof.splice_from_start
#print axioms Vesper.SpliceProof.word_back
#print axioms Vesper.SpliceProof.sort_swap
#print axioms Vesper.SpliceProof.sort_break
#print axioms Vesper.SpliceProof.sort_zero
#print axioms Vesper.SpliceProof.sort_enter
#print axioms Vesper.SpliceProof.sort_exit
#print axioms Vesper.SpliceProof.swap_size
#print axioms Vesper.SpliceProof.insert_total
#print axioms Vesper.SpliceProof.insert_run
#print axioms Vesper.SpliceProof.sort_total
#print axioms Vesper.SpliceProof.sort_run
#print axioms Vesper.SpliceProof.apply_empty
#print axioms Vesper.SpliceProof.apply_nonempty
#print axioms Vesper.SpliceProof.apply_splice
#print axioms Vesper.SpliceProof.stable_refl
#print axioms Vesper.SpliceProof.stable_trans
#print axioms Vesper.SpliceProof.swap_adjacent
#print axioms Vesper.SpliceProof.swap_stable
#print axioms Vesper.SpliceProof.insert_stable
#print axioms Vesper.SpliceProof.sort_stable
#print axioms Vesper.SpliceProof.swap_suffix
#print axioms Vesper.SpliceProof.insert_suffix
#print axioms Vesper.SpliceProof.insert_prefix_perm
#print axioms Vesper.SpliceProof.take_pre
#print axioms Vesper.SpliceProof.take_two
#print axioms Vesper.SpliceProof.order_take
#print axioms Vesper.SpliceProof.order_append_one
#print axioms Vesper.SpliceProof.insert_sorted
#print axioms Vesper.SpliceProof.sort_sorted
#print axioms Vesper.SpliceProof.full_sort
#print axioms Vesper.SpliceProof.actual_apply_stable
#print axioms Vesper.SpliceProof.empty_control
#print axioms Vesper.SpliceProof.reverse_control
#print axioms Vesper.SpliceProof.sorted_control
#print axioms Vesper.SpliceProof.packed_control
#print axioms Vesper.SpliceProof.stable_control
#print axioms Vesper.SpliceProof.equal_rows
#print axioms Vesper.SpliceProof.edge_control
#print axioms Vesper.SpliceProof.overlap_control
#print axioms Vesper.SpliceProof.reversed_control
#print axioms Vesper.SpliceProof.invalid_utf8
#print axioms Vesper.SpliceProof.unicode_control
