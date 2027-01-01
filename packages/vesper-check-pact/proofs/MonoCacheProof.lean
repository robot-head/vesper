import MonoCacheExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem count_full (m : MonoIndex) (origin : UInt32) :
    «MonoIndex::full» m origin =
      (decide («w» («u32_at» m.counts («w» origin)) ≥ (4096 : UInt64)) ||
       decide (m.next.size.toUInt64 ≥ (4294967294 : UInt64))) := by
  have hw : «w» 4294967295 - 1 = (4294967294 : UInt64) := by decide
  simp only [«MonoIndex::full», «$block_MonoIndex::full_0», «$block_MonoIndex::full_2», «$block_MonoIndex::full_3», hw]
  by_cases h : (4096 : UInt64) ≤ «w» («u32_at» m.counts («w» origin))
  · simp [h]
  · simp [h]

-- The actual source loops until the symbol is in range; each iteration
-- pushes one zero. Describe that exact intermediate table.
inductive Grow (name : UInt32) : Array UInt32 → Nat → Array UInt32 → Prop
  | ready (t : Array UInt32) (h : t.size.toUInt64 > «w» name) : Grow name t 0 t
  | push (t : Array UInt32) (n : Nat) (done : Array UInt32)
      (h : ¬ t.size.toUInt64 > «w» name)
      (tail : Grow name (t.push 0) n done) : Grow name t (n+1) done

theorem grow_run (name value : UInt32) (t done : Array UInt32) (n : Nat)
    (p : Grow name t n done) (fuel : Nat) :
    «$block_set_by_symbol_1$fuel» (m:=Option) (fuel+3*n+3) name t value =
      some ((), done.setIfInBounds («w» name).toNat value) := by
  induction p with
  | ready t h =>
    rw [«$block_set_by_symbol_1$fuel»]
    simp [h]
  | push t n done h tail ih =>
    have hf : fuel+3*(n+1)+3 = (fuel+3*n+3)+3 := by omega
    rw [hf, «$block_set_by_symbol_1$fuel»]
    simp [h, «$block_set_by_symbol_4$fuel», «$block_set_by_symbol_5$fuel», ih]

theorem set_symbol_run (name value : UInt32) (t done : Array UInt32) (n : Nat)
    (p : Grow name t n done) (fuel : Nat) :
    «set_by_symbol$fuel» (m:=Option) (fuel+3*n+5) t name value =
      some ((), done.setIfInBounds («w» name).toNat value) := by
  rw [«set_by_symbol$fuel», «$block_set_by_symbol_0$fuel»]
  exact grow_run name value t done n p fuel

theorem grow_final (name : UInt32) (t done : Array UInt32) (n : Nat) (p : Grow name t n done) :
    done = t ++ Array.replicate n 0 ∧ done.size.toUInt64 > «w» name := by
  induction p with
  | ready t h => simpa using h
  | push t n done h tail ih =>
    refine ⟨?_,ih.2⟩
    rw [ih.1]
    -- Appending zeros one at a time keeps every previous element.
    rw [Array.replicate_succ]
    rw [Array.push_eq_append, Array.append_assoc]
    congr 1
    apply Array.toList_inj.mp
    simp
    clear ih tail h
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append]
      rw [← ih]
  
theorem record_exact (m : MonoIndex) (origin name : UInt32) (fuel : Nat)
    (h c b : Array UInt32)
    (headSet : «set_by_symbol$fuel» (m:=Option) fuel m.heads origin («n32» ((m.next.push («u32_at» m.heads («w» origin))).size.toUInt64)) = some ((),h))
    (countSet : «set_by_symbol$fuel» (m:=Option) fuel m.counts origin («inc32» («u32_at» m.counts («w» origin))) = some ((),c))
    (nameSet : «set_by_symbol$fuel» (m:=Option) fuel m.by_name name («n32» ((m.next.push («u32_at» m.heads («w» origin))).size.toUInt64)) = some ((),b)) :
    «MonoIndex::record$fuel» (m:=Option) (fuel+1) m origin name =
      some ((), {m with heads := h, counts := c, by_name := b, next := m.next.push («u32_at» m.heads («w» origin))}) := by
  rw [«MonoIndex::record$fuel»]
  simp only [headSet, countSet, nameSet]
  rfl

-- The producer slice publishes exact append-only table rows once the
-- caller has resolved the origin, name, ordered type IDs and evidence.
theorem publication (p : PlanState) (origin : UInt64) (name : UInt32) (tys : Array UInt32) (evs : Array UInt64)
    (i : MonoIndex) (fuel : Nat)
    (record : «MonoIndex::record$fuel» (m:=Option) fuel p.index («n32» origin) name = some ((),i)) :
    «publish$fuel» (m:=Option) (fuel+1) p origin name tys evs =
      some ((), {p with index := i, inst_name := p.inst_name.push name, inst_ty_start := p.inst_ty_start.push («n32» p.inst_tys.size.toUInt64), inst_ty_count := p.inst_ty_count.push («n32» tys.size.toUInt64), inst_tys := p.inst_tys ++ tys, inst_ev_start := p.inst_ev_start.push («n32» p.inst_evs.size.toUInt64), inst_ev_count := p.inst_ev_count.push («n32» evs.size.toUInt64), inst_evs := p.inst_evs ++ evs}) := by
  rw [«publish$fuel»]
  simp only [record]
  rfl

-- Word-index comparison certificates describe the actual inner two loops.
-- A terminal bound consumes one block, a mismatch three, and an equality
-- step five, irrespective of the later chain continuation.
inductive CompareRun (test : UInt64 → Prop) (bound : UInt64) :
    UInt64 → Nat → Bool → Prop
  | done (j : UInt64) (h : ¬ j < bound) : CompareRun test bound j 1 true
  | mismatch (j : UInt64) (h : j < bound) (miss : ¬ test j) :
      CompareRun test bound j 3 false
  | step (j : UInt64) (cost : Nat) (matched : Bool) (h : j < bound) (hit : test j)
      (tail : CompareRun test bound (j+1) cost matched) :
      CompareRun test bound j (cost+5) matched

def typesEqualAt (p : PlanState) (tys : Array UInt32) (start j : UInt64) : Prop :=
  «u32_at» p.inst_tys («add» start j) = «u32_at» tys j
def evidenceEqualAt (p : PlanState) (evs : Array UInt64) (start j : UInt64) : Prop :=
  «u64_at» p.inst_evs («add» start j) = «u64_at» evs j

theorem type_loop (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (i tc ec start bound j : UInt64) (eq matched : Bool)
    (cost fuel : Nat) (run : CompareRun (typesEqualAt p tys start) bound j cost matched) :
    «$block_find_inst_13$fuel» (m:=Option) (fuel+cost) j bound link i tc start eq ec evs p tys =
      «$block_find_inst_15$fuel» (m:=Option) fuel link i tc (eq && matched) ec evs p tys := by
  induction run with
  | done j h =>
    rw [«$block_find_inst_13$fuel»]
    simp [h]
  | mismatch j h miss =>
    rw [«$block_find_inst_13$fuel»]
    simp [h, «$block_find_inst_14$fuel», typesEqualAt] at miss ⊢
    simp [miss, «$block_find_inst_16$fuel»]
  | step j cost matched h hit tail ih =>
    have hf : fuel+(cost+5) = (fuel+cost)+5 := by omega
    rw [hf, «$block_find_inst_13$fuel»]
    simp [h, «$block_find_inst_14$fuel», typesEqualAt] at hit ⊢
    simp [hit, «$block_find_inst_17$fuel», «$block_find_inst_18$fuel», «$block_find_inst_20$fuel»,ih]

theorem evidence_loop (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (i tc ec start bound j : UInt64) (eq matched : Bool)
    (cost fuel : Nat) (run : CompareRun (evidenceEqualAt p evs start) bound j cost matched) :
    «$block_find_inst_25$fuel» (m:=Option) (fuel+cost) j bound start link i tc eq ec evs p tys =
      «$block_find_inst_27$fuel» (m:=Option) fuel link i tc (eq && matched) ec evs p tys := by
  induction run with
  | done j h =>
    rw [«$block_find_inst_25$fuel»]
    simp [h]
  | mismatch j h miss =>
    rw [«$block_find_inst_25$fuel»]
    simp [h, «$block_find_inst_26$fuel», evidenceEqualAt] at miss ⊢
    simp [miss, «$block_find_inst_28$fuel»]
  | step j cost matched h hit tail ih =>
    have hf : fuel+(cost+5) = (fuel+cost)+5 := by omega
    rw [hf, «$block_find_inst_25$fuel»]
    simp [h, «$block_find_inst_26$fuel», evidenceEqualAt] at hit ⊢
    simp [hit, «$block_find_inst_29$fuel», «$block_find_inst_30$fuel», «$block_find_inst_32$fuel»,ih]

theorem word_next (i bound : UInt64) (h : i < bound) : (i+1).toNat = i.toNat+1 := by
  have hb := UInt64.toNat_lt bound
  change i.toNat < bound.toNat at h
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

theorem compare_exists (test : UInt64 → Prop) (bound j : UInt64) :
    ∃ cost matched, CompareRun test bound j cost matched := by
  classical
  by_cases h : j < bound
  · by_cases hit : test j
    · obtain ⟨n,r,p⟩ := compare_exists test bound (j+1)
      exact ⟨n+5,r,CompareRun.step j n r h hit p⟩
    · exact ⟨3,false,CompareRun.mismatch j h hit⟩
  · exact ⟨1,true,CompareRun.done j h⟩
termination_by bound.toNat-j.toNat
decreasing_by
  rw [word_next j bound h]
  change j.toNat < bound.toNat at h
  omega

theorem compare_meaning (test : UInt64 → Prop) (bound j : UInt64)
    (cost : Nat) (matched : Bool) (run : CompareRun test bound j cost matched) :
    matched = true ↔ ∀ k : UInt64, j.toNat ≤ k.toNat → k < bound → test k := by
  induction run with
  | done j h =>
    constructor
    · intro _ k hk hkb
      change ¬ j.toNat < bound.toNat at h
      change k.toNat < bound.toNat at hkb
      omega
    · intro _; rfl
  | mismatch j h miss =>
    constructor
    · intro hv; contradiction
    · intro all
      exact False.elim (miss (all j (Nat.le_refl _) h))
  | step j cost matched h hit tail ih =>
    have next := word_next j bound h
    rw [ih]
    constructor
    · intro all k hk hb
      by_cases same : k.toNat=j.toNat
      · have eq : k=j := UInt64.toNat_inj.mp same
        simpa [eq] using hit
      · exact all k (by omega) hb
    · intro all k hk hb
      exact all k (by omega) hb

def rowAt (link : UInt32) : UInt64 := «w» link - 1
def nextAt (p : PlanState) (link : UInt32) : UInt32 := «u32_at» p.index.next (rowAt link)
def tyCount (p : PlanState) (link : UInt32) : UInt64 := «w» («u32_at» p.inst_ty_count (rowAt link))
def evCount (p : PlanState) (link : UInt32) : UInt64 := «w» («u32_at» p.inst_ev_count (rowAt link))
def tyStart (p : PlanState) (link : UInt32) : UInt64 := «w» («u32_at» p.inst_ty_start (rowAt link))
def evStart (p : PlanState) (link : UInt32) : UInt64 := «w» («u32_at» p.inst_ev_start (rowAt link))
def nameAt (p : PlanState) (link : UInt32) : UInt32 := «u32_at» p.inst_name (rowAt link)

theorem zero_link (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (tc ec : UInt64) (fuel : Nat) :
    «$block_find_inst_1$fuel» (m:=Option) (fuel+3) 0 tc ec evs p tys = some none := by
  rw [«$block_find_inst_1$fuel»]
  simp [«$block_find_inst_4$fuel», «$block_find_inst_2$fuel»]

theorem count_miss_step (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) (nz : link ≠ 0)
    (miss : tyCount p link ≠ tc ∨ evCount p link ≠ ec) :
    «$block_find_inst_1$fuel» (m:=Option) (fuel+5) link tc ec evs p tys =
      «$block_find_inst_1$fuel» (m:=Option) fuel (nextAt p link) tc ec evs p tys := by
  rw [«$block_find_inst_1$fuel»]
  rcases miss with miss | miss
  · simp [tyCount,rowAt] at miss
    simp [nz, «$block_find_inst_3$fuel», miss, «$block_find_inst_6$fuel»,
      «$block_find_inst_8$fuel», «$block_find_inst_9$fuel»,nextAt,rowAt]
  · by_cases h : tyCount p link = tc
    · simp [tyCount,rowAt] at h
      simp [evCount,rowAt] at miss
      simp [nz, «$block_find_inst_3$fuel», h, «$block_find_inst_7$fuel»,miss,
        «$block_find_inst_8$fuel», «$block_find_inst_9$fuel»,nextAt,rowAt]
    · simp [tyCount,rowAt] at h
      simp [nz, «$block_find_inst_3$fuel», h, «$block_find_inst_6$fuel»,
        «$block_find_inst_8$fuel», «$block_find_inst_9$fuel»,nextAt,rowAt]

theorem count_hit_step (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) (nz : link ≠ 0)
    (ht : tyCount p link = tc) (he : evCount p link = ec) :
    «$block_find_inst_1$fuel» (m:=Option) (fuel+6) link tc ec evs p tys =
      «$block_find_inst_13$fuel» (m:=Option) fuel 0 tc (nextAt p link) (rowAt link) tc (tyStart p link) true ec evs p tys := by
  rw [«$block_find_inst_1$fuel»]
  simp [tyCount,evCount,rowAt] at ht he
  simp [nz, «$block_find_inst_3$fuel», ht, he, «$block_find_inst_7$fuel»,
    «$block_find_inst_8$fuel», «$block_find_inst_10$fuel», «$block_find_inst_11$fuel»,nextAt,rowAt,tyStart]

theorem type_miss_cont (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) :
    «$block_find_inst_15$fuel» (m:=Option) (fuel+2) (nextAt p link) (rowAt link) tc false ec evs p tys =
      «$block_find_inst_1$fuel» (m:=Option) fuel (nextAt p link) tc ec evs p tys := by
  rw [«$block_find_inst_15$fuel»]
  simp [«$block_find_inst_21$fuel»]

theorem type_hit_cont (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) :
    «$block_find_inst_15$fuel» (m:=Option) (fuel+3) (nextAt p link) (rowAt link) tc true ec evs p tys =
      «$block_find_inst_25$fuel» (m:=Option) fuel 0 ec (evStart p link) (nextAt p link) (rowAt link) tc true ec evs p tys := by
  rw [«$block_find_inst_15$fuel»]
  simp [«$block_find_inst_22$fuel», «$block_find_inst_23$fuel»,evStart]

theorem evidence_miss_cont (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) :
    «$block_find_inst_27$fuel» (m:=Option) (fuel+4) (nextAt p link) (rowAt link) tc false ec evs p tys =
      «$block_find_inst_1$fuel» (m:=Option) fuel (nextAt p link) tc ec evs p tys := by
  rw [«$block_find_inst_27$fuel»]
  simp [«$block_find_inst_34$fuel», «$block_find_inst_35$fuel», «$block_find_inst_5$fuel»]

theorem evidence_hit_cont (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (link : UInt32) (tc ec : UInt64) (fuel : Nat) :
    «$block_find_inst_27$fuel» (m:=Option) (fuel+2) (nextAt p link) (rowAt link) tc true ec evs p tys =
      some (some (nameAt p link)) := by
  rw [«$block_find_inst_27$fuel»]
  simp [nameAt]

-- Finite row-by-row traversal of the actual source's newest-first links.
-- The costs include both the emitted comparison loops and their dispatch.
inductive Chain (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64) :
    UInt32 → Nat → Option UInt32 → Prop
  | empty : Chain p tys evs tc ec 0 3 none
  | counts (l : UInt32) (cost : Nat) (answer : Option UInt32) (nz : l ≠ 0)
      (miss : tyCount p l ≠ tc ∨ evCount p l ≠ ec)
      (tail : Chain p tys evs tc ec (nextAt p l) cost answer) :
      Chain p tys evs tc ec l (cost+5) answer
  | types (l : UInt32) (cost tcost : Nat) (answer : Option UInt32) (nz : l ≠ 0)
      (ht : tyCount p l = tc) (he : evCount p l = ec)
      (tr : CompareRun (typesEqualAt p tys (tyStart p l)) tc 0 tcost false)
      (tail : Chain p tys evs tc ec (nextAt p l) cost answer) :
      Chain p tys evs tc ec l (cost+tcost+8) answer
  | evidence (l : UInt32) (cost tcost ecost : Nat) (answer : Option UInt32) (nz : l ≠ 0)
      (ht : tyCount p l = tc) (he : evCount p l = ec)
      (tr : CompareRun (typesEqualAt p tys (tyStart p l)) tc 0 tcost true)
      (er : CompareRun (evidenceEqualAt p evs (evStart p l)) ec 0 ecost false)
      (tail : Chain p tys evs tc ec (nextAt p l) cost answer) :
      Chain p tys evs tc ec l (cost+tcost+ecost+13) answer
  | hit (l : UInt32) (tcost ecost : Nat) (nz : l ≠ 0)
      (ht : tyCount p l = tc) (he : evCount p l = ec)
      (tr : CompareRun (typesEqualAt p tys (tyStart p l)) tc 0 tcost true)
      (er : CompareRun (evidenceEqualAt p evs (evStart p l)) ec 0 ecost true) :
      Chain p tys evs tc ec l (tcost+ecost+11) (some (nameAt p l))

theorem chain_run (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64)
    (l : UInt32) (cost : Nat) (answer : Option UInt32) (plan : Chain p tys evs tc ec l cost answer) (fuel : Nat) :
    «$block_find_inst_1$fuel» (m:=Option) (fuel+cost) l tc ec evs p tys = some answer := by
  induction plan with
  | empty => exact zero_link p tys evs tc ec fuel
  | counts l cost answer nz miss tail ih =>
    rw [show fuel+(cost+5) = (fuel+cost)+5 by omega, count_miss_step p tys evs l tc ec _ nz miss]
    exact ih
  | types l cost tcost answer nz ht he tr tail ih =>
    rw [show fuel+(cost+tcost+8) = ((fuel+cost+2)+tcost)+6 by omega,
      count_hit_step p tys evs l tc ec _ nz ht he,
      type_loop p tys evs (nextAt p l) (rowAt l) tc ec (tyStart p l) tc 0 true false tcost (fuel+cost+2) tr]
    simp only [Bool.true_and]
    rw [type_miss_cont]
    exact ih
  | evidence l cost tcost ecost answer nz ht he tr er tail ih =>
    rw [show fuel+(cost+tcost+ecost+13) = (((fuel+cost+4)+ecost+3)+tcost)+6 by omega,
      count_hit_step p tys evs l tc ec _ nz ht he,
      type_loop p tys evs (nextAt p l) (rowAt l) tc ec (tyStart p l) tc 0 true true tcost ((fuel+cost+4)+ecost+3) tr]
    simp only [Bool.true_and]
    rw [type_hit_cont,
      evidence_loop p tys evs (nextAt p l) (rowAt l) tc ec (evStart p l) ec 0 true false ecost (fuel+cost+4) er]
    simp only [Bool.true_and]
    rw [evidence_miss_cont]
    exact ih
  | hit l tcost ecost nz ht he tr er =>
    rw [show fuel+(tcost+ecost+11) = (((fuel+2)+ecost+3)+tcost)+6 by omega,
      count_hit_step p tys evs l tc ec _ nz ht he,
      type_loop p tys evs (nextAt p l) (rowAt l) tc ec (tyStart p l) tc 0 true true tcost ((fuel+2)+ecost+3) tr]
    simp only [Bool.true_and]
    rw [type_hit_cont,
      evidence_loop p tys evs (nextAt p l) (rowAt l) tc ec (evStart p l) ec 0 true true ecost (fuel+2) er]
    simp only [Bool.true_and]
    exact evidence_hit_cont p tys evs l tc ec fuel

theorem find_instance (p : PlanState) (origin : UInt32) (tys : Array UInt32) (evs : Array UInt64)
    (cost : Nat) (answer : Option UInt32)
    (plan : Chain p tys evs tys.size.toUInt64 evs.size.toUInt64 («u32_at» p.index.heads («w» origin)) cost answer) (fuel : Nat) :
    «find_inst$fuel» (m:=Option) (fuel+cost+2) p origin tys evs = some answer := by
  rw [«find_inst$fuel»,«$block_find_inst_0$fuel»]
  exact chain_run p tys evs _ _ _ cost answer plan fuel

theorem finite_chain_exists (p : PlanState) (tys : Array UInt32) (evs : Array UInt64)
    (tc ec : UInt64) (l : UInt32)
    (decreasing : ∀ k : UInt32, k ≠ 0 → (nextAt p k).toNat < k.toNat) :
    ∃ cost answer, Chain p tys evs tc ec l cost answer := by
  by_cases nz : l = 0
  · subst l
    exact ⟨3,none,Chain.empty⟩
  · by_cases ht : tyCount p l = tc
    · by_cases he : evCount p l = ec
      · obtain ⟨tcost,tm,tr⟩ := compare_exists (typesEqualAt p tys (tyStart p l)) tc 0
        cases tm with
        | false =>
          obtain ⟨cost,answer,tail⟩ := finite_chain_exists p tys evs tc ec (nextAt p l) decreasing
          exact ⟨cost+tcost+8,answer,Chain.types l cost tcost answer nz ht he tr tail⟩
        | true =>
          obtain ⟨ecost,em,er⟩ := compare_exists (evidenceEqualAt p evs (evStart p l)) ec 0
          cases em with
          | false =>
            obtain ⟨cost,answer,tail⟩ := finite_chain_exists p tys evs tc ec (nextAt p l) decreasing
            exact ⟨cost+tcost+ecost+13,answer,Chain.evidence l cost tcost ecost answer nz ht he tr er tail⟩
          | true =>
            exact ⟨tcost+ecost+11,some (nameAt p l),Chain.hit l tcost ecost nz ht he tr er⟩
      · obtain ⟨cost,answer,tail⟩ := finite_chain_exists p tys evs tc ec (nextAt p l) decreasing
        exact ⟨cost+5,answer,Chain.counts l cost answer nz (Or.inr he) tail⟩
    · obtain ⟨cost,answer,tail⟩ := finite_chain_exists p tys evs tc ec (nextAt p l) decreasing
      exact ⟨cost+5,answer,Chain.counts l cost answer nz (Or.inl ht) tail⟩
termination_by l.toNat
decreasing_by all_goals exact decreasing l nz

def InstanceMatches (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64) (l : UInt32) : Prop :=
  tyCount p l = tc ∧ evCount p l = ec ∧
  (∀ j : UInt64, j < tc → typesEqualAt p tys (tyStart p l) j) ∧
  (∀ j : UInt64, j < ec → evidenceEqualAt p evs (evStart p l) j)

-- The result relation expresses the actual first matching row on the
-- supplied chain, rather than equality of the type/evidence denotations.
inductive CacheResult (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64) :
    UInt32 → Option UInt32 → Prop
  | empty : CacheResult p tys evs tc ec 0 none
  | hit (l : UInt32) (nz : l ≠ 0) (isMatch : InstanceMatches p tys evs tc ec l) :
      CacheResult p tys evs tc ec l (some (nameAt p l))
  | skip (l : UInt32) (answer : Option UInt32) (nz : l ≠ 0)
      (miss : ¬ InstanceMatches p tys evs tc ec l)
      (tail : CacheResult p tys evs tc ec (nextAt p l) answer) :
      CacheResult p tys evs tc ec l answer

theorem all_compare (test : UInt64 → Prop) (bound : UInt64) (cost : Nat) (matched : Bool)
    (run : CompareRun test bound 0 cost matched) :
    matched = true ↔ ∀ k : UInt64, k < bound → test k := by
  rw [compare_meaning test bound 0 cost matched run]
  simp

theorem chain_meaning (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64)
    (l : UInt32) (cost : Nat) (answer : Option UInt32) (plan : Chain p tys evs tc ec l cost answer) :
    CacheResult p tys evs tc ec l answer := by
  induction plan with
  | empty => exact CacheResult.empty
  | counts l cost answer nz miss tail ih =>
    apply CacheResult.skip l answer nz _ ih
    intro h
    exact miss.elim (fun m => m h.1) (fun m => m h.2.1)
  | types l cost tcost answer nz ht he tr tail ih =>
    apply CacheResult.skip l answer nz _ ih
    intro h
    have bad := (all_compare _ tc tcost false tr).2 h.2.2.1
    contradiction
  | evidence l cost tcost ecost answer nz ht he tr er tail ih =>
    apply CacheResult.skip l answer nz _ ih
    intro h
    have bad := (all_compare _ ec ecost false er).2 h.2.2.2
    contradiction
  | hit l tcost ecost nz ht he tr er =>
    exact CacheResult.hit l nz ⟨ht,he,(all_compare _ tc tcost true tr).1 rfl,(all_compare _ ec ecost true er).1 rfl⟩

theorem cache_result_unique (p : PlanState) (tys : Array UInt32) (evs : Array UInt64) (tc ec : UInt64)
    (l : UInt32) (a b : Option UInt32)
    (first : CacheResult p tys evs tc ec l a) (second : CacheResult p tys evs tc ec l b) : a = b := by
  induction first generalizing b with
  | empty =>
    cases second with
    | empty => rfl
    | hit _ nz _ => exact False.elim (nz rfl)
    | skip _ _ nz _ _ => exact False.elim (nz rfl)
  | hit l nz yes =>
    cases second with
    | empty => exact False.elim (nz rfl)
    | hit _ _ _ => rfl
    | skip _ _ _ no _ => exact False.elim (no yes)
  | skip l answer nz no tail ih =>
    cases second with
    | empty => exact False.elim (nz rfl)
    | hit _ _ yes => exact False.elim (no yes)
    | skip _ _ _ _ tail2 => exact ih _ tail2

theorem find_finite (p : PlanState) (origin : UInt32) (tys : Array UInt32) (evs : Array UInt64)
    (decreasing : ∀ k : UInt32, k ≠ 0 → (nextAt p k).toNat < k.toNat) (fuel : Nat) :
    ∃ cost answer,
      CacheResult p tys evs tys.size.toUInt64 evs.size.toUInt64 («u32_at» p.index.heads («w» origin)) answer ∧
      «find_inst$fuel» (m:=Option) (fuel+cost+2) p origin tys evs = some answer := by
  obtain ⟨cost,answer,plan⟩ := finite_chain_exists p tys evs tys.size.toUInt64 evs.size.toUInt64 _ decreasing
  exact ⟨cost,answer,chain_meaning p tys evs _ _ _ cost answer plan,find_instance p origin tys evs cost answer plan fuel⟩

theorem widen_nat (x : UInt32) : («w» x).toNat = x.toNat := by
  have h := UInt32.toNat_lt x
  simp only [«w», «$block_w_0», UInt64.ofInt, UInt64.toNat_ofNat']
  change ((↑x.toNat : Int) % 18446744073709551616).toNat % 18446744073709551616 = x.toNat
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (by omega)

theorem row_nat (l : UInt32) (nz : l ≠ 0) : (rowAt l).toNat = l.toNat-1 := by
  have h : l.toNat ≠ 0 := by
    intro hz
    exact nz (UInt32.toNat_inj.mp (hz.trans UInt32.toNat_zero.symm))
  have hw := widen_nat l
  unfold rowAt
  rw [UInt64.toNat_sub_of_le]
  · simp [hw]
  · rw [UInt64.le_iff_toNat_le,UInt64.toNat_one,hw]
    omega

theorem u32_read (xs : Array UInt32) (i : UInt64) :
    «u32_at» xs i = (xs[i.toNat]?).getD 0 := by
  simp [«u32_at»]
  split <;> simp_all

def Decreasing (xs : Array UInt32) : Prop :=
  ∀ l : UInt32, l ≠ 0 → («u32_at» xs (rowAt l)).toNat < l.toNat

theorem push_prior_decreasing (xs : Array UInt32) (prior : UInt32)
    (old : Decreasing xs) (bounded : prior.toNat ≤ xs.size) :
    Decreasing (xs.push prior) := by
  intro l nz
  rw [u32_read, row_nat l nz, Array.getElem?_push]
  split
  · rename_i h
    have hp : l.toNat ≠ 0 := by
      intro hz
      exact nz (UInt32.toNat_inj.mp (hz.trans UInt32.toNat_zero.symm))
    simp
    omega
  · have h := old l nz
    rw [u32_read, row_nat l nz] at h
    exact h

theorem registered_decreasing (m result : MonoIndex) (origin : UInt32)
    (old : Decreasing m.next)
    (headBound : («u32_at» m.heads («w» origin)).toNat ≤ m.next.size)
    (nextWrite : result.next = m.next.push («u32_at» m.heads («w» origin))) :
    Decreasing result.next := by
  rw [nextWrite]
  exact push_prior_decreasing _ _ old headBound

theorem finite_after_registration (p : PlanState) (origin : UInt32) (tys : Array UInt32) (evs : Array UInt64)
    (h : Decreasing p.index.next) (fuel : Nat) :
    ∃ cost answer,
      CacheResult p tys evs tys.size.toUInt64 evs.size.toUInt64 («u32_at» p.index.heads («w» origin)) answer ∧
      «find_inst$fuel» (m:=Option) (fuel+cost+2) p origin tys evs = some answer := by
  exact find_finite p origin tys evs h fuel

#print axioms count_full
#print axioms grow_run
#print axioms set_symbol_run
#print axioms grow_final
#print axioms record_exact
#print axioms publication
#print axioms type_loop
#print axioms evidence_loop
#print axioms word_next
#print axioms compare_exists
#print axioms compare_meaning
#print axioms zero_link
#print axioms count_miss_step
#print axioms count_hit_step
#print axioms type_miss_cont
#print axioms type_hit_cont
#print axioms evidence_miss_cont
#print axioms evidence_hit_cont
#print axioms chain_run
#print axioms find_instance
#print axioms finite_chain_exists
#print axioms all_compare
#print axioms chain_meaning
#print axioms cache_result_unique
#print axioms find_finite
#print axioms widen_nat
#print axioms row_nat
#print axioms u32_read
#print axioms push_prior_decreasing
#print axioms registered_decreasing
#print axioms finite_after_registration
