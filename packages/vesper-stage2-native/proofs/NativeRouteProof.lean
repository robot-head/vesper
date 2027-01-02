import NativeRouteExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def noValue : UInt64 := 0xffffffffffffffff
private def plainTarget (index : UInt64) : CallTarget :=
  ⟨index,0,none,none,noValue,noValue,0,0,none,none,false⟩
private def importedTarget (imported : UInt64) : CallTarget :=
  ⟨noValue,imported,none,none,noValue,noValue,0,0,none,none,false⟩

def outerRoute (r : FailExit) (e : ArithmeticExit) : FailExit :=
  {r with raised := e.raised, tag := e.tag, bind_error := e.bind_error, unused_resume := e.unused_resume, raised_captures := {r.raised_captures with count := 0}}

theorem no_handler (fault : UInt8) : «arithmetic_route» none fault = none := by rfl

theorem inner_wins (r : FailExit) (fault : UInt8) (h : r.fault = fault) :
    «arithmetic_route» (some r) fault = some r := by
  simp [«arithmetic_route», h]

theorem outer_wins (r : FailExit) (e : ArithmeticExit) (fault : UInt8)
    (hi : r.fault ≠ fault) (ho : r.outer = some e) (he : e.fault = fault) :
    «arithmetic_route» (some r) fault = some (outerRoute r e) := by
  simp [«arithmetic_route», hi, ho, he, outerRoute]

theorem forward_without_outer (r : FailExit) (fault : UInt8)
    (hi : r.fault ≠ fault) (ho : r.outer = none) (hf : r.forwarded_fault = fault) :
    «arithmetic_route» (some r) fault = some {r with raised := noValue} := by
  simp [«arithmetic_route», hi, ho, hf, noValue]

theorem forward_after_outer_miss (r : FailExit) (e : ArithmeticExit) (fault : UInt8)
    (hi : r.fault ≠ fault) (ho : r.outer = some e) (he : e.fault ≠ fault)
    (hf : r.forwarded_fault = fault) :
    «arithmetic_route» (some r) fault = some {r with raised := noValue} := by
  simp [«arithmetic_route», hi, ho, he, hf, noValue]

theorem no_route_without_outer (r : FailExit) (fault : UInt8)
    (hi : r.fault ≠ fault) (ho : r.outer = none) (hf : r.forwarded_fault ≠ fault) :
    «arithmetic_route» (some r) fault = none := by
  simp [«arithmetic_route», hi, ho, hf]

theorem no_route_after_outer_miss (r : FailExit) (e : ArithmeticExit) (fault : UInt8)
    (hi : r.fault ≠ fault) (ho : r.outer = some e) (he : e.fault ≠ fault)
    (hf : r.forwarded_fault ≠ fault) :
    «arithmetic_route» (some r) fault = none := by
  simp [«arithmetic_route», hi, ho, he, hf]

theorem complete_arithmetic_route (r : Option FailExit) (fault : UInt8) :
    «arithmetic_route» r fault =
      match r with
      | none => none
      | some h => if h.fault = fault then some h else
          match h.outer with
          | some e => if e.fault = fault then some (outerRoute h e) else
              if h.forwarded_fault = fault then some {h with raised := noValue} else none
          | none => if h.forwarded_fault = fault then some {h with raised := noValue} else none := by
  cases r with
  | none => rfl
  | some r =>
    by_cases h : r.fault = fault
    · simp [h, inner_wins]
    · cases he : r.outer with
      | none =>
        by_cases hf : r.forwarded_fault = fault
        · simp [h,he,hf,forward_without_outer r fault h he hf]
        · simp [h,he,hf,no_route_without_outer r fault h he hf]
      | some e =>
        by_cases hit : e.fault = fault
        · simp [h,he,hit,outer_wins r e fault h he hit]
        · by_cases hf : r.forwarded_fault = fault
          · simp [h,he,hit,hf,forward_after_outer_miss r e fault h he hit hf]
          · simp [h,he,hit,hf,no_route_after_outer_miss r e fault h he hit hf]

theorem environment_exact (r : FailExit) :
    «needs_environment» r = ((r.returned_captures.count != 0) || (r.raised_captures.count != 0)) := by
  simp [«needs_environment»]
  split <;> simp_all

theorem parent_control_exact (r : FailExit) :
    «uses_parent_control» r = ((r.forwarded_fault != 0) || r.return_uses_parent || (r.scalar_parent != noValue)) := by
  simp [«uses_parent_control», noValue]
  split <;> simp_all
  split <;> simp_all

theorem abort_pointer_exact (r : FailExit) :
    «uses_abort_pointer» r = (r.propagating || «uses_parent_control» r) := by
  simp [«uses_abort_pointer»]
  split <;> simp_all

theorem existing_symbol (g : CallGraph) (i id : UInt64)
    (h : g.indices[i.toNat]? = some id) (live : id ≠ noValue) :
    «CallGraph::discover» g i = (id,g) := by
  change id ≠ (18446744073709551615 : UInt64) at live
  simp [«CallGraph::discover», h, «Option::unwrap_or», live]

theorem new_symbol (g : CallGraph) (i : UInt64)
    (inBounds : i.toNat < g.indices.size) (fresh : g.indices[i.toNat] = noValue) :
    «CallGraph::discover» g i =
      (g.pending.size.toUInt64,{g with indices:=g.indices.setIfInBounds i.toNat g.pending.size.toUInt64, pending:=g.pending.push (plainTarget i)}) := by
  simp [«CallGraph::discover», inBounds, fresh, noValue, plainTarget, «Option::unwrap_or»]

theorem missing_symbol (g : CallGraph) (i : UInt64) (h : ¬ i.toNat < g.indices.size) :
    «CallGraph::discover» g i = (noValue,g) := by
  simp [«CallGraph::discover», h, noValue, Array.setIfInBounds, «Option::unwrap_or»]

theorem existing_import (g : CallGraph) (i id : UInt64)
    (h : g.imports[i.toNat]? = some id) (live : id ≠ noValue) (nonempty : g.imports.size.toUInt64 ≠ 0) :
    «CallGraph::discover_import» g i = (id,g) := by
  change id ≠ (18446744073709551615 : UInt64) at live
  simp [«CallGraph::discover_import», nonempty, h, live, «Option::unwrap_or»]

theorem new_import (g : CallGraph) (i : UInt64)
    (inBounds : i.toNat < g.imports.size) (fresh : g.imports[i.toNat] = noValue)
    (nonempty : g.imports.size.toUInt64 ≠ 0) :
    «CallGraph::discover_import» g i =
      (g.pending.size.toUInt64,{g with imports:=g.imports.setIfInBounds i.toNat g.pending.size.toUInt64, pending:=g.pending.push (importedTarget i)}) := by
  simp [«CallGraph::discover_import», nonempty, inBounds, fresh, noValue, importedTarget, «Option::unwrap_or»]

def peerKey (peer : Option TailPeer) : UInt64 :=
  match peer with | none => noValue | some p => p.clause

theorem peer_key_exact (p : Option TailPeer) : «peer_clause» p = peerKey p := by
  cases p <;> rfl

theorem operation_key_exact (a b : Option TailOperation) :
    «same_operation» a b =
      match a,b with
      | none,none => true
      | some x,some y => (x.clause == y.clause) && (x.forwarded_clause == y.forwarded_clause) &&
          (peerKey x.peer == peerKey y.peer)
      | _,_ => false := by
  cases a <;> cases b <;> simp [«same_operation», peer_key_exact, «Option::is_none»]
  split <;> simp_all
  split <;> simp_all

theorem region_route_key_exact (a b : Option FailExit) :
    «matches_region_route» a b =
      match a,b with
      | none,none => true
      | some x,some y => x.region_deferred && y.region_deferred && (x.scalar_parent == y.scalar_parent)
      | _,_ => false := by
  cases a <;> cases b <;> simp [«matches_region_route», «Option::is_none»]
  split <;> simp_all
  split <;> simp_all

theorem scoped_selector_key_exact (a b : ScopedCallable) :
    «same_scope» a b =
      ((a.fail.normal == b.fail.normal) && (a.fail.raised == b.fail.raised) &&
       (a.fail.label == b.fail.label) && (a.fail.error_ty == b.fail.error_ty) &&
       (a.fail.forwarded_fault == b.fail.forwarded_fault) &&
       (a.operation.clause == b.operation.clause)) := by
  simp [«same_scope»]
  repeat (split <;> simp_all)

-- Each finite certificate accounts for the cost of the actual emitted
-- scalar-handler scan, preserving the graph until the first exact key.
inductive ScalarPlan (g : CallGraph) (r : FailExit) (bound : UInt64) :
    UInt64 → Nat → Option UInt64 → Prop
  | done (i : UInt64) (h : ¬ i < bound) : ScalarPlan g r bound i 0 none
  | hit (i : UInt64) (old : FailExit) (h : i < bound)
      (row : g.scalar_handlers[i.toNat]? = some old)
      (raised : old.raised = r.raised) (parent : old.scalar_parent = r.scalar_parent) :
      ScalarPlan g r bound i 0 (some i)
  | skip (i : UInt64) (cost : Nat) (answer : Option UInt64) (old : FailExit)
      (h : i < bound) (row : g.scalar_handlers[i.toNat]? = some old)
      (miss : old.raised ≠ r.raised ∨ old.scalar_parent ≠ r.scalar_parent)
      (tail : ScalarPlan g r bound (i+1) cost answer) : ScalarPlan g r bound i (cost+9) answer
  | missing (i : UInt64) (cost : Nat) (answer : Option UInt64)
      (h : i < bound) (row : g.scalar_handlers[i.toNat]? = none)
      (tail : ScalarPlan g r bound (i+1) cost answer) : ScalarPlan g r bound i (cost+5) answer

def registerScalar (g : CallGraph) (r : FailExit) (answer : Option UInt64) : UInt64 × CallGraph :=
  match answer with
  | some i => (i,g)
  | none => (g.scalar_handlers.size.toUInt64,{g with scalar_handlers := g.scalar_handlers.push r})

theorem scalar_scan (g : CallGraph) (r : FailExit) (bound i : UInt64)
    (cost : Nat) (answer : Option UInt64) (plan : ScalarPlan g r bound i cost answer) (fuel : Nat) :
    «$block_CallGraph::remember_scalar_handler_1$fuel» (m:=Option) (fuel+cost+6) i bound r g =
      some (registerScalar g r answer) := by
  induction plan with
  | done i h =>
    rw [«$block_CallGraph::remember_scalar_handler_1$fuel»]
    simp [h,registerScalar]
  | hit i old h row raised parent =>
    rw [«$block_CallGraph::remember_scalar_handler_1$fuel»]
    simp [h, «$block_CallGraph::remember_scalar_handler_2$fuel», row,
      «$block_CallGraph::remember_scalar_handler_5$fuel», raised,
      «$block_CallGraph::remember_scalar_handler_7$fuel», parent,
      «$block_CallGraph::remember_scalar_handler_9$fuel», registerScalar]
  | skip i cost answer old h row miss tail ih =>
    have hf : fuel+(cost+9)+6 = (fuel+cost+6)+9 := by omega
    rw [hf, «$block_CallGraph::remember_scalar_handler_1$fuel»]
    rcases miss with miss | miss
    · simp [h, «$block_CallGraph::remember_scalar_handler_2$fuel», row,
        «$block_CallGraph::remember_scalar_handler_5$fuel», miss,
        «$block_CallGraph::remember_scalar_handler_8$fuel», «$block_CallGraph::remember_scalar_handler_9$fuel»,
        «$block_CallGraph::remember_scalar_handler_11$fuel», «$block_CallGraph::remember_scalar_handler_12$fuel»,
        «$block_CallGraph::remember_scalar_handler_4$fuel», «$block_CallGraph::remember_scalar_handler_14$fuel»,ih]
    · by_cases raised : old.raised = r.raised
      · simp [h, «$block_CallGraph::remember_scalar_handler_2$fuel», row,
          «$block_CallGraph::remember_scalar_handler_5$fuel», raised,
          «$block_CallGraph::remember_scalar_handler_7$fuel», miss,
          «$block_CallGraph::remember_scalar_handler_9$fuel»,
          «$block_CallGraph::remember_scalar_handler_11$fuel», «$block_CallGraph::remember_scalar_handler_12$fuel»,
          «$block_CallGraph::remember_scalar_handler_4$fuel», «$block_CallGraph::remember_scalar_handler_14$fuel»,ih]
      · simp [h, «$block_CallGraph::remember_scalar_handler_2$fuel», row,
          «$block_CallGraph::remember_scalar_handler_5$fuel», raised,
          «$block_CallGraph::remember_scalar_handler_8$fuel», «$block_CallGraph::remember_scalar_handler_9$fuel»,
          «$block_CallGraph::remember_scalar_handler_11$fuel», «$block_CallGraph::remember_scalar_handler_12$fuel»,
          «$block_CallGraph::remember_scalar_handler_4$fuel», «$block_CallGraph::remember_scalar_handler_14$fuel»,ih]
  | missing i cost answer h row tail ih =>
    have hf : fuel+(cost+5)+6 = (fuel+cost+6)+5 := by omega
    rw [hf, «$block_CallGraph::remember_scalar_handler_1$fuel»]
    simp [h, «$block_CallGraph::remember_scalar_handler_2$fuel», row,
        «$block_CallGraph::remember_scalar_handler_6$fuel», «$block_CallGraph::remember_scalar_handler_4$fuel»,
        «$block_CallGraph::remember_scalar_handler_14$fuel»,ih]

theorem scalar_registered (g : CallGraph) (r : FailExit) (cost : Nat) (answer : Option UInt64)
    (plan : ScalarPlan g r g.scalar_handlers.size.toUInt64 0 cost answer) (fuel : Nat) :
    «CallGraph::remember_scalar_handler$fuel» (m:=Option) (fuel+cost+8) g r = some (registerScalar g r answer) := by
  rw [«CallGraph::remember_scalar_handler$fuel», «$block_CallGraph::remember_scalar_handler_0$fuel»]
  exact scalar_scan g r _ 0 cost answer plan fuel

theorem scalar_next (i bound : UInt64) (h : i < bound) :
    (i+1).toNat = i.toNat+1 := by
  have hb := UInt64.toNat_lt bound
  change i.toNat < bound.toNat at h
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem scalar_plan_exists (g : CallGraph) (r : FailExit) (bound i : UInt64) :
    ∃ cost answer, ScalarPlan g r bound i cost answer := by
  by_cases h : i < bound
  · cases row : g.scalar_handlers[i.toNat]? with
    | none =>
      obtain ⟨n,a,p⟩ := scalar_plan_exists g r bound (i+1)
      exact ⟨n+5,a,ScalarPlan.missing i n a h row p⟩
    | some old =>
      by_cases raised : old.raised = r.raised
      · by_cases parent : old.scalar_parent = r.scalar_parent
        · exact ⟨0,some i,ScalarPlan.hit i old h row raised parent⟩
        · obtain ⟨n,a,p⟩ := scalar_plan_exists g r bound (i+1)
          exact ⟨n+9,a,ScalarPlan.skip i n a old h row (Or.inr parent) p⟩
      · obtain ⟨n,a,p⟩ := scalar_plan_exists g r bound (i+1)
        exact ⟨n+9,a,ScalarPlan.skip i n a old h row (Or.inl raised) p⟩
  · exact ⟨0,none,ScalarPlan.done i h⟩
termination_by bound.toNat - i.toNat
decreasing_by
  all_goals rw [scalar_next i bound h]
  all_goals change i.toNat < bound.toNat at h
  all_goals omega

def scalarKeyAt (g : CallGraph) (r : FailExit) (i : UInt64) : Prop :=
  ∃ old, g.scalar_handlers[i.toNat]? = some old ∧ old.raised = r.raised ∧ old.scalar_parent = r.scalar_parent

theorem scalar_hit_key (g : CallGraph) (r : FailExit) (i : UInt64) (old : FailExit)
    (row : g.scalar_handlers[i.toNat]? = some old)
    (raised : old.raised = r.raised) (parent : old.scalar_parent = r.scalar_parent) :
    scalarKeyAt g r i := ⟨old,row,raised,parent⟩

theorem scalar_miss_key (g : CallGraph) (r : FailExit) (i : UInt64) (old : FailExit)
    (row : g.scalar_handlers[i.toNat]? = some old)
    (miss : old.raised ≠ r.raised ∨ old.scalar_parent ≠ r.scalar_parent) :
    ¬ scalarKeyAt g r i := by
  rintro ⟨other,hr,ha,hp⟩
  have eq : other = old := Option.some.inj (hr.symm.trans row)
  subst other
  exact miss.elim (fun h => h ha) (fun h => h hp)

theorem scalar_missing_key (g : CallGraph) (r : FailExit) (i : UInt64)
    (row : g.scalar_handlers[i.toNat]? = none) : ¬ scalarKeyAt g r i := by
  rintro ⟨old,hr,_,_⟩
  rw [row] at hr
  contradiction

def scalarResult (g : CallGraph) (r : FailExit) (bound i : UInt64) (answer : Option UInt64) : Prop :=
  match answer with
  | none => ∀ k : UInt64, i.toNat ≤ k.toNat → k < bound → ¬ scalarKeyAt g r k
  | some j => i.toNat ≤ j.toNat ∧ j < bound ∧ scalarKeyAt g r j ∧
      ∀ k : UInt64, i.toNat ≤ k.toNat → k.toNat < j.toNat → ¬ scalarKeyAt g r k

theorem scalar_result_step (g : CallGraph) (r : FailExit) (bound i : UInt64) (answer : Option UInt64)
    (h : i < bound) (miss : ¬ scalarKeyAt g r i)
    (tail : scalarResult g r bound (i+1) answer) : scalarResult g r bound i answer := by
  have next := scalar_next i bound h
  cases answer with
  | none =>
    intro k hk hkb
    by_cases same : k.toNat = i.toNat
    · have eq : k = i := UInt64.toNat_inj.mp same
      simpa [eq] using miss
    · exact tail k (by omega) hkb
  | some j =>
    simp only [scalarResult] at tail ⊢
    refine ⟨by omega,tail.2.1,tail.2.2.1,?_⟩
    intro k hk hkj
    by_cases same : k.toNat = i.toNat
    · have eq : k = i := UInt64.toNat_inj.mp same
      simpa [eq] using miss
    · exact tail.2.2.2 k (by omega) hkj

theorem scalar_result (g : CallGraph) (r : FailExit) (bound i : UInt64)
    (cost : Nat) (answer : Option UInt64) (plan : ScalarPlan g r bound i cost answer) :
    scalarResult g r bound i answer := by
  induction plan with
  | done i h =>
    intro k hk hkb
    change k.toNat < bound.toNat at hkb
    change ¬ i.toNat < bound.toNat at h
    omega
  | hit i old h row raised parent =>
    exact ⟨Nat.le_refl _,h,scalar_hit_key g r i old row raised parent,fun k hk hki => by omega⟩
  | skip i cost answer old h row miss tail ih =>
    exact scalar_result_step g r bound i answer h (scalar_miss_key g r i old row miss) ih
  | missing i cost answer h row tail ih =>
    exact scalar_result_step g r bound i answer h (scalar_missing_key g r i row) ih

#print axioms no_handler
#print axioms inner_wins
#print axioms outer_wins
#print axioms forward_without_outer
#print axioms forward_after_outer_miss
#print axioms no_route_without_outer
#print axioms no_route_after_outer_miss
#print axioms complete_arithmetic_route
#print axioms environment_exact
#print axioms parent_control_exact
#print axioms abort_pointer_exact
#print axioms existing_symbol
#print axioms new_symbol
#print axioms missing_symbol
#print axioms existing_import
#print axioms new_import
#print axioms peer_key_exact
#print axioms operation_key_exact
#print axioms region_route_key_exact
#print axioms scoped_selector_key_exact
#print axioms scalar_scan
#print axioms scalar_registered
#print axioms scalar_next
#print axioms scalar_plan_exists
#print axioms scalar_hit_key
#print axioms scalar_miss_key
#print axioms scalar_missing_key
#print axioms scalar_result_step
#print axioms scalar_result
