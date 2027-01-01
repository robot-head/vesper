import LoanAdmissionExtract
open Vesper
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace LoanAdmission

def rangeKind (p : LoanStep) : Prop := p.kind = 1 ∨ p.kind = 3 ∨ p.kind = 4
def knownPair (l r : LoanStep) (absent : UInt64) : Prop :=
  (l.start ≠ absent ∨ l.start_name ≠ absent) ∧
  (l.end ≠ absent ∨ l.end_name ≠ absent) ∧
  l.start = r.start ∧ l.end = r.end ∧ l.start_name = r.start_name ∧ l.end_name = r.end_name

theorem range_kind (p : LoanStep) : is_range_step p = true ↔ rangeKind p := by
  by_cases a : p.kind = 1 <;> by_cases b : p.kind = 3 <;> by_cases c : p.kind = 4 <;>
    simp [is_range_step, rangeKind, Id.run, pure,a,b,c]

theorem literal_order (o : Bool) (l r : LoanStep) (absent : UInt64)
    (le : l.end ≠ absent) (rs : r.start ≠ absent) :
    named_ends_before o l r absent = decide (l.end ≤ r.start) := by
  simp [named_ends_before,Id.run,pure,le,rs]

theorem missing_name_order (o : Bool) (l r : LoanStep) (absent : UInt64)
    (missing : l.end = absent ∨ r.start = absent) (name : l.end_name = absent ∨ r.start_name = absent) :
    named_ends_before o l r absent = false := by
  rcases missing with m | m <;> rcases name with n | n <;>
    simp [named_ends_before,Id.run,pure,m,n]

theorem supplied_name_order (o : Bool) (l r : LoanStep) (absent : UInt64)
    (missing : l.end = absent ∨ r.start = absent) (ln : l.end_name ≠ absent) (rn : r.start_name ≠ absent) :
    named_ends_before o l r absent = o := by
  rcases missing with m | m <;> simp [named_ends_before,Id.run,pure,m,ln,rn]

theorem pair_fields (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (lf : l.kind = 0) (rf : r.kind = 0) :
    project o l r absent = (if l.start = r.start then 0 else 1) := by
  simp [project,Id.run,pure,lf,rf]

theorem pair_unknown (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (notFields : ¬ (l.kind = 0 ∧ r.kind = 0))
    (nonrange : ¬ rangeKind l ∨ ¬ rangeKind r) :
    project o l r absent = 2 := by
  have nl : ¬ (l.kind = 0 ∧ r.kind = 0) := notFields
  by_cases lf : l.kind = 0 <;> by_cases rf : r.kind = 0
  all_goals try { exfalso; exact nl ⟨lf,rf⟩ }
  all_goals rcases nonrange with n | n
  all_goals have b : _ := Bool.eq_false_iff.mpr (fun h => n ((range_kind _).mp h))
  all_goals simp [project,Id.run,pure,lf,rf,b]

theorem pair_range (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (lr : rangeKind l) (rr : rangeKind r) :
    project o l r absent =
      if named_ends_before o.forward l r absent || named_ends_before o.backward r l absent then 1
      else if l.kind == r.kind && same_named_interval l r absent then 0 else 2 := by
  have lf : l.kind ≠ 0 := by rcases lr with h | h | h <;> simp_all
  have rf : r.kind ≠ 0 := by rcases rr with h | h | h <;> simp_all
  have lb := (range_kind l).mpr lr
  have rb := (range_kind r).mpr rr
  cases f : named_ends_before o.forward l r absent <;> cases b : named_ends_before o.backward r l absent <;>
    by_cases k : l.kind = r.kind <;> cases z : same_named_interval l r absent <;>
    simp [project,Id.run,pure,lf,rf,lb,rb,f,b,k,z]

theorem pair_separate_ranges (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (lr : rangeKind l) (rr : rangeKind r) :
    project o l r absent = 1 ↔
      named_ends_before o.forward l r absent = true ∨ named_ends_before o.backward r l absent = true := by
  rw [pair_range o l r absent lr rr]
  cases f : named_ends_before o.forward l r absent <;>
    cases b : named_ends_before o.backward r l absent <;>
    by_cases k : l.kind = r.kind <;> cases s : same_named_interval l r absent <;>
    simp [f,b,k,s]

theorem literal_separate_iff (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (lr : rangeKind l) (rr : rangeKind r)
    (ls : l.start ≠ absent) (le : l.end ≠ absent) (rs : r.start ≠ absent) (re : r.end ≠ absent) :
    project o l r absent = 1 ↔ l.end ≤ r.start ∨ r.end ≤ l.start := by
  rw [pair_separate_ranges o l r absent lr rr,
      literal_order o.forward l r absent le rs, literal_order o.backward r l absent re ls]
  simp

theorem literal_separate_no_point (o : LoanOrder) (l r : LoanStep) (absent : UInt64)
    (lr : rangeKind l) (rr : rangeKind r)
    (ls : l.start ≠ absent) (le : l.end ≠ absent) (rs : r.start ≠ absent) (re : r.end ≠ absent)
    (sep : project o l r absent = 1) :
    ¬ ∃ i : UInt64, l.start ≤ i ∧ i < l.end ∧ r.start ≤ i ∧ i < r.end := by
  have h := (literal_separate_iff o l r absent lr rr ls le rs re).mp sep
  rintro ⟨i,ls',le',rs',re'⟩
  have a := UInt64.le_iff_toNat_le.mp ls'
  have b := UInt64.lt_iff_toNat_lt.mp le'
  have c := UInt64.le_iff_toNat_le.mp rs'
  have d := UInt64.lt_iff_toNat_lt.mp re'
  rcases h with h | h <;> have h' := UInt64.le_iff_toNat_le.mp h <;> omega

theorem order_absent (orders : Array LoanOrder) (i : UInt64) (h : orders[i.toNat]? = none) :
    order_at orders i = ⟨false,false⟩ := by simp [order_at,Id.run,pure,h]

theorem order_present (orders : Array LoanOrder) (i : UInt64) (o : LoanOrder) (h : orders[i.toNat]? = some o) :
    order_at orders i = o := by simp [order_at,Id.run,pure,h]

theorem step_terminal (path stored : Array LoanStep) (orders : Array LoanOrder) (base absent : UInt64) (s : LoanCursor)
    (h : s.decision ≠ 0) :
    loan_step path stored orders base absent s = none := by
  simp [loan_step,Id.run,pure,h]

theorem step_overflow (path stored : Array LoanStep) (orders : Array LoanOrder) (base absent : UInt64) (s : LoanCursor)
    (h : base+s.index < base) :
    loan_step path stored orders base absent s = none := by
  by_cases d : s.decision = 0 <;> simp [loan_step,Id.run,pure,d,h]

theorem step_missing_left (path stored : Array LoanStep) (orders : Array LoanOrder) (base absent : UInt64) (s : LoanCursor)
    (h : path[s.index.toNat]? = none) :
    loan_step path stored orders base absent s = none := by
  by_cases d : s.decision = 0 <;> by_cases o : base+s.index < base <;>
    simp [loan_step,Id.run,pure,d,o,h]

theorem step_missing_right (path stored : Array LoanStep) (orders : Array LoanOrder) (base absent : UInt64) (s : LoanCursor)
    (h : stored[(base+s.index).toNat]? = none) :
    loan_step path stored orders base absent s = none := by
  simp only [UInt64.toNat_add] at h
  by_cases d : s.decision = 0 <;> by_cases o : base+s.index < base <;>
    simp [loan_step,Id.run,pure,d,o,h]
  cases row : path[s.index.toNat]? <;> simp [row,h]

theorem step_decision (path stored : Array LoanStep) (orders : Array LoanOrder) (base absent : UInt64) (s : LoanCursor)
    (l r : LoanStep) (d : s.decision = 0) (fits : ¬ base+s.index < base)
    (left : path[s.index.toNat]? = some l) (right : stored[(base+s.index).toNat]? = some r) :
    loan_step path stored orders base absent s =
      some ⟨s.index+1,project (order_at orders s.index) l r absent⟩ := by
  simp only [UInt64.toNat_add] at right
  simp [loan_step,Id.run,pure,d,fits,left,right]

theorem scan_empty (p q : Array LoanStep) (o : Array LoanOrder) (base absent : UInt64) (s : LoanCursor) :
    loan_scan p q o base absent 0 s = s := by
  rw [loan_scan]
  simp [Id.run,pure] <;> rfl

theorem scan_stops (p q : Array LoanStep) (o : Array LoanOrder) (base absent n : UInt64) (s : LoanCursor)
    (h : loan_step p q o base absent s = none) :
    loan_scan p q o base absent n s = s := by
  rw [loan_scan]
  simp [Id.run,pure,h]
  split <;> rfl

theorem scan_next (p q : Array LoanStep) (o : Array LoanOrder) (base absent n : UInt64) (s t : LoanCursor)
    (h : n ≠ 0) (step : loan_step p q o base absent s = some t) :
    loan_scan p q o base absent n s = loan_scan p q o base absent (n-1) t := by
  rw [loan_scan]
  simp [Id.run,pure,h,step] <;> rfl

theorem scan_terminal (p q : Array LoanStep) (o : Array LoanOrder) (base absent n : UInt64) (s : LoanCursor)
    (h : s.decision ≠ 0) :
    loan_scan p q o base absent n s = s :=
  scan_stops p q o base absent n s (step_terminal p q o base absent s h)

inductive ScanTrace (p q : Array LoanStep) (o : Array LoanOrder) (base absent : UInt64) :
    UInt64 → LoanCursor → LoanCursor → Prop where
  | empty (s : LoanCursor) : ScanTrace p q o base absent 0 s s
  | stop (n : UInt64) (s : LoanCursor) (h : loan_step p q o base absent s = none) :
      ScanTrace p q o base absent n s s
  | next (n : UInt64) (s t out : LoanCursor) (h : n ≠ 0) (step : loan_step p q o base absent s = some t)
      (trace : ScanTrace p q o base absent (n-1) t out) : ScanTrace p q o base absent n s out

theorem scan_trace {p q o base absent n s out} (trace : ScanTrace p q o base absent n s out) :
    loan_scan p q o base absent n s = out := by
  induction trace with
  | empty s => exact scan_empty p q o base absent s
  | stop n s h => exact scan_stops p q o base absent n s h
  | next n s t out h step trace ih => exact (scan_next p q o base absent n s t h step).trans ih

theorem overlap_link (p q : Array LoanStep) (o : Array LoanOrder) (base absent depth count : UInt64) :
    loan_overlap p q o base absent depth count =
      ((loan_scan p q o base absent (if depth < count then depth else count) ⟨0,0⟩).decision != 1) := by
  by_cases h : depth < count <;> simp [loan_overlap,Id.run,pure,h]

theorem overlap_trace {p q o base absent depth count out}
    (t : ScanTrace p q o base absent (if depth < count then depth else count) ⟨0,0⟩ out) :
    loan_overlap p q o base absent depth count = (out.decision != 1) := by
  rw [overlap_link,scan_trace t]

theorem conflict_row (loans : Array ArgumentLoan) (overlaps : Bool) (binding : UInt64)
    (exclusive probe : Bool) (i : UInt64) (l : ArgumentLoan) (row : loans[i.toNat]? = some l) :
    loan_conflict loans overlaps binding exclusive probe i = true ↔
      l.binding = binding ∧ (probe = false ∨ l.kind ≠ 0) ∧
      (exclusive = true ∨ l.exclusive = true) ∧ overlaps = true := by
  by_cases same : l.binding = binding <;> by_cases kind : l.kind = 0 <;>
    cases probe <;> cases exclusive <;> cases old : l.exclusive <;>
    simp [loan_conflict,Id.run,pure,row,same,kind,old]

theorem conflict_absent (loans : Array ArgumentLoan) (overlaps : Bool) (binding : UInt64)
    (exclusive probe : Bool) (i : UInt64) (row : loans[i.toNat]? = none) :
    loan_conflict loans overlaps binding exclusive probe i = false := by
  simp [loan_conflict,Id.run,pure,row]

theorem match_conflict_row (loans : Array ArgumentLoan) (overlaps : Bool) (binding : UInt64) (i : UInt64)
    (l : ArgumentLoan) (row : loans[i.toNat]? = some l) :
    match_read_conflict loans overlaps binding i = true ↔
      l.kind = 3 ∧ l.exclusive = true ∧ l.binding = binding ∧ overlaps = true := by
  by_cases kind : l.kind = 3 <;> by_cases same : l.binding = binding <;> cases old : l.exclusive <;>
    simp [match_read_conflict,Id.run,pure,row,kind,same,old]

theorem match_conflict_absent (loans : Array ArgumentLoan) (overlaps : Bool) (binding : UInt64)
    (i : UInt64) (row : loans[i.toNat]? = none) :
    match_read_conflict loans overlaps binding i = false := by
  simp [match_read_conflict,Id.run,pure,row]

theorem hit_present (hits : Array Bool) (i : UInt64) (h : hits[i.toNat]? = some true) :
    next_loan hits i = none := by simp [next_loan,Id.run,pure,h]

theorem hit_missing (hits : Array Bool) (i : UInt64) (h : hits[i.toNat]? = none) :
    next_loan hits i = none := by simp [next_loan,Id.run,pure,h]

theorem hit_skip (hits : Array Bool) (i : UInt64) (h : hits[i.toNat]? = some false) :
    next_loan hits i = some (i+1) := by simp [next_loan,Id.run,pure,h]

theorem find_zero (hits : Array Bool) (i : UInt64) : find_loan hits 0 i = i := by
  rw [find_loan]
  simp [Id.run,pure] <;> rfl

theorem find_stop (hits : Array Bool) (n i : UInt64) (h : next_loan hits i = none) :
    find_loan hits n i = i := by
  rw [find_loan]
  simp [Id.run,pure,h]
  split <;> rfl

theorem find_skip (hits : Array Bool) (n i : UInt64) (h : n ≠ 0)
    (hit : hits[i.toNat]? = some false) :
    find_loan hits n i = find_loan hits (n-1) (i+1) := by
  rw [find_loan]
  simp [Id.run,pure,h,hit_skip hits i hit] <;> rfl

theorem first_exact (loans : Array ArgumentLoan) (hits : Array Bool) (first : UInt64) :
    first_conflict loans hits first =
      if first < loans.size.toUInt64 then loans[(find_loan hits (loans.size.toUInt64-first) first).toNat]? else none := by
  simp [first_conflict,Id.run,pure]

theorem first_missing_conservative (loans : Array ArgumentLoan) (hits : Array Bool) (first : UInt64)
    (h : first < loans.size.toUInt64) (missing : hits[first.toNat]? = none) :
    first_conflict loans hits first = loans[first.toNat]? := by
  rw [first_exact]
  simp [h,find_stop hits _ first (hit_missing hits first missing)]

theorem first_empty_suffix (loans : Array ArgumentLoan) (hits : Array Bool) (first : UInt64)
    (h : ¬ first < loans.size.toUInt64) :
    first_conflict loans hits first = none := by simp [first_exact,h]

theorem prefix_exact (path : Array LoanStep) (indexed : Array Bool) :
    sequence_prefix path indexed = find_loan indexed path.size.toUInt64 0 := by simp [sequence_prefix,Id.run,pure]

theorem fault_kind_exact (kind : UInt8) :
    loan_fault_code kind = (if kind = 1 then 11 else if kind = 3 then 23 else if kind = 2 then 15 else 7) := by
  simp [loan_fault_code,Id.run,pure]

theorem observed_project_observe_0 : project_observe 0 = true := by decide +kernel
theorem observed_project_observe_1 : project_observe 1 = true := by decide +kernel
theorem observed_project_observe_2 : project_observe 2 = true := by decide +kernel
theorem observed_project_observe_3 : project_observe 3 = true := by decide +kernel
theorem observed_project_observe_4 : project_observe 4 = true := by decide +kernel
theorem observed_project_observe_5 : project_observe 5 = true := by decide +kernel
theorem observed_project_observe_6 : project_observe 6 = true := by decide +kernel
theorem observed_project_observe_7 : project_observe 7 = true := by decide +kernel
theorem observed_project_observe_8 : project_observe 8 = true := by decide +kernel
theorem observed_project_observe_9 : project_observe 9 = true := by decide +kernel
theorem observed_project_observe_10 : project_observe 10 = true := by decide +kernel
theorem observed_project_observe_11 : project_observe 11 = true := by decide +kernel
theorem observed_project_observe_12 : project_observe 12 = true := by decide +kernel
theorem observed_project_observe_13 : project_observe 13 = true := by decide +kernel
theorem observed_project_observe_14 : project_observe 14 = true := by decide +kernel
theorem observed_path_observe_0 : path_observe 0 = true := by decide +kernel
theorem observed_path_observe_1 : path_observe 1 = true := by decide +kernel
theorem observed_path_observe_2 : path_observe 2 = true := by decide +kernel
theorem observed_path_observe_3 : path_observe 3 = true := by decide +kernel
theorem observed_path_observe_4 : path_observe 4 = true := by decide +kernel
theorem observed_path_observe_5 : path_observe 5 = true := by decide +kernel
theorem observed_path_observe_6 : path_observe 6 = true := by decide +kernel
theorem observed_path_observe_7 : path_observe 7 = true := by decide +kernel
theorem observed_path_observe_8 : path_observe 8 = true := by decide +kernel
theorem observed_path_observe_9 : path_observe 9 = true := by decide +kernel
theorem observed_path_observe_10 : path_observe 10 = true := by decide +kernel
theorem observed_path_observe_11 : path_observe 11 = true := by decide +kernel
theorem observed_conflict_observe_0 : conflict_observe 0 = true := by decide +kernel
theorem observed_conflict_observe_1 : conflict_observe 1 = true := by decide +kernel
theorem observed_conflict_observe_2 : conflict_observe 2 = true := by decide +kernel
theorem observed_conflict_observe_3 : conflict_observe 3 = true := by decide +kernel
theorem observed_conflict_observe_4 : conflict_observe 4 = true := by decide +kernel
theorem observed_conflict_observe_5 : conflict_observe 5 = true := by decide +kernel
theorem observed_conflict_observe_6 : conflict_observe 6 = true := by decide +kernel
theorem observed_conflict_observe_7 : conflict_observe 7 = true := by decide +kernel
theorem observed_conflict_observe_8 : conflict_observe 8 = true := by decide +kernel
theorem observed_conflict_observe_9 : conflict_observe 9 = true := by decide +kernel
theorem observed_conflict_observe_10 : conflict_observe 10 = true := by decide +kernel
theorem observed_conflict_observe_11 : conflict_observe 11 = true := by decide +kernel
theorem observed_prefix_observe_0 : prefix_observe 0 = true := by decide +kernel
theorem observed_prefix_observe_1 : prefix_observe 1 = true := by decide +kernel
theorem observed_prefix_observe_2 : prefix_observe 2 = true := by decide +kernel
theorem observed_prefix_observe_3 : prefix_observe 3 = true := by decide +kernel
theorem observed_prefix_observe_4 : prefix_observe 4 = true := by decide +kernel
theorem observed_prefix_observe_5 : prefix_observe 5 = true := by decide +kernel
theorem observed_prefix_observe_6 : prefix_observe 6 = true := by decide +kernel
theorem observed_prefix_observe_7 : prefix_observe 7 = true := by decide +kernel
theorem observed_prefix_observe_8 : prefix_observe 8 = true := by decide +kernel

end LoanAdmission

#print axioms LoanAdmission.range_kind
#print axioms LoanAdmission.literal_order
#print axioms LoanAdmission.missing_name_order
#print axioms LoanAdmission.supplied_name_order
#print axioms LoanAdmission.pair_fields
#print axioms LoanAdmission.pair_unknown
#print axioms LoanAdmission.pair_range
#print axioms LoanAdmission.pair_separate_ranges
#print axioms LoanAdmission.literal_separate_iff
#print axioms LoanAdmission.literal_separate_no_point
#print axioms LoanAdmission.order_absent
#print axioms LoanAdmission.order_present
#print axioms LoanAdmission.step_terminal
#print axioms LoanAdmission.step_overflow
#print axioms LoanAdmission.step_missing_left
#print axioms LoanAdmission.step_missing_right
#print axioms LoanAdmission.step_decision
#print axioms LoanAdmission.scan_empty
#print axioms LoanAdmission.scan_stops
#print axioms LoanAdmission.scan_next
#print axioms LoanAdmission.scan_terminal
#print axioms LoanAdmission.scan_trace
#print axioms LoanAdmission.overlap_link
#print axioms LoanAdmission.overlap_trace
#print axioms LoanAdmission.conflict_row
#print axioms LoanAdmission.conflict_absent
#print axioms LoanAdmission.match_conflict_row
#print axioms LoanAdmission.match_conflict_absent
#print axioms LoanAdmission.hit_present
#print axioms LoanAdmission.hit_missing
#print axioms LoanAdmission.hit_skip
#print axioms LoanAdmission.find_zero
#print axioms LoanAdmission.find_stop
#print axioms LoanAdmission.find_skip
#print axioms LoanAdmission.first_exact
#print axioms LoanAdmission.first_missing_conservative
#print axioms LoanAdmission.first_empty_suffix
#print axioms LoanAdmission.prefix_exact
#print axioms LoanAdmission.fault_kind_exact
#print axioms LoanAdmission.observed_project_observe_0
#print axioms LoanAdmission.observed_project_observe_1
#print axioms LoanAdmission.observed_project_observe_2
#print axioms LoanAdmission.observed_project_observe_3
#print axioms LoanAdmission.observed_project_observe_4
#print axioms LoanAdmission.observed_project_observe_5
#print axioms LoanAdmission.observed_project_observe_6
#print axioms LoanAdmission.observed_project_observe_7
#print axioms LoanAdmission.observed_project_observe_8
#print axioms LoanAdmission.observed_project_observe_9
#print axioms LoanAdmission.observed_project_observe_10
#print axioms LoanAdmission.observed_project_observe_11
#print axioms LoanAdmission.observed_project_observe_12
#print axioms LoanAdmission.observed_project_observe_13
#print axioms LoanAdmission.observed_project_observe_14
#print axioms LoanAdmission.observed_path_observe_0
#print axioms LoanAdmission.observed_path_observe_1
#print axioms LoanAdmission.observed_path_observe_2
#print axioms LoanAdmission.observed_path_observe_3
#print axioms LoanAdmission.observed_path_observe_4
#print axioms LoanAdmission.observed_path_observe_5
#print axioms LoanAdmission.observed_path_observe_6
#print axioms LoanAdmission.observed_path_observe_7
#print axioms LoanAdmission.observed_path_observe_8
#print axioms LoanAdmission.observed_path_observe_9
#print axioms LoanAdmission.observed_path_observe_10
#print axioms LoanAdmission.observed_path_observe_11
#print axioms LoanAdmission.observed_conflict_observe_0
#print axioms LoanAdmission.observed_conflict_observe_1
#print axioms LoanAdmission.observed_conflict_observe_2
#print axioms LoanAdmission.observed_conflict_observe_3
#print axioms LoanAdmission.observed_conflict_observe_4
#print axioms LoanAdmission.observed_conflict_observe_5
#print axioms LoanAdmission.observed_conflict_observe_6
#print axioms LoanAdmission.observed_conflict_observe_7
#print axioms LoanAdmission.observed_conflict_observe_8
#print axioms LoanAdmission.observed_conflict_observe_9
#print axioms LoanAdmission.observed_conflict_observe_10
#print axioms LoanAdmission.observed_conflict_observe_11
#print axioms LoanAdmission.observed_prefix_observe_0
#print axioms LoanAdmission.observed_prefix_observe_1
#print axioms LoanAdmission.observed_prefix_observe_2
#print axioms LoanAdmission.observed_prefix_observe_3
#print axioms LoanAdmission.observed_prefix_observe_4
#print axioms LoanAdmission.observed_prefix_observe_5
#print axioms LoanAdmission.observed_prefix_observe_6
#print axioms LoanAdmission.observed_prefix_observe_7
#print axioms LoanAdmission.observed_prefix_observe_8
