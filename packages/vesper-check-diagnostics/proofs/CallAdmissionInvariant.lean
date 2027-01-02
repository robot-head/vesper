import Outer
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

def PathExtension (p q : Prover) : Prop := ∃ suffix : Array UInt64, q.loan_path=p.loan_path++suffix
def LoanExtension (p q : Array ContractLoan) : Prop := ∃ suffix : Array ContractLoan, q=p++suffix

theorem trace_step_extension {c i bound loans p nextLoans q}
    (h : CallTraceStep c i bound loans p nextLoans q) :
    PathExtension p q ∧ LoanExtension loans nextLoans := by
  cases h with
  | computed => exact ⟨⟨#[],by simp⟩,⟨#[],by simp⟩⟩
  | admitted ha hroot hnotSkip hslot hl hpath hfinal hfresh hall =>
    exact ⟨⟨_,hfinal.trans (resolved_path_append hpath)⟩, ⟨#[_],Array.push_eq_append⟩⟩
#print axioms trace_step_extension

theorem trace_extensions {c bound i loans p finalLoans after}
    (h : CallTrace c bound i loans p finalLoans after) :
    PathExtension p after ∧ LoanExtension loans finalLoans := by
  induction h with
  | done => exact ⟨⟨#[],by simp⟩,⟨#[],by simp⟩⟩
  | more h step tail ih =>
    obtain ⟨⟨ps,hp⟩,⟨ls,hl⟩⟩ := trace_step_extension step
    obtain ⟨⟨ps',hp'⟩,⟨ls',hl'⟩⟩ := ih
    exact ⟨⟨ps++ps',by simp [hp',hp,Array.append_assoc]⟩,
      ⟨ls++ls',by simp [hl',hl,Array.append_assoc]⟩⟩
#print axioms trace_extensions

def SpanValid (path : Array UInt64) (row : ContractLoan) : Prop :=
  row.first.toNat + row.count.toNat ≤ path.size

def AllSpans (path : Array UInt64) (loans : Array ContractLoan) : Prop :=
  ∀ j : Nat, ∀ row : ContractLoan, loans[j]?=some row → SpanValid path row

def PairwisePacked (path : Array UInt64) (loans : Array ContractLoan) : Prop :=
  ∀ i j : Nat, i<j → ∀ left right : ContractLoan,
    loans[i]?=some left → loans[j]?=some right → PackedAllowed path left right

theorem span_read_bound (path : Array UInt64) (row : ContractLoan) (i : UInt64)
    (hs : SpanValid path row) (hsmall : path.size < 2^64) (hi : i < row.count) :
    (row.first+i).toNat < path.size := by
  have hn : i.toNat < row.count.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have hs' : row.first.toNat+row.count.toNat ≤ path.size := hs
  have hb : row.first.toNat+i.toNat < 2^64 := by omega
  simpa [UInt64.toNat_add,Nat.mod_eq_of_lt hb] using (show row.first.toNat+i.toNat < path.size by omega)
#print axioms span_read_bound

theorem allowed_extend (path suffix : Array UInt64) (left right : ContractLoan)
    (hl : SpanValid path left) (hr : SpanValid path right) (hsmall : path.size<2^64)
    (h : PackedAllowed path left right) : PackedAllowed (path++suffix) left right := by
  intro hs hprefix
  apply h hs
  intro i hi hj
  have he := hprefix i hi hj
  rw [Array.getElem?_append_left (span_read_bound path left i hl hsmall hi),
      Array.getElem?_append_left (span_read_bound path right i hr hsmall hj)] at he
  exact he
#print axioms allowed_extend

theorem get_some_in_range {α : Type} (xs : Array α) (i : Nat) (a : α)
    (h : xs[i]?=some a) : i < xs.size := by
  by_cases hi : i<xs.size
  · exact hi
  · simp [Array.getElem?_eq_none_iff,hi] at h
#print axioms get_some_in_range

theorem pairwise_push (path : Array UInt64) (loans : Array ContractLoan) (next : ContractLoan)
    (hsmall : loans.size<2^64) (hp : PairwisePacked path loans)
    (hall : ∀ k : UInt64, k<loans.size.toUInt64 → ∃ prior : ContractLoan,
      loans[k.toNat]?=some prior ∧ PackedAllowed path prior next) :
    PairwisePacked path (loans.push next) := by
  intro i j hij left right hl hr
  have hj := get_some_in_range (loans.push next) j right hr
  have hj' : j < loans.size+1 := by simpa using hj
  have hi' : i<loans.size := by omega
  rw [Array.getElem?_push_lt hi', ← Array.getElem?_eq_getElem hi'] at hl
  by_cases hje : j=loans.size
  · subst j
    rw [Array.getElem?_push_size] at hr
    have heq : next=right := Option.some.inj hr
    subst right
    have hword : i.toUInt64 < loans.size.toUInt64 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      simp [Nat.mod_eq_of_lt (show i<2^64 by omega),Nat.mod_eq_of_lt hsmall]
      exact hi'
    obtain ⟨prior,hread,hallowed⟩ := hall i.toUInt64 hword
    have hread' : loans[i]? = some prior := by simpa [Nat.mod_eq_of_lt (show i<2^64 by omega)] using hread
    have he : left=prior := Option.some.inj (hl.symm.trans hread')
    simpa [he] using hallowed
  · have hjlt : j<loans.size := by omega
    rw [Array.getElem?_push_lt hjlt, ← Array.getElem?_eq_getElem hjlt] at hr
    exact hp i j hij left right hl hr
#print axioms pairwise_push

-- The witness's row is an actual appended row, not merely a guessed
-- permission or a vacuous empty final list.
def RowOrigin (c : CallInput) (row : ContractLoan) : Prop :=
  ∃ i bound : UInt64, ∃ prior : Array ContractLoan, ∃ p q : Prover,
    CallTraceStep c i bound prior p (prior.push row) q

def AllOrigins (c : CallInput) (loans : Array ContractLoan) : Prop :=
  ∀ j : Nat, ∀ row : ContractLoan, loans[j]?=some row → RowOrigin c row

theorem origin_fresh {c row} (h : RowOrigin c row) :
    row.writes=true → ∃ i : UInt64, ∃ saved : Local, ∃ current : Val,
      c.old[i.toNat]?=some saved ∧ saved.val=current := by
  intro hw
  obtain ⟨i,bound,prior,p,q,hstep⟩ := h
  generalize hloan : prior.push row = nextLoans at hstep
  cases hstep with
  | computed =>
    have hsize := congrArg Array.size hloan
    simp at hsize
  | admitted ha hroot hskip hslot hl hpath hfinal hfresh hall =>
    have he := congrArg (fun xs : Array ContractLoan => (xs[prior.size]?).map ContractLoan.writes) hloan
    simp [resolvedLoan,makePlaceCall] at he
    have hmode : argumentWrites c i=true := he.symm.trans hw
    obtain ⟨saved,hs,hv⟩ := hfresh hmode
    exact ⟨i,saved,_,hs,hv⟩
#print axioms origin_fresh

theorem trace_invariants {c bound i loans p finalLoans after}
    (h : CallTrace c bound i loans p finalLoans after)
    (hspans : AllSpans p.loan_path loans) (hpair : PairwisePacked p.loan_path loans)
    (horigin : AllOrigins c loans)
    (hsmallPath : after.loan_path.size<2^64) (hsmallLoans : finalLoans.size<2^64) :
    AllSpans after.loan_path finalLoans ∧ PairwisePacked after.loan_path finalLoans ∧ AllOrigins c finalLoans := by
  induction h with
  | done => exact ⟨hspans,hpair,horigin⟩
  | @more i loans p nextLoans q finalLoans after hi step tail ih =>
    have hstep : CallTraceStep c i bound loans p nextLoans q := step
    obtain ⟨⟨pt,hpt⟩,⟨lt,hlt⟩⟩ := trace_extensions tail
    have hqsmall : q.loan_path.size<2^64 := by rw [hpt,Array.size_append] at hsmallPath; omega
    have hnextsmall : nextLoans.size<2^64 := by rw [hlt,Array.size_append] at hsmallLoans; omega
    cases step with
    | computed => exact ih hspans hpair horigin hsmallPath hsmallLoans
    | @admitted q pathState arg root steps slot l current inds rf lf ha hroot hskip hslot hl hpath hfinal hfresh hall =>
      let row := resolvedLoan (makePlaceCall c i bound loans steps slot p)
      have hqp : q.loan_path = p.loan_path ++ inds.toArray := hfinal.trans (resolved_path_append hpath)
      have hpsmall : p.loan_path.size<2^64 := by rw [hqp,Array.size_append] at hqsmall; omega
      have hlsmall : loans.size<2^64 := by simp at hnextsmall; omega
      have hcnt := resolved_path_count hpath (by simp)
      have hrow : SpanValid q.loan_path row := by
        unfold SpanValid row resolvedLoan makePlaceCall
        rw [hqp,Array.size_append]
        simp [Nat.mod_eq_of_lt hpsmall,hcnt]
      have hspans' : AllSpans q.loan_path (loans.push row) := by
        intro j l' hread
        have hj := get_some_in_range (loans.push row) j l' hread
        by_cases heq : j=loans.size
        · subst j
          rw [Array.getElem?_push_size] at hread
          have he : row=l' := Option.some.inj hread
          simpa [he] using hrow
        · have hjlt : j<loans.size := by simp at hj; omega
          rw [Array.getElem?_push_lt hjlt, ← Array.getElem?_eq_getElem hjlt] at hread
          have hv := hspans j l' hread
          unfold SpanValid at hv ⊢
          rw [hqp,Array.size_append]
          omega
      have hpOld : PairwisePacked q.loan_path loans := by
        intro j k hjk left right hleft hright
        rw [hqp]
        exact allowed_extend p.loan_path inds.toArray left right
          (hspans j left hleft) (hspans k right hright) hpsmall (hpair j k hjk left right hleft hright)
      have hpair' : PairwisePacked q.loan_path (loans.push row) := by
        apply pairwise_push q.loan_path loans row hlsmall hpOld
        simpa [hfinal,row] using hall
      have horigin' : AllOrigins c (loans.push row) := by
        intro j l' hread
        have hj := get_some_in_range (loans.push row) j l' hread
        by_cases heq : j=loans.size
        · subst j
          rw [Array.getElem?_push_size] at hread
          have he : row=l' := Option.some.inj hread
          subst l'
          exact ⟨i,bound,loans,p,q,hstep⟩
        · have hjlt : j<loans.size := by simp at hj; omega
          rw [Array.getElem?_push_lt hjlt, ← Array.getElem?_eq_getElem hjlt] at hread
          exact horigin j l' hread
      exact ih hspans' hpair' horigin' hsmallPath hsmallLoans
#print axioms trace_invariants

theorem actual_call_pairwise (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved = some (true,after))
    (hsmallPath : after.loan_path.size<2^64)
    (hsmallRows : ∀ rows : Array ContractLoan, CallTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} rows after → rows.size<2^64) :
    ∃ rows : Array ContractLoan, CallTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} rows after ∧
      AllSpans after.loan_path rows ∧ PairwisePacked after.loan_path rows ∧ AllOrigins c rows := by
  obtain ⟨rows,htrace⟩ := actual_call_trace c fuel p after ha
  exact ⟨rows,htrace,trace_invariants htrace (by simp [AllSpans]) (by simp [PairwisePacked])
    (by simp [AllOrigins]) hsmallPath (hsmallRows rows htrace)⟩
#print axioms actual_call_pairwise
theorem trace_count_bound {c bound i loans p finalLoans after}
    (h : CallTrace c bound i loans p finalLoans after) (hi : i≤bound) :
    finalLoans.size ≤ loans.size + (bound.toNat-i.toNat) := by
  induction h with
  | done hd =>
    omega
  | @more i loans p nextLoans q finalLoans after hlt step tail ih =>
    have hn : i.toNat<bound.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hnext : (i+1).toNat=i.toNat+1 := by
      have hb := bound.toNat_lt
      simp
      omega
    have hi' : i+1≤bound := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsize : nextLoans.size ≤ loans.size+1 := by
      cases step <;> simp
    have hh := ih hi'
    omega
#print axioms trace_count_bound

theorem actual_call_pairwise_bounded_path (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved = some (true,after))
    (hsmallPath : after.loan_path.size<2^64) :
    ∃ rows : Array ContractLoan, CallTrace c c.old.size.toUInt64 0 #[]
      {p with loan_path := #[]} rows after ∧
      AllSpans after.loan_path rows ∧ PairwisePacked after.loan_path rows ∧ AllOrigins c rows := by
  apply actual_call_pairwise c fuel p after ha hsmallPath
  intro rows htrace
  have hcount := trace_count_bound htrace (by simp)
  simp at hcount
  have hb := c.old.size.toUInt64.toNat_lt
  simp at hb
  omega
#print axioms actual_call_pairwise_bounded_path
end Vesper
