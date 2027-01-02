import ArenaAdmission
import JointTyped

namespace VesperAdmissionBridge
open VesperActualAdmission
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def ArenaFinalOrigin (c : CallInput) (bound : UInt64) (base after : Prover) (row : ContractLoan) : Prop :=
  ∃ i : UInt64, ∃ prior : Array ContractLoan, ∃ p q : Prover,
    i < bound ∧ ArenaEq base p ∧
    CallTraceStep c i bound prior p (prior.push row) q ∧ PathExtension q after

def AllArenaFinalOrigins (c : CallInput) (bound : UInt64) (base after : Prover)
    (loans : Array ContractLoan) : Prop :=
  ∀ j : Nat, ∀ row : ContractLoan, loans[j]?=some row → ArenaFinalOrigin c bound base after row

theorem arena_trace_origins {c bound i loans p finalLoans after base}
    (h : ArenaTrace c bound i loans p finalLoans after)
    (stable : ArenaEq base p)
    (initial : AllArenaFinalOrigins c bound base after loans) :
    AllArenaFinalOrigins c bound base after finalLoans := by
  induction h with
  | done => exact initial
  | @more i loans p nextLoans q finalLoans after hi step eqArena tail ih =>
    have hstep := step
    have hsuffix := (trace_extensions (arena_trace_original tail)).1
    have nextStable := arena_trans stable eqArena
    cases step with
    | computed => exact ih nextStable initial
    | @admitted q pathState arg root steps slot l current inds rf lf ha hroot hskip hslot hl hpath hfinal hfresh hall =>
      let row := resolvedLoan (makePlaceCall c i bound loans steps slot p)
      apply ih nextStable
      intro j r hread
      have hj := get_some_in_range (loans.push row) j r hread
      by_cases he : j=loans.size
      · subst j
        rw [Array.getElem?_push_size] at hread
        have heq : row=r := Option.some.inj hread
        subst r
        exact ⟨i,loans,p,q,hi,stable,hstep,hsuffix⟩
      · have hjlt : j<loans.size := by simp at hj; omega
        rw [Array.getElem?_push_lt hjlt,← Array.getElem?_eq_getElem hjlt] at hread
        exact initial j r hread

def ArenaDecodeEvidence (c : CallInput) (base after : Prover) (r : ContractLoan) (d : Decoded) : Prop :=
  DecodeEvidence c after r d ∧
  ∃ p pathState : Prover, ∃ steps : Array Step, ∃ binding : Local,
    ArenaEq base p ∧ c.frame.locals[r.slot.toNat]?=some binding ∧
    ResolvedPath steps steps.size.toUInt64 0 p binding.val d.words pathState d.current

theorem arena_decoded_origin (c : CallInput) (base after : Prover) (r : ContractLoan)
    (h : ArenaFinalOrigin c c.old.size.toUInt64 base after r)
    (hsmall : after.loan_path.size<2^64) : ∃ d : Decoded, ArenaDecodeEvidence c base after r d := by
  obtain ⟨i,prior,p,q,hi,stable,hstep,⟨suffix,hafter⟩⟩ := h
  have hin : i.toNat<c.old.size := by
    have hword := UInt64.lt_iff_toNat_lt.mp hi
    simp at hword
    have hmod := Nat.mod_le c.old.size 18446744073709551616
    omega
  let saved := c.old[i.toNat]'hin
  have hs : c.old[i.toNat]?=some saved := Array.getElem?_eq_getElem hin
  generalize hloan : prior.push r=nextLoans at hstep
  cases hstep with
  | computed =>
    have he := congrArg Array.size hloan
    simp at he
  | @admitted q' pathState arg root steps slot binding current inds rf lf ha hroot hskip hslot hl hpath hfinal hfresh hall =>
    have hrow : r=resolvedLoan (makePlaceCall c i c.old.size.toUInt64 prior steps slot p) := by
      have he := congrArg (fun xs : Array ContractLoan => xs[prior.size]?) hloan
      simp at he
      exact he
    have hp := resolved_path_append hpath
    have hpool : after.loan_path=(p.loan_path++inds.toArray)++suffix := by rw [hafter,hfinal,hp]
    have hpsmall : p.loan_path.size<2^64 := by rw [hpool,Array.size_append,Array.size_append] at hsmall; omega
    have hcnt := resolved_path_count hpath (by simp)
    refine ⟨⟨inds,saved.val,current,i⟩,⟨⟨saved,hs,rfl⟩,?_,?_,?_⟩,?_⟩
    · exact ⟨prior,p,pathState,arg,root,steps,slot,binding,rf,lf,ha,hroot,hslot,hl,hpath,hrow⟩
    · refine ⟨p.loan_path.toList,suffix.toList,?_,?_,?_,?_⟩
      · simp [hpool]
      · simp [spanOf,hrow,resolvedLoan,makePlaceCall,Nat.mod_eq_of_lt hpsmall]
      · simpa [spanOf,hrow,resolvedLoan,makePlaceCall] using hcnt
      · simpa [UInt64.size] using Nat.le_of_lt hsmall
    · intro hw
      have hmode : argumentWrites c i=true := by simpa [hrow,resolvedLoan,makePlaceCall] using hw
      obtain ⟨s,hs',hval⟩ := hfresh hmode
      have he : saved=s := Option.some.inj (hs.symm.trans hs')
      simpa [he] using hval
    · refine ⟨p,pathState,steps,binding,stable,?_,hpath⟩
      simpa [hrow,resolvedLoan,makePlaceCall] using hl

noncomputable def arenaDecodeAt (c : CallInput) (base after : Prover) (rows : Array ContractLoan)
    (origins : AllArenaFinalOrigins c c.old.size.toUInt64 base after rows)
    (hsmall : after.loan_path.size<2^64) (i : Fin rows.size) : Decoded :=
  Classical.choose (arena_decoded_origin c base after (rows[i.val]'i.isLt)
    (origins i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)

theorem actual_call_arena_admission (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m:=Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after))
    (hsmall : after.loan_path.size<2^64) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      ArenaTrace c c.old.size.toUInt64 0 #[] {p with loan_path:=#[]} rows after ∧
      ArenaEq p after ∧
      (∀ i, ArenaDecodeEvidence c p after (rows[i.val]'i.isLt) (ds i)) ∧
      PairwisePacked after.loan_path rows ∧
      Vesper.UpdateCorrespondence.checked (loansOf rows ds)=true := by
  obtain ⟨rows,trace,stable⟩ := actual_call_arena_trace c fuel p after ha
  have original:=arena_trace_original trace
  have count:=trace_count_bound original (by simp)
  have rowSmall : rows.size<2^64 := by
    have bound:=c.old.size.toUInt64.toNat_lt
    simp at count
    omega
  obtain ⟨_,pair,_⟩:=trace_invariants original (by simp [AllSpans]) (by simp [PairwisePacked])
      (by simp [AllOrigins]) hsmall rowSmall
  have origins:=arena_trace_origins (base:=p) trace (show ArenaEq p {p with loan_path:=#[]} from ⟨rfl,rfl,rfl,rfl⟩)
    (by simp [AllArenaFinalOrigins])
  let ds:=arenaDecodeAt c p after rows origins hsmall
  have hd : ∀ i, ArenaDecodeEvidence c p after (rows[i.val]'i.isLt) (ds i) :=
    fun i => Classical.choose_spec (arena_decoded_origin c p after (rows[i.val]'i.isLt)
      (origins i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)
  exact ⟨rows,ds,trace,stable,hd,pair,decoded_loans_checked c after rows ds (fun i=>(hd i).1) pair⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.arena_trace_origins
#print axioms VesperAdmissionBridge.arena_decoded_origin
#print axioms VesperAdmissionBridge.actual_call_arena_admission
