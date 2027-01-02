import Invariant
import UpdateCorrespondence

namespace VesperAdmissionBridge
open VesperActualAdmission

abbrev UVersion := Vesper.UpdateCorrespondence.Version
abbrev ULoan := Vesper.UpdateCorrespondence.Loan
abbrev USlice := Vesper.UpdateCorrespondence.Slice
abbrev UActual := Vesper.UpdateCorrespondence.Actual
abbrev URow := Vesper.UpdateCorrespondence.Row

def FinalOrigin (c : CallInput) (bound : UInt64) (after : Prover) (row : ContractLoan) : Prop :=
  ∃ i : UInt64, ∃ prior : Array ContractLoan, ∃ p q : Prover,
    i < bound ∧ CallTraceStep c i bound prior p (prior.push row) q ∧ PathExtension q after

def AllFinalOrigins (c : CallInput) (bound : UInt64) (after : Prover)
    (loans : Array ContractLoan) : Prop :=
  ∀ j : Nat, ∀ row : ContractLoan, loans[j]?=some row → FinalOrigin c bound after row

theorem trace_final_origins {c bound i loans p finalLoans after}
    (h : CallTrace c bound i loans p finalLoans after)
    (initial : AllFinalOrigins c bound after loans) :
    AllFinalOrigins c bound after finalLoans := by
  induction h with
  | done => exact initial
  | @more i loans p nextLoans q finalLoans after hi step tail ih =>
    have hstep := step
    have hsuffix := (trace_extensions tail).1
    cases step with
    | computed => exact ih initial
    | @admitted q pathState arg root steps slot l current inds rf lf ha hroot hskip hslot hl hpath hfinal hfresh hall =>
      let row := resolvedLoan (makePlaceCall c i bound loans steps slot p)
      apply ih
      intro j r hread
      have hj := get_some_in_range (loans.push row) j r hread
      by_cases he : j=loans.size
      · subst j
        rw [Array.getElem?_push_size] at hread
        have heq : row=r := Option.some.inj hread
        subst r
        exact ⟨i,loans,p,q,hi,hstep,hsuffix⟩
      · have hjlt : j<loans.size := by simp at hj; omega
        rw [Array.getElem?_push_lt hjlt,← Array.getElem?_eq_getElem hjlt] at hread
        exact initial j r hread
#print axioms trace_final_origins

def versionOf (v : Val) : UVersion := ⟨v.kind,v.width,v.at⟩
def spanOf (r : ContractLoan) : USlice := ⟨r.first,r.count⟩

structure Decoded where
  words : List UInt64
  saved : Val
  current : Val
  argument : UInt64

def loanOf (r : ContractLoan) (d : Decoded) : ULoan :=
  ⟨⟨r.slot,d.words⟩,r.writes,versionOf d.saved,versionOf d.current⟩

-- This relation names source evidence explicitly, including the actual
-- selected local, root/step sequence and final path trace. No arbitrary
-- model version or ordinal list may be substituted.
def DecodeEvidence (c : CallInput) (after : Prover) (r : ContractLoan) (d : Decoded) : Prop :=
  (∃ saved : Local, c.old[d.argument.toNat]?=some saved ∧ saved.val=d.saved) ∧
  (∃ prior : Array ContractLoan, ∃ p pathState : Prover, ∃ arg : ArgNode,
    ∃ root : UInt32, ∃ steps : Array Step, ∃ slot : UInt64, ∃ binding : Local,
    ∃ rf lf : Nat,
      c.args[d.argument.toNat]?=some arg ∧
      «place_root$fuel» (m := Option) rf c.ast arg.expr #[]=some (root,steps) ∧
      «lookup$fuel» (m := Option) lf c.frame.locals root=some slot ∧
      c.frame.locals[slot.toNat]?=some binding ∧
      ResolvedPath steps steps.size.toUInt64 0 p binding.val d.words pathState d.current ∧
      r=resolvedLoan (makePlaceCall c d.argument c.old.size.toUInt64 prior steps slot p)) ∧
  Vesper.UpdateCorrespondence.Stored after.loan_path.toList (spanOf r) d.words ∧
  (r.writes=true → d.saved=d.current)

theorem decoded_origin (c : CallInput) (after : Prover) (r : ContractLoan)
    (h : FinalOrigin c c.old.size.toUInt64 after r)
    (hsmall : after.loan_path.size<2^64) : ∃ d : Decoded, DecodeEvidence c after r d := by
  obtain ⟨i,prior,p,q,hi,hstep,⟨suffix,hafter⟩⟩ := h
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
    refine ⟨⟨inds,saved.val,current,i⟩,⟨saved,hs,rfl⟩,?_,?_,?_⟩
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
#print axioms decoded_origin

theorem decoded_fresh {c after r d} (h : DecodeEvidence c after r d) :
    Vesper.UpdateCorrespondence.Fresh (loanOf r d) := by
  intro hw
  exact congrArg versionOf (h.2.2.2 hw)
#print axioms decoded_fresh

-- Common prefix in the model is a genuine shared list prefix. For a
-- bounded stored row with common ordinal position, actual pool reads agree.
theorem prefix_word_equal {xs ys leaf : List UInt64}
    (hx : xs <+: leaf) (hy : ys <+: leaf) (j : Nat)
    (hxj : j < xs.length) (hyj : j < ys.length) :
    xs[j]? = ys[j]? := by
  obtain ⟨xTail,hx⟩ := hx
  obtain ⟨yTail,hy⟩ := hy
  have hx' : leaf[j]? = xs[j]? := by rw [← hx,List.getElem?_append_left hxj]
  have hy' : leaf[j]? = ys[j]? := by rw [← hy,List.getElem?_append_left hyj]
  exact hx'.symm.trans hy'
#print axioms prefix_word_equal

theorem decoded_allowed {c after r s d e} (hd : DecodeEvidence c after r d)
    (he : DecodeEvidence c after s e)
    (h : PackedAllowed after.loan_path r s) :
    Vesper.UpdateCorrespondence.Allowed (loanOf r d) (loanOf s e) := by
  intro share
  obtain ⟨hs,leaf,hp,hq⟩ := share
  have hslot : r.slot=s.slot := hs
  apply h hslot
  intro i hi hj
  have hl := hd.2.2.1
  have hr := he.2.2.1
  have hlen (row : ContractLoan) (words : List UInt64)
      (h : Vesper.UpdateCorrespondence.Stored after.loan_path.toList (spanOf row) words) :
      words.length=row.count.toNat := by
    obtain ⟨_,_,_,_,len,_⟩ := h
    exact len
  have hil : i.toNat<d.words.length := by rw [hlen r d.words hl]; exact UInt64.lt_iff_toNat_lt.mp hi
  have hir : i.toNat<e.words.length := by rw [hlen s e.words hr]; exact UInt64.lt_iff_toNat_lt.mp hj
  have hleft := Vesper.UpdateCorrespondence.stored_word hl i.toNat hil
  have hright := Vesper.UpdateCorrespondence.stored_word hr i.toNat hir
  have heq := prefix_word_equal hp hq i.toNat hil hir
  change d.words[i.toNat]? = e.words[i.toNat]? at heq
  rw [List.getElem?_eq_getElem hil,List.getElem?_eq_getElem hir] at heq
  simpa [Vesper.UpdateCorrespondence.poolRead,spanOf,UInt64.toNat_add] using hleft.trans (heq.trans hright.symm)
#print axioms decoded_allowed

end VesperAdmissionBridge
