import Pools
import JointTyped
namespace VesperAdmissionBridge
open VesperActualAdmission

-- This extends the exact source witness already used by the main model.
-- The root/caller slot and old snapshot are identical witnesses, not a
-- separately supplied model proof.
def PoolDecodeEvidence (c : CallInput) (after : Prover) (r : ContractLoan) (d : Decoded) : Prop :=
  (∃ saved : Local, c.old[d.argument.toNat]?=some saved ∧ saved.val=d.saved) ∧
  (∃ prior : Array ContractLoan, ∃ p pathState : Prover, ∃ arg : ArgNode,
    ∃ root : UInt32, ∃ steps : Array Step, ∃ slot : UInt64, ∃ binding : Local,
    ∃ rf lf : Nat,
      c.args[d.argument.toNat]?=some arg ∧
      «place_root$fuel» (m := Option) rf c.ast arg.expr #[]=some (root,steps) ∧
      «lookup$fuel» (m := Option) lf c.frame.locals root=some slot ∧
      c.frame.locals[slot.toNat]?=some binding ∧
      ResolvedPath steps steps.size.toUInt64 0 p binding.val d.words pathState d.current ∧
      r=resolvedLoan (makePlaceCall c d.argument c.old.size.toUInt64 prior steps slot p) ∧
      SamePools p after ∧ SamePools pathState after ∧ OrdinalPath after binding.val d.words d.current) ∧
  Vesper.UpdateCorrespondence.Stored after.loan_path.toList (spanOf r) d.words ∧
  (r.writes=true → d.saved=d.current)


theorem decoded_pool_origin (c : CallInput) (after : Prover) (r : ContractLoan)
    (h : FinalPoolOrigin c c.old.size.toUInt64 after r)
    (hsmall : after.loan_path.size<2^64) : ∃ d : Decoded, PoolDecodeEvidence c after r d := by
  obtain ⟨i,prior,p,q,hi,hstep,⟨suffix,hafter⟩,hpools⟩ := h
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
    · exact ⟨prior,p,pathState,arg,root,steps,slot,binding,rf,lf,ha,hroot,hslot,hl,hpath,hrow,hpools,(resolved_path_pools hpath).symm.trans hpools,resolved_path_fixed_pool hpath after hpools⟩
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
#print axioms decoded_pool_origin

theorem pool_decode_erases {c after r d} (h : PoolDecodeEvidence c after r d) :
    DecodeEvidence c after r d := by
  obtain ⟨hold,⟨prior,p,pathState,arg,root,steps,slot,binding,rf,lf,ha,hroot,hslot,hl,hpath,hrow,_,_,_⟩,hstored,hfresh⟩ := h
  exact ⟨hold,⟨prior,p,pathState,arg,root,steps,slot,binding,rf,lf,ha,hroot,hslot,hl,hpath,hrow⟩,hstored,hfresh⟩
#print axioms pool_decode_erases

theorem pool_decoded_fixed_path {c after r d} (h : PoolDecodeEvidence c after r d) :
    ∃ binding : Local, c.frame.locals[r.slot.toNat]?=some binding ∧
      OrdinalPath after binding.val d.words d.current := by
  obtain ⟨_,⟨prior,p,pathState,arg,root,steps,slot,binding,rf,lf,ha,hroot,hslot,hl,hpath,hrow,_,_,hfixed⟩,_,_⟩ := h
  refine ⟨binding,?_,hfixed⟩
  simpa [hrow,resolvedLoan,makePlaceCall] using hl
#print axioms pool_decoded_fixed_path

noncomputable def poolDecodeAt (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (origin : AllFinalPoolOrigins c c.old.size.toUInt64 after rows)
    (hsmall : after.loan_path.size<2^64) (i : Fin rows.size) : Decoded :=
  Classical.choose (decoded_pool_origin c after (rows[i.val]'i.isLt)
    (origin i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)

theorem poolDecodeAt_spec (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (origin : AllFinalPoolOrigins c c.old.size.toUInt64 after rows)
    (hsmall : after.loan_path.size<2^64) (i : Fin rows.size) :
    PoolDecodeEvidence c after (rows[i.val]'i.isLt) (poolDecodeAt c after rows origin hsmall i) :=
  Classical.choose_spec (decoded_pool_origin c after (rows[i.val]'i.isLt)
    (origin i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)
#print axioms poolDecodeAt_spec

theorem source_call_model_pool_admission (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after))
    (hsmall : after.loan_path.size<2^64) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      CallPoolTrace c c.old.size.toUInt64 0 #[] {p with loan_path:=#[]} rows after ∧
      SamePools p after ∧
      (∀ i, PoolDecodeEvidence c after (rows[i.val]'i.isLt) (ds i)) ∧
      PairwisePacked after.loan_path rows ∧
      Vesper.UpdateCorrespondence.checked (loansOf rows ds)=true ∧
      (∀ address : Fin rows.size→Nat, ∀ result : Fin rows.size→ModelSnapshot→ModelNode,
        Vesper.UpdateCorrespondence.storedRows after.loan_path.toList (rowsOf rows ds address result) ∧
        Vesper.UpdateCorrespondence.checkSlices after.loan_path.toList [] (rowsOf rows ds address result)=true) := by
  obtain ⟨rows,htrace,hpool,_,hp,horigin⟩ := actual_call_pool_pairwise c fuel p after ha hsmall
  let ds := poolDecodeAt c after rows horigin hsmall
  have hd : ∀ i, PoolDecodeEvidence c after (rows[i.val]'i.isLt) (ds i) := poolDecodeAt_spec c after rows horigin hsmall
  have he : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i) := fun i => pool_decode_erases (hd i)
  exact ⟨rows,ds,htrace,hpool,hd,hp,decoded_loans_checked c after rows ds he hp,
    fun address result => ⟨decoded_rows_stored c after rows ds he address result,
      decoded_rows_check c after rows ds he hp address result⟩⟩
#print axioms source_call_model_pool_admission

-- The actual source ordinal path is readable in the same initial pool as
-- the final pool. A separate model relation can consume this exact trace;
-- no physical graph address or shape witness is constructed here.
theorem ordinal_path_transfer {p q : Prover} (hp : SamePools p q) {v inds current}
    (h : OrdinalPath p v inds current) : OrdinalPath q v inds current := by
  induction h with
  | done => exact .done _
  | @more v idx rest w known tail ih =>
    have hkid := same_pool_kid hp v idx
    rw [hkid] at known ih
    exact .more known ih
#print axioms ordinal_path_transfer

theorem pool_decoded_entry_path {c before after r d} (hpool : SamePools before after)
    (h : PoolDecodeEvidence c after r d) :
    ∃ binding : Local, c.frame.locals[r.slot.toNat]?=some binding ∧
      OrdinalPath before binding.val d.words d.current := by
  obtain ⟨binding,hl,hpath⟩ := pool_decoded_fixed_path h
  exact ⟨binding,hl,ordinal_path_transfer hpool.symm hpath⟩
#print axioms pool_decoded_entry_path
end VesperAdmissionBridge
