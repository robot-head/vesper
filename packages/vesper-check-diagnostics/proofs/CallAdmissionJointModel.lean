import JointOrigin

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.UpdateCorrespondence (Stored Allowed Fresh checked check_iff pooled_loans storedRows checkSlices certified)
abbrev ModelNode := Vesper.StrongUpdate.Graph.Node
abbrev ModelSnapshot := Vesper.UpdateCorrespondence.Snapshot

noncomputable def decodeAt (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (origin : AllFinalOrigins c c.old.size.toUInt64 after rows)
    (hsmall : after.loan_path.size<2^64) (i : Fin rows.size) : Decoded :=
  Classical.choose (decoded_origin c after (rows[i.val]'i.isLt)
    (origin i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)

theorem decodeAt_spec (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (origin : AllFinalOrigins c c.old.size.toUInt64 after rows)
    (hsmall : after.loan_path.size<2^64) (i : Fin rows.size) :
    DecodeEvidence c after (rows[i.val]'i.isLt) (decodeAt c after rows origin hsmall i) :=
  Classical.choose_spec (decoded_origin c after (rows[i.val]'i.isLt)
    (origin i.val _ (Array.getElem?_eq_getElem i.isLt)) hsmall)
#print axioms decodeAt_spec

def loansOf (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) : List ULoan :=
  List.ofFn fun i => loanOf (rows[i.val]'i.isLt) (ds i)

def rowsOf (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (address : Fin rows.size→Nat) (result : Fin rows.size→ModelSnapshot→ModelNode) : List URow :=
  List.ofFn fun i =>
    (spanOf (rows[i.val]'i.isLt),⟨loanOf (rows[i.val]'i.isLt) (ds i),address i,result i⟩)

theorem decoded_loans_checked (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded)
    (h : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows) :
    checked (loansOf rows ds) = true := by
  apply (check_iff _).mpr
  constructor
  · intro loan hl
    unfold loansOf at hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i,rfl⟩ := hl
    exact decoded_fresh (h i)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [loansOf] at hi hj
    let fi : Fin rows.size := ⟨i,hi⟩
    let fj : Fin rows.size := ⟨j,hj⟩
    have ha := hp i j hij (rows[fi.val]'fi.isLt) (rows[fj.val]'fj.isLt)
      (Array.getElem?_eq_getElem fi.isLt) (Array.getElem?_eq_getElem fj.isLt)
    have hallowed := decoded_allowed (h fi) (h fj) ha
    simpa [loansOf,fi,fj] using hallowed
#print axioms decoded_loans_checked

theorem decoded_rows_stored (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded)
    (h : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (address : Fin rows.size→Nat) (result : Fin rows.size→ModelSnapshot→ModelNode) :
    storedRows after.loan_path.toList (rowsOf rows ds address result) := by
  intro row hr
  unfold rowsOf at hr
  rw [List.mem_ofFn] at hr
  obtain ⟨i,rfl⟩ := hr
  exact (h i).2.2.1
#print axioms decoded_rows_stored

theorem rowsOf_loans (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (address : Fin rows.size→Nat) (result : Fin rows.size→ModelSnapshot→ModelNode) :
    ((rowsOf rows ds address result).map Prod.snd).map Vesper.UpdateCorrespondence.Actual.loan =
      loansOf rows ds := by
  simp only [rowsOf,loansOf,List.map_ofFn]
  rfl
#print axioms rowsOf_loans

theorem decoded_rows_check (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded)
    (h : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (address : Fin rows.size→Nat) (result : Fin rows.size→ModelSnapshot→ModelNode) :
    checkSlices after.loan_path.toList [] (rowsOf rows ds address result) = true := by
  rw [pooled_loans _ _ (decoded_rows_stored c after rows ds h address result),rowsOf_loans]
  exact decoded_loans_checked c after rows ds h hp
#print axioms decoded_rows_check

-- Address and result callbacks are supplied parameters, not invented
-- witnesses. Admission is independent of them. Graph certificate
-- availability remains the actual model verifyLoan predicate.
theorem decoded_certificate_iff (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded)
    (h : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (address : Fin rows.size→Nat) (result : Fin rows.size→ModelSnapshot→ModelNode)
    (env : Vesper.UpdateCorrespondence.Environment) (heap : Vesper.StrongUpdate.Graph.Store) :
    certified env heap after.loan_path.toList (rowsOf rows ds address result) = true ↔
    ∀ row ∈ rowsOf rows ds address result, Vesper.UpdateCorrespondence.verifyLoan env heap row.2 = true := by
  simp [certified,decoded_rows_check c after rows ds h hp address result,List.all_eq_true]
#print axioms decoded_certificate_iff

theorem source_call_model_admission (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m := Option) fuel c.ast p c.frame c.args c.old c.moved = some (true,after))
    (hsmall : after.loan_path.size<2^64) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      CallTrace c c.old.size.toUInt64 0 #[] {p with loan_path:=#[]} rows after ∧
      (∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i)) ∧
      PairwisePacked after.loan_path rows ∧
      checked (loansOf rows ds)=true ∧
      (∀ address : Fin rows.size→Nat, ∀ result : Fin rows.size→ModelSnapshot→ModelNode,
        storedRows after.loan_path.toList (rowsOf rows ds address result) ∧
        checkSlices after.loan_path.toList [] (rowsOf rows ds address result)=true) := by
  obtain ⟨rows,htrace,_,hp,_⟩ := actual_call_pairwise_bounded_path c fuel p after ha hsmall
  have horigin := trace_final_origins htrace (by simp [AllFinalOrigins])
  let ds := decodeAt c after rows horigin hsmall
  have hd : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i) := decodeAt_spec c after rows horigin hsmall
  exact ⟨rows,ds,htrace,hd,hp,decoded_loans_checked c after rows ds hd hp,
    fun address result => ⟨decoded_rows_stored c after rows ds hd address result,
      decoded_rows_check c after rows ds hd hp address result⟩⟩
#print axioms source_call_model_admission

abbrev BinaryPath := Vesper.Metatheory.Places.Path

def binaryPath (words : List UInt64) : BinaryPath := words.map fun x => x==1

theorem binary_path_words (words : List UInt64)
    (h : ∀ x ∈ words, x=0 ∨ x=1) :
    Vesper.UpdateCorrespondence.pathWords (binaryPath words)=words := by
  induction words with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y∈xs, y=0 ∨ y=1 := fun y hy => h y (by simp [hy])
    have hcons : Vesper.UpdateCorrespondence.pathWords (binaryPath (x::xs)) =
        (if x == 1 then 1 else 0) :: Vesper.UpdateCorrespondence.pathWords (binaryPath xs) := rfl
    rw [hcons,ih ht]
    rcases hx with rfl|rfl <;> rfl
#print axioms binary_path_words

-- The binary projection and same-root relation are explicit: the raw
-- checker supports n-ary ordinals too, which cannot be silently encoded
-- as a Bool field path. Field types and borrowed modes remain external.
theorem binary_mutable_disjoint {c after r s d e}
    (hd : DecodeEvidence c after r d) (he : DecodeEvidence c after s e)
    (ha : PackedAllowed after.loan_path r s)
    (hs : r.slot=s.slot) (hr : r.writes=true) (hw : s.writes=true)
    (hb : ∀ x∈d.words, x=0 ∨ x=1) (hb' : ∀ x∈e.words, x=0 ∨ x=1) :
    ¬ Vesper.Metatheory.Places.Ovl (binaryPath d.words) (binaryPath e.words) := by
  have hall := decoded_allowed hd he ha
  have hsep := (Vesper.UpdateCorrespondence.separate_iff _ _).mpr hall
  have h1 : Vesper.UpdateCorrespondence.swapLoan r.slot (binaryPath d.words) (versionOf d.saved) (versionOf d.current)=loanOf r d := by
    simp [Vesper.UpdateCorrespondence.swapLoan,loanOf,hr,binary_path_words d.words hb]
  have h2 : Vesper.UpdateCorrespondence.swapLoan r.slot (binaryPath e.words) (versionOf e.saved) (versionOf e.current)=loanOf s e := by
    simp [Vesper.UpdateCorrespondence.swapLoan,loanOf,hs,hw,binary_path_words e.words hb']
  rw [← h1,← h2] at hsep
  exact (Vesper.UpdateCorrespondence.typed_separation _ _ _ _ _ _ _).mp hsep
#print axioms binary_mutable_disjoint

end VesperAdmissionBridge
