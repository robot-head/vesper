import JointModel
namespace VesperAdmissionBridge
open VesperActualAdmission

abbrev MPlace := Vesper.Metatheory.Places.Place
abbrev MMode := Vesper.Metatheory.Places.Mu
abbrev MType := Vesper.Metatheory.Places.Ty

def binaryPlace (r : ContractLoan) (d : Decoded) : MPlace :=
  ⟨.own r.slot.toNat,binaryPath d.words⟩

def borrowRecord (r : ContractLoan) (d : Decoded) (mode : MMode) : Bool × MPlace :=
  (mode == .shr,binaryPlace r d)

-- This is the non-overlap/shared compatibility property used by the
-- manuscript's typed call rule. Binary words and actual borrowed
-- parameter modes matching the write bits are explicit assumptions.
theorem packed_binary_compat {c after r s d e} (hd : DecodeEvidence c after r d)
    (he : DecodeEvidence c after s e) (h : PackedAllowed after.loan_path r s)
    (modeLeft modeRight : MMode)
    (hmLeft : Bool.not (modeLeft == .shr) = r.writes)
    (hmRight : Bool.not (modeRight == .shr) = s.writes)
    (hb : ∀ x∈d.words, x=0 ∨ x=1)
    (hb' : ∀ x∈e.words, x=0 ∨ x=1) :
    Vesper.Metatheory.Places.Compat (borrowRecord r d modeLeft) (borrowRecord s e modeRight) := by
  have ha := decoded_allowed hd he h
  by_cases hs : r.slot=s.slot
  · by_cases hshared : r.writes=false ∧ s.writes=false
    · left
      change (modeLeft == .shr)=true ∧ (modeRight == .shr)=true
      constructor
      · cases hm : (modeLeft == .shr) <;> simp [hm,hshared.1] at hmLeft ⊢
      · cases hm : (modeRight == .shr) <;> simp [hm,hshared.2] at hmRight ⊢
    · right
      right
      intro hovl
      have hprefix : d.words <+: e.words ∨ e.words <+: d.words := by
        have hp : Vesper.UpdateCorrespondence.pathWords (binaryPath d.words)=d.words := binary_path_words d.words hb
        have hq : Vesper.UpdateCorrespondence.pathWords (binaryPath e.words)=e.words := binary_path_words e.words hb'
        rw [← hp,← hq]
        rcases hovl with hpre|hpre
        · exact Or.inl ((Vesper.UpdateCorrespondence.path_prefix _ _).mpr hpre)
        · exact Or.inr ((Vesper.UpdateCorrespondence.path_prefix _ _).mpr hpre)
      have hshare : Vesper.UpdateCorrespondence.SharesLeaf (loanOf r d).place (loanOf s e).place := by
        refine ⟨hs,?_⟩
        rcases hprefix with hpre|hpre
        · exact ⟨e.words,hpre,List.prefix_refl _⟩
        · exact ⟨d.words,List.prefix_refl _,hpre⟩
      exact hshared (ha hshare)
  · right
    left
    intro heq
    have hn : r.slot.toNat=s.slot.toNat := by simpa [borrowRecord,binaryPlace] using heq
    exact hs (UInt64.toNat_inj.mp hn)
#print axioms packed_binary_compat

theorem allCompat_pairwise (xs : List (Bool × MPlace)) :
    Vesper.Metatheory.Places.AllCompat xs ↔ xs.Pairwise Vesper.Metatheory.Places.Compat := by
  induction xs with
  | nil => simp [Vesper.Metatheory.Places.AllCompat]
  | cons x xs ih => simp [Vesper.Metatheory.Places.AllCompat,List.pairwise_cons,← ih]
#print axioms allCompat_pairwise

def borrowRecords (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (modes : Fin rows.size→MMode) : List (Bool × MPlace) :=
  List.ofFn fun i => borrowRecord (rows[i.val]'i.isLt) (ds i) (modes i)

def typedPlaces (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) : List MPlace :=
  List.ofFn fun i => binaryPlace (rows[i.val]'i.isLt) (ds i)

def typedParams (rows : Array ContractLoan) (modes : Fin rows.size→MMode)
    (types : Fin rows.size→MType) : List (MMode × MType) :=
  List.ofFn fun i => (modes i,types i)

theorem borrowRecords_argList (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (modes : Fin rows.size→MMode) (types : Fin rows.size→MType) :
    Vesper.Metatheory.Places.argList [] (typedPlaces rows ds) (typedParams rows modes types) =
      borrowRecords rows ds modes := by
  apply List.ext_getElem
  · simp [Vesper.Metatheory.Places.argList,typedPlaces,typedParams,borrowRecords]
  · intro n h1 h2
    simp [Vesper.Metatheory.Places.argList,typedPlaces,typedParams,borrowRecords,borrowRecord]
#print axioms borrowRecords_argList

theorem decoded_allCompat (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded) (modes : Fin rows.size→MMode) (types : Fin rows.size→MType)
    (hd : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (hmode : ∀ i, Bool.not (modes i == .shr)=(rows[i.val]'i.isLt).writes)
    (hbinary : ∀ i, ∀ w∈(ds i).words, w=0 ∨ w=1) :
    Vesper.Metatheory.Places.AllCompat
      (Vesper.Metatheory.Places.argList [] (typedPlaces rows ds) (typedParams rows modes types)) := by
  rw [borrowRecords_argList,allCompat_pairwise,List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [borrowRecords] at hi hj
  let fi : Fin rows.size := ⟨i,hi⟩
  let fj : Fin rows.size := ⟨j,hj⟩
  have ha := hp i j hij (rows[fi.val]'fi.isLt) (rows[fj.val]'fj.isLt)
    (Array.getElem?_eq_getElem fi.isLt) (Array.getElem?_eq_getElem fj.isLt)
  have hcomp := packed_binary_compat (hd fi) (hd fj) ha (modes fi) (modes fj)
    (hmode fi) (hmode fj) (hbinary fi) (hbinary fj)
  simpa [borrowRecords,fi,fj] using hcomp
#print axioms decoded_allCompat
theorem decoded_borrow_tys (c : CallInput) (after : Prover) (rows : Array ContractLoan)
    (ds : Fin rows.size→Decoded) (modes : Fin rows.size→MMode) (types : Fin rows.size→MType)
    (hd : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (hmode : ∀ i, Bool.not (modes i == .shr)=(rows[i.val]'i.isLt).writes)
    (hbinary : ∀ i, ∀ w∈(ds i).words, w=0 ∨ w=1)
    (program : Vesper.Metatheory.Places.Prog) (G : Vesper.Metatheory.Places.Pcg)
    (f : Nat) (callee : Vesper.Metatheory.Places.Fn)
    (lookup : program[f]?=some callee)
    (noSinks : callee.sinks=[])
    (sig : callee.bors=typedParams rows modes types)
    (borrows : Vesper.Metatheory.Places.BorsOK G (typedPlaces rows ds) callee.bors) :
    Vesper.Metatheory.Places.TyS program G (.call f [] (typedPlaces rows ds)) G := by
  have hcompat := decoded_allCompat c after rows ds modes types hd hp hmode hbinary
  have hcompat' : Vesper.Metatheory.Places.AllCompat
      (Vesper.Metatheory.Places.argList [] (typedPlaces rows ds) callee.bors) := by simpa [sig] using hcompat
  have sinks : Vesper.Metatheory.Places.SinksOK G [] callee.sinks := by simp [Vesper.Metatheory.Places.SinksOK,noSinks]
  have hcall := Vesper.Metatheory.Places.TyS.call lookup sinks borrows hcompat'
  simpa [Vesper.Metatheory.Places.moveSinks,noSinks] using hcall
#print axioms decoded_borrow_tys

-- The typed graph-call argument lists can now use the actual decoded
-- place and supplied field type; versions of mutable fields are genuinely
-- equal by the accepted source guard. Shared saved values remain in
-- DecodeEvidence, while the model FieldArgument uses current for both.
def fieldOf (r : ContractLoan) (d : Decoded) (mode : MMode) (field : MType)
    (result : ModelSnapshot→ModelNode) : Vesper.UpdateCorrespondence.FieldArgument :=
  ⟨r.slot,binaryPath d.words,mode,field,versionOf d.current,result⟩

theorem fieldOf_source (r : ContractLoan) (d : Decoded) (mode : MMode) (field : MType)
    (result : ModelSnapshot→ModelNode) :
    (fieldOf r d mode field result).source=binaryPlace r d := rfl
#print axioms fieldOf_source

theorem fieldOf_mutable_loan {c after r d} (hd : DecodeEvidence c after r d)
    (mode : MMode) (field : MType) (result : ModelSnapshot→ModelNode)
    (hw : r.writes=true) (hmode : Bool.not (mode==.shr)=r.writes)
    (hbinary : ∀ w∈d.words,w=0 ∨ w=1) :
    (fieldOf r d mode field result).loan=loanOf r d := by
  have hf := hd.2.2.2 hw
  have hshr : (mode==.shr)=false := by cases h : (mode==.shr) <;> simp [h,hw] at hmode ⊢
  simp [fieldOf,Vesper.UpdateCorrespondence.FieldArgument.loan,loanOf,
    binary_path_words d.words hbinary,hshr,hw,hf]
#print axioms fieldOf_mutable_loan
end VesperAdmissionBridge
