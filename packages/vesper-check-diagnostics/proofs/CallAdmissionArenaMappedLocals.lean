import ArenaMappedRead
namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Pcg Prog FrameOK StackOK rd VT Pre Ovl Compat AllCompat BorsOK)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- Lexical association of the source locals to actual model root
-- places, before resolving any call argument. A borrow root can
-- resolve to an older owner and a prefix. Distinct live source roots
-- map to distinct logical model roots, never assumed physical roots.
structure MappedSourceLocals (c : CallInput) (base : Prover)
    (scalar : Val→Nat→Prop) (vacant : Val→Prop)
    (pre : List RuntimeFrame) (fr : RuntimeFrame) where
  placeFor : UInt64→Place
  rootInjective : ∀ (i j : UInt64) (a b : Local),
    c.frame.locals[i.toNat]?=some a → c.frame.locals[j.toNat]?=some b →
    (placeFor i).root=(placeFor j).root → i=j
  initial : ∀ (i : UInt64) (binding : Local), c.frame.locals[i.toNat]?=some binding →
    PartialDescriptorTree base scalar vacant binding.val (rd pre fr (placeFor i))

def mappedPlace {c base scalar vacant pre fr} (m : MappedSourceLocals c base scalar vacant pre fr)
    (r : ContractLoan) (d : Decoded) : Place :=
  ⟨(m.placeFor r.slot).root,(m.placeFor r.slot).path++binaryPath d.words⟩

def decodedMode (r : ContractLoan) : Mu := if r.writes then .mut else .shr

theorem decoded_mode_bit (r : ContractLoan) :
    Bool.not (decodedMode r == .shr)=r.writes := by
  cases h:r.writes <;> simp [decodedMode,h]

theorem decoded_mode_mut (r : ContractLoan) :
    decodedMode r=.mut ↔ r.writes=true := by
  cases h:r.writes <;> simp [decodedMode,h]

theorem rd_append_mapped (pre : List RuntimeFrame) (fr : RuntimeFrame) (p : Place) (path : BinaryPath) :
    rd pre fr ⟨p.root,p.path++path⟩ = (rd pre fr p).at path := by
  rcases p with ⟨root,path0⟩
  cases root with
  | own => simp [rd,Vesper.Metatheory.Places.at_append]
  | bor b =>
    simp only [rd]
    cases h:fr.slots[b]? with
    | none => simp [Vesper.Metatheory.Places.undef_at]
    | some loc => simp [Vesper.Metatheory.Places.at_append]

theorem mapped_descriptor_current {c base after r d scalar vacant pre fr}
    (hd : ArenaDecodeEvidence c base after r d)
    (mapping : MappedSourceLocals c base scalar vacant pre fr) :
    (∀ w∈d.words, w=0 ∨ w=1) ∧
    PartialDescriptorTree base scalar vacant d.current (rd pre fr (mappedPlace mapping r d)) ∧
    (r.writes=true → PartialDescriptorTree base scalar vacant d.saved (rd pre fr (mappedPlace mapping r d))) := by
  obtain ⟨binary,current,saved⟩:=decoded_partial_value hd (rd pre fr (mapping.placeFor r.slot))
    (fun binding localRead=>mapping.initial r.slot binding localRead)
  unfold mappedPlace
  rw [rd_append_mapped]
  exact ⟨binary,current,saved⟩

theorem partial_scalar_typed {base scalar vacant desc value}
    (rep : PartialDescriptorTree base scalar vacant desc value)
    (known : desc.kind≠5) (scalarKind : desc.kind≠7) : VT value .nat := by
  cases rep with
  | atom => trivial
  | moved unknown evidence => exact False.elim (known unknown)
  | pair product width left right => exact False.elim (scalarKind product)

-- For a source scalar row the model PCG's selected read is a consequence
-- of the actual descriptor path and the real typed frame; it is not a
-- supplied typed argument row. Writability is still the explicit
-- source-local mode/authority alignment.
theorem mapped_scalar_read {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G)
    {c base after r d scalar vacant}
    (hd : ArenaDecodeEvidence c base after r d)
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (known : d.current.kind≠5) (scalarKind : d.current.kind≠7) :
    G.read (mappedPlace mapping r d)=some .nat := by
  exact model_read_converse frame (partial_scalar_typed (mapped_descriptor_current hd mapping).2.1 known scalarKind)

theorem mapped_writable {G : Pcg} {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (r : ContractLoan) (d : Decoded)
    (writable : G.Writable (mapping.placeFor r.slot)) : G.Writable (mappedPlace mapping r d) := by
  cases h:mapping.placeFor r.slot with
  | mk root path =>
    cases root <;> simp [mappedPlace,h,Pcg.Writable] at writable ⊢
    exact writable

theorem pre_common_cancel (prePath a b : BinaryPath) :
    Pre (prePath++a) (prePath++b) ↔ Pre a b := by
  induction prePath with
  | nil => simp
  | cons x xs ih => simp [Pre,ih]

-- Binary source rows carry actual logical permission. Distinct source
-- slots map to distinct logical roots; common mapped prefixes cancel.
theorem mapped_actual_compat {c base after r s d e scalar vacant pre fr}
    (hd : ArenaDecodeEvidence c base after r d) (he : ArenaDecodeEvidence c base after s e)
    (pair : PackedAllowed after.loan_path r s)
    (mapping : MappedSourceLocals c base scalar vacant pre fr) :
    Compat (decodedMode r == .shr,mappedPlace mapping r d)
      (decodedMode s == .shr,mappedPlace mapping s e) := by
  have bd := (mapped_descriptor_current hd mapping).1
  have be := (mapped_descriptor_current he mapping).1
  have compat:=packed_binary_compat hd.1 he.1 pair (decodedMode r) (decodedMode s)
      (decoded_mode_bit r) (decoded_mode_bit s) bd be
  rcases compat with both|disjoint
  · exact .inl both
  · right
    unfold Vesper.Metatheory.Places.Place.Disj at *
    by_cases same : r.slot=s.slot
    · right
      intro overlap
      have rawSame : (binaryPlace r d).root=(binaryPlace s e).root := by simp [binaryPlace,same]
      have noOverlap : ¬Ovl (binaryPath d.words) (binaryPath e.words) := by
        rcases disjoint with notRoot|notPath
        · exact False.elim (notRoot rawSame)
        · exact notPath
      have origOverlap : Ovl (binaryPath d.words) (binaryPath e.words) := by
        rcases overlap with lr|rl
        · exact .inl ((pre_common_cancel (mapping.placeFor r.slot).path _ _).mp (by simpa [mappedPlace,same] using lr))
        · exact .inr ((pre_common_cancel (mapping.placeFor r.slot).path _ _).mp (by simpa [mappedPlace,same] using rl))
      exact noOverlap origOverlap
    · left
      intro rootEq
      obtain ⟨_,_,_,a,_,ha,_⟩:=hd.2
      obtain ⟨_,_,_,b,_,hb,_⟩:=he.2
      exact same (mapping.rootInjective r.slot s.slot a b ha hb rootEq)

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.decoded_mode_bit
#print axioms VesperAdmissionBridge.decoded_mode_mut
#print axioms VesperAdmissionBridge.rd_append_mapped
#print axioms VesperAdmissionBridge.mapped_descriptor_current
#print axioms VesperAdmissionBridge.partial_scalar_typed
#print axioms VesperAdmissionBridge.mapped_scalar_read
#print axioms VesperAdmissionBridge.mapped_writable
#print axioms VesperAdmissionBridge.pre_common_cancel
#print axioms VesperAdmissionBridge.mapped_actual_compat
