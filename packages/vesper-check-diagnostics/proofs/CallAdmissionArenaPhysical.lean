import ArenaDescriptor
import OccurrenceRepresentation

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.UpdateCorrespondence
open Vesper.OccurrenceRepresentation (address RepresentsAt representsAt_root)
open Vesper.PartialOccurrenceRepresentation (RootTable rootValue partialTree partialStore partial_root_path)
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

abbrev ModelTy := Vesper.Metatheory.Places.Ty
abbrev GraphStore := Vesper.StrongUpdate.Graph.Store

theorem descriptor_tree_typed {base scalar desc value}
    (rep : DescriptorTree base scalar desc value) :
    ∃ t : ModelTy, Vesper.Metatheory.Places.VT value t := by
  induction rep with
  | atom => exact ⟨.nat,trivial⟩
  | pair product width left right ihLeft ihRight =>
    obtain ⟨a,ha⟩:=ihLeft
    obtain ⟨b,hb⟩:=ihRight
    exact ⟨.pair a b,ha,hb⟩

-- Explicit source-slot to physical owner-root alignment. The supplied
-- table models owner-frame/local roots, not independent borrow slots.
-- The descriptor condition is per entry local, not per resolved row.
-- This is a direct (or already-normalized whole-root) association; a
-- projected borrow-slot prefix needs a separate normalization proof.
def InitialPhysicalDescriptors (c : CallInput) (base : Prover) (scalar : Val→Nat→Prop)
    {stack : List RuntimeFrame} (table : RootTable stack) : Prop :=
  ∀ slot : UInt64, ∀ binding : Local,
    c.frame.locals[slot.toNat]?=some binding →
    DescriptorTree base scalar binding.val (rootValue table slot)

def decodedPhysicalValue {stack : List RuntimeFrame} (table : RootTable stack)
    (r : ContractLoan) (d : Decoded) : RuntimeVal :=
  (rootValue table r.slot).at (binaryPath d.words)

def decodedPhysicalAddress (r : ContractLoan) (d : Decoded) : Nat :=
  address (r.slot,binaryPath d.words)

theorem decoded_occurrence_path {c base after r d}
    (hd : ArenaDecodeEvidence c base after r d)
    {scalar : Val→Nat→Prop} {stack : List RuntimeFrame}
    (table : RootTable stack) (payload : RuntimeVal→Int)
    (initial : InitialPhysicalDescriptors c base scalar table) :
    (∀ word∈d.words, word=0 ∨ word=1) ∧
    DescriptorTree base scalar d.current (decodedPhysicalValue table r d) ∧
    (r.writes=true → DescriptorTree base scalar d.saved (decodedPhysicalValue table r d)) ∧
    verifyPath (treeEnvironment (partialTree table payload)) (partialStore table payload) (loanOf r d).place=
      some (decodedPhysicalAddress r d,true) ∧
    RepresentsAt payload (partialStore table payload) (decodedPhysicalAddress r d) (decodedPhysicalValue table r d) := by
  obtain ⟨p,pathState,steps,binding,stable,localRead,path⟩:=hd.2
  obtain ⟨binary,current⟩:=resolved_descriptor_tree path stable (initial r.slot binding localRead)
  obtain ⟨ty,typed⟩:=descriptor_tree_typed current
  obtain ⟨verified,rep⟩:=partial_root_path payload typed
  refine ⟨binary,current,?_,?_,rep⟩
  · intro writes
    rw [hd.1.2.2.2 writes]
    exact current
  · simpa [loanOf,decodedPhysicalAddress,binary_path_words d.words binary] using verified

-- Equal valued subtrees do not share their address; the address is
-- derived from the actual row slot and the exact decoded ordinal path.
theorem decoded_physical_address_injective {r s : ContractLoan} {d e : Decoded}
    (bd : ∀ w∈d.words, w=0 ∨ w=1) (be : ∀ w∈e.words, w=0 ∨ w=1)
    (same : decodedPhysicalAddress r d=decodedPhysicalAddress s e) :
    r.slot=s.slot ∧ d.words=e.words := by
  have key:=Vesper.OccurrenceRepresentation.address_inj same
  have path:=congrArg Prod.snd key
  change binaryPath d.words=binaryPath e.words at path
  exact ⟨congrArg Prod.fst key,by
    rw [← binary_path_words d.words bd,← binary_path_words e.words be,path]⟩

-- A successful actual call_places invocation constructs all physical
-- occurrence addresses, checked graph permission rows and the actual
-- graph snapshot (including each node's occurrence-specific edges).
-- No global Val→Node, address callback, or per-row Resident premise.
theorem actual_call_occurrence_certificate (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m:=Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after))
    (hsmall : after.loan_path.size<2^64)
    {scalar : Val→Nat→Prop} {stack : List RuntimeFrame}
    (table : RootTable stack) (payload : RuntimeVal→Int)
    (initial : InitialPhysicalDescriptors c p scalar table) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      ArenaTrace c c.old.size.toUInt64 0 #[] {p with loan_path:=#[]} rows after ∧
      ArenaEq p after ∧
      (∀ i, ArenaDecodeEvidence c p after (rows[i.val]'i.isLt) (ds i)) ∧
      (∀ i, DescriptorTree p scalar (ds i).current (decodedPhysicalValue table (rows[i.val]'i.isLt) (ds i)) ∧
        ((rows[i.val]'i.isLt).writes=true →
          DescriptorTree p scalar (ds i).saved (decodedPhysicalValue table (rows[i.val]'i.isLt) (ds i)))) ∧
      (∀ i, RepresentsAt payload (partialStore table payload)
        (decodedPhysicalAddress (rows[i.val]'i.isLt) (ds i)) (decodedPhysicalValue table (rows[i.val]'i.isLt) (ds i))) ∧
      (∀ result : Fin rows.size→ModelSnapshot→ModelNode,
        let addressOf := fun i : Fin rows.size => decodedPhysicalAddress (rows[i.val]'i.isLt) (ds i)
        storedRows after.loan_path.toList (rowsOf rows ds addressOf result) ∧
        certified (treeEnvironment (partialTree table payload)) (partialStore table payload)
          after.loan_path.toList (rowsOf rows ds addressOf result)=true ∧
        originals (partialStore table payload) ((rowsOf rows ds addressOf result).map Prod.snd)=
          List.ofFn (fun i=>partialStore table payload (addressOf i))) := by
  obtain ⟨rows,ds,trace,stable,hd,pair,checked⟩:=actual_call_arena_admission c fuel p after ha hsmall
  have physical := fun i=>decoded_occurrence_path (hd i) table payload initial
  refine ⟨rows,ds,trace,stable,hd,fun i=>⟨(physical i).2.1,(physical i).2.2.1⟩,
    fun i=>(physical i).2.2.2.2,?_⟩
  intro result
  let addressOf := fun i : Fin rows.size => decodedPhysicalAddress (rows[i.val]'i.isLt) (ds i)
  have hdecode : ∀ i, DecodeEvidence c after (rows[i.val]'i.isLt) (ds i) := fun i=>(hd i).1
  have stored:=decoded_rows_stored c after rows ds hdecode addressOf result
  refine ⟨stored,?_,?_⟩
  · apply (decoded_certificate_iff c after rows ds hdecode pair addressOf result
      (treeEnvironment (partialTree table payload)) (partialStore table payload)).mpr
    intro row mem
    unfold rowsOf at mem
    rw [List.mem_ofFn] at mem
    obtain ⟨i,rfl⟩:=mem
    obtain ⟨n,hit,pay⟩:=representsAt_root (physical i).2.2.2.2
    change verifyLoan (treeEnvironment (partialTree table payload)) (partialStore table payload)
      ⟨loanOf (rows[i.val]'i.isLt) (ds i),addressOf i,result i⟩=true
    unfold verifyLoan
    rw [(physical i).2.2.2.1]
    simp only [hit,Option.isSome_some,Bool.true_or,Bool.and_true]
    change (addressOf i == addressOf i)=true
    exact BEq.rfl
  · simp only [originals,rowsOf,List.map_ofFn]
    rfl

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.descriptor_tree_typed
#print axioms VesperAdmissionBridge.decoded_occurrence_path
#print axioms VesperAdmissionBridge.decoded_physical_address_injective
#print axioms VesperAdmissionBridge.actual_call_occurrence_certificate

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.UpdateCorrespondence
open Vesper.OccurrenceRepresentation (RepresentsAt)
open Vesper.PartialOccurrenceRepresentation (RootTable partialTree partialStore)
open Vesper.StrongUpdate.Graph

-- Apply the existing checked publication theorem to the actual
-- decoded occurrence certificate. Dependent result computations and
-- validity obligations remain explicit; no callee execution is assumed.
theorem actual_call_occurrence_publication (c : CallInput) (fuel : Nat) (p after : Prover)
    (ha : «call_places$fuel» (m:=Option) fuel c.ast p c.frame c.args c.old c.moved=some (true,after))
    (hsmall : after.loan_path.size<2^64)
    {scalar : VesperActualAdmission.Val→Nat→Prop} {stack : List RuntimeFrame}
    (table : RootTable stack) (payload : RuntimeVal→Int)
    (initial : InitialPhysicalDescriptors c p scalar table)
    (rel : Relation) (valid : Valid rel (partialStore table payload)) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      ArenaTrace c c.old.size.toUInt64 0 #[] {p with loan_path:=#[]} rows after ∧
      ArenaEq p after ∧
      (∀ i, ArenaDecodeEvidence c p after (rows[i.val]'i.isLt) (ds i)) ∧
      (∀ result : Fin rows.size→ModelSnapshot→ModelNode,
        let h := partialStore table payload
        let addressOf := fun i : Fin rows.size=>decodedPhysicalAddress (rows[i.val]'i.isLt) (ds i)
        let xs := (rowsOf rows ds addressOf result).map Prod.snd
        let afterHeap := publish h (arguments h xs)
        (arguments h xs).Pairwise Compatible ∧
        (Valid rel afterHeap ↔ Obligations rel h xs) ∧
        (∀ i, Unchanged h xs i → afterHeap i=h i) ∧
        (∀ a∈xs, if a.loan.writes then
           a.loan.saved=a.loan.current ∧ afterHeap a.address=some (a.result (originals h xs))
         else afterHeap a.address=h a.address)) := by
  obtain ⟨rows,ds,trace,stable,hd,_,_,cert⟩:=
    actual_call_occurrence_certificate c fuel p after ha hsmall table payload initial
  refine ⟨rows,ds,trace,stable,hd,?_⟩
  intro result
  obtain ⟨stored,certificate,_⟩:=cert result
  exact checked_call (treeEnvironment (partialTree table payload)) (partialStore table payload)
    after.loan_path.toList (rowsOf rows ds (fun i=>decodedPhysicalAddress (rows[i.val]'i.isLt) (ds i)) result)
    rel valid stored certificate

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.actual_call_occurrence_publication
