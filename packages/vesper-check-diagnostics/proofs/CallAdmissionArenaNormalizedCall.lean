import ArenaNormalized
namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg Prog FrameOK StackOK rd VT Pre Ovl Compat AllCompat BorsOK resolve)
open Vesper.UpdateCorrespondence (Loan Actual Allowed Fresh checked check_iff pathWords treeEnvironment verifyLoan verifyPath certified packRows pathPool pack_rows_stored pack_rows_actuals storedRows pooled_loans)
open Vesper.OccurrenceRepresentation (address RepresentsAt representsAt_root)
open Vesper.PartialOccurrenceRepresentation (RootTable partialStore partialTree rootValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def normalizedActuals {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (result : Fin rows.size→ModelSnapshot→ModelNode) : List Actual :=
  List.ofFn fun i=>⟨normalizedLoan mapping table (rows[i.val]'i.isLt) (ds i),
    normalizedAddress mapping table (rows[i.val]'i.isLt) (ds i),result i⟩

-- Physical prefixes change the path pool: repack the normalized paths,
-- never treat the original source-local packed span as the flattened
-- physical span. The actual source saved/current descriptors are
-- unchanged by this repack.
theorem normalized_packed_certificate {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (payload : RuntimeVal→Int)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
    (authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
      G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot))
    (result : Fin rows.size→ModelSnapshot→ModelNode)
    (fits : (pathPool (normalizedActuals mapping table rows ds result)).length<UInt64.size) :
    let xs:=normalizedActuals mapping table rows ds result
    storedRows (pathPool xs) (packRows 0 xs) ∧
    certified (treeEnvironment (partialTree table payload)) (partialStore table payload)
      (pathPool xs) (packRows 0 xs)=true := by
  let xs:=normalizedActuals mapping table rows ds result
  have stored:=pack_rows_stored xs fits
  refine ⟨stored,?_⟩
  unfold certified
  rw [Bool.and_eq_true,pooled_loans _ _ stored,pack_rows_actuals]
  constructor
  · simp only [xs,normalizedActuals,List.map_ofFn]
    exact normalized_checked stack frame mapping table rows ds hd hp scalarRows authority
  · rw [List.all_eq_true]
    intro row mem
    have actualMem : row.2∈xs := by
      rw [← pack_rows_actuals 0 xs]
      exact List.mem_map.mpr ⟨row,mem,rfl⟩
    unfold xs normalizedActuals at actualMem
    rw [List.mem_ofFn] at actualMem
    obtain ⟨i,eq⟩:=actualMem
    rw [←eq]
    exact normalized_graph_verify stack frame (hd i) mapping table payload (scalarRows i).1 (scalarRows i).2 (authority i) (result i)

-- Actual whole admitted source scan → actual indexed model read/mode
-- → inherited physical owner paths, normalized permissions and a
-- repacked graph certificate. The source initial lexical association,
-- actual slot capability authority, scalar result kind and finite
-- normalized pool bound remain the named semantic premises.
theorem actual_mapped_scalar_call {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    (c : CallInput) (fuel : Nat) (base after : Prover)
    (ha : «call_places$fuel» (m:=Option) fuel c.ast base c.frame c.args c.old c.moved=some (true,after))
    (bound : after.loan_path.size<2^64)
    {scalar : Val→Nat→Prop} {vacant : Val→Prop}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (table : RootTable (pre++[fr])) (payload : RuntimeVal→Int) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      ArenaTrace c c.old.size.toUInt64 0 #[] {base with loan_path:=#[]} rows after ∧
      ArenaEq base after ∧
      (∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i)) ∧
      (∀ i, PartialDescriptorTree base scalar vacant (ds i).current
          (rd pre fr (mappedPlace mapping (rows[i.val]'i.isLt) (ds i))) ∧
        ((rows[i.val]'i.isLt).writes=true → PartialDescriptorTree base scalar vacant (ds i).saved
          (rd pre fr (mappedPlace mapping (rows[i.val]'i.isLt) (ds i))))) ∧
      AllCompat (((mappedPlaces mapping rows ds).zip (mappedParams rows)).map
        (fun a => (a.2.1 == .shr,a.1))) ∧
      (∀ (_scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
         (_authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
           G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot)),
        BorsOK G (mappedPlaces mapping rows ds) (mappedParams rows) ∧
        checked (List.ofFn fun i=>normalizedLoan mapping table (rows[i.val]'i.isLt) (ds i))=true ∧
        (∀ i, RepresentsAt payload (partialStore table payload)
          (normalizedAddress mapping table (rows[i.val]'i.isLt) (ds i))
          (rd pre fr (mappedPlace mapping (rows[i.val]'i.isLt) (ds i)))) ∧
        (∀ i, match (mappedPlace mapping (rows[i.val]'i.isLt) (ds i)).root with
          | .own _ => (mappedLoc mapping (rows[i.val]'i.isLt) (ds i)).pos=pre.length
          | .bor b => ∃ original, fr.slots[b]?=some original ∧
              (mappedLoc mapping (rows[i.val]'i.isLt) (ds i)).pos=original.pos ∧
              (mappedLoc mapping (rows[i.val]'i.isLt) (ds i)).x=original.x ∧
              (mappedLoc mapping (rows[i.val]'i.isLt) (ds i)).path=original.path++
                (mappedPlace mapping (rows[i.val]'i.isLt) (ds i)).path ∧
              (decodedMode (rows[i.val]'i.isLt)=.mut → original.mu=.mut)) ∧
        (∀ result : Fin rows.size→ModelSnapshot→ModelNode,
          let xs:=normalizedActuals mapping table rows ds result
          (pathPool xs).length<UInt64.size →
          storedRows (pathPool xs) (packRows 0 xs) ∧
          certified (treeEnvironment (partialTree table payload)) (partialStore table payload)
            (pathPool xs) (packRows 0 xs)=true)) := by
  obtain ⟨rows,ds,trace,stable,hd,pair,_⟩:=actual_call_arena_admission c fuel base after ha bound
  refine ⟨rows,ds,trace,stable,hd,fun i=>(mapped_descriptor_current (hd i) mapping).2,
    mapped_all_compat mapping rows ds hd pair,?_⟩
  intro scalarRows authority
  have graph := fun i=>normalized_graph_row stack frame (hd i) mapping table payload
    (scalarRows i).1 (scalarRows i).2 (authority i)
  exact ⟨mapped_scalar_bors frame mapping rows ds hd scalarRows authority,
    normalized_checked stack frame mapping table rows ds hd pair scalarRows authority,
    fun i=>(graph i).2.1,fun i=>(graph i).2.2,
    fun result fits=>normalized_packed_certificate stack frame mapping table payload rows ds hd pair
      scalarRows authority result fits⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.normalized_packed_certificate
#print axioms VesperAdmissionBridge.actual_mapped_scalar_call

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg Prog FrameOK StackOK rd VT)
open Vesper.UpdateCorrespondence (Loan Actual Allowed Fresh checked check_iff pathWords treeEnvironment verifyLoan verifyPath certified packRows pathPool pack_rows_stored pack_rows_actuals storedRows checked_call arguments originals Obligations Unchanged)
open Vesper.PartialOccurrenceRepresentation (RootTable partialStore partialTree)
open Vesper.StrongUpdate.Graph

-- Normalized source admission yields the original publication theorem on
-- the occurrence graph, preserving the actual source versions. The initial
-- root/descriptor alignment and move provenance, mutability authority,
-- normalized finite pool, result callbacks and graph refinements are
-- explicit. No per-row physical address or post hoc compatibility premise.
theorem actual_mapped_scalar_publication {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    (c : CallInput) (fuel : Nat) (base after : Prover)
    (ha : «call_places$fuel» (m:=Option) fuel c.ast base c.frame c.args c.old c.moved=some (true,after))
    (bound : after.loan_path.size<2^64)
    {scalar : VesperActualAdmission.Val→Nat→Prop} {vacant : VesperActualAdmission.Val→Prop}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (table : RootTable (pre++[fr])) (payload : RuntimeVal→Int)
    (rel : Relation) (valid : Valid rel (partialStore table payload)) :
    ∃ rows : Array ContractLoan, ∃ ds : Fin rows.size→Decoded,
      ArenaTrace c c.old.size.toUInt64 0 #[] {base with loan_path:=#[]} rows after ∧
      ArenaEq base after ∧
      (∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i)) ∧
      (∀ (_scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
         (_authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
           G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot))
         (result : Fin rows.size→ModelSnapshot→ModelNode),
        let h:=partialStore table payload
        let xs:=normalizedActuals mapping table rows ds result
        let afterHeap:=publish h (arguments h xs)
        (pathPool xs).length<UInt64.size →
        (arguments h xs).Pairwise Compatible ∧
        (Valid rel afterHeap ↔ Obligations rel h xs) ∧
        (∀ i, Unchanged h xs i → afterHeap i=h i) ∧
        (∀ a∈xs, if a.loan.writes then
           a.loan.saved=a.loan.current ∧ afterHeap a.address=some (a.result (originals h xs))
         else afterHeap a.address=h a.address)) := by
  obtain ⟨rows,ds,trace,stable,hd,_,_,next⟩:=
    actual_mapped_scalar_call stack frame c fuel base after ha bound mapping table payload
  refine ⟨rows,ds,trace,stable,hd,?_⟩
  intro scalarRows authority result
  dsimp only
  intro fits
  obtain ⟨_,_,_,_,pack⟩:=next scalarRows authority
  obtain ⟨stored,certificate⟩:=pack result fits
  let xs:=normalizedActuals mapping table rows ds result
  have publication:=checked_call (treeEnvironment (partialTree table payload)) (partialStore table payload)
    (pathPool xs) (packRows 0 xs) rel valid stored certificate
  simpa only [pack_rows_actuals] using publication

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.actual_mapped_scalar_publication

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg Prog FrameOK StackOK rd VT TyS Fn)

-- Once the model's callee declaration is identified, the actual source
-- logical admission and reconstructed typed scalar reads discharge the
-- complete borrowed-only T-CallProj judgment. No supplied BorsOK or
-- AllCompat remains; signature and mutable-authority provenance remain.
theorem mapped_typed_call {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
    (authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
      G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot))
    (f : Nat) (callee : Fn) (lookup : P[f]?=some callee)
    (noSinks : callee.sinks=[]) (sig : callee.bors=mappedParams rows) :
    TyS P G (.call f [] (mappedPlaces mapping rows ds)) G := by
  have reads:=mapped_scalar_bors frame mapping rows ds hd scalarRows authority
  have compat:=mapped_all_compat mapping rows ds hd hp
  have compat' : Vesper.Metatheory.Places.AllCompat
      (Vesper.Metatheory.Places.argList [] (mappedPlaces mapping rows ds) callee.bors) := by
    simpa [sig,Vesper.Metatheory.Places.argList] using compat
  have sinks : Vesper.Metatheory.Places.SinksOK G [] callee.sinks := by
    simp [Vesper.Metatheory.Places.SinksOK,noSinks]
  have actual:=TyS.call lookup sinks (by simpa [sig] using reads) compat'
  simpa [Vesper.Metatheory.Places.moveSinks,noSinks] using actual

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.mapped_typed_call
