import ArenaMappedLocals
namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg Prog FrameOK StackOK rd VT Pre Ovl Compat AllCompat BorsOK resolve)
open Vesper.UpdateCorrespondence (Loan Actual Allowed Fresh checked check_iff pathWords treeEnvironment verifyLoan verifyPath certified packRows pathPool pack_rows_stored pack_rows_actuals storedRows)
open Vesper.OccurrenceRepresentation (address RepresentsAt representsAt_root)
open Vesper.PartialOccurrenceRepresentation (RootTable partialStore partialTree rootValue resolved_graph_path)
open Vesper.PhysicalCallPermissions (RootIdsAgree physicalLoan physical_allowed_at resolvedLocs)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def mappedPlaces {c base scalar vacant pre fr} (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) : List Place :=
  List.ofFn fun i=>mappedPlace mapping (rows[i.val]'i.isLt) (ds i)

def mappedParams (rows : Array ContractLoan) : List (Mu × Ty) :=
  List.ofFn fun i=>(decodedMode (rows[i.val]'i.isLt),.nat)

def mappedRecords {c base scalar vacant pre fr} (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) : List (Bool × Place) :=
  List.ofFn fun i=>(decodedMode (rows[i.val]'i.isLt) == .shr,mappedPlace mapping (rows[i.val]'i.isLt) (ds i))

theorem mapped_records_zip {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) :
    ((mappedPlaces mapping rows ds).zip (mappedParams rows)).map (fun a => (a.2.1 == .shr,a.1)) =
      mappedRecords mapping rows ds := by
  apply List.ext_getElem
  · simp [mappedPlaces,mappedParams,mappedRecords]
  · intro n h1 h2
    simp [mappedPlaces,mappedParams,mappedRecords]

theorem mapped_all_compat {c base after scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows) :
    AllCompat (((mappedPlaces mapping rows ds).zip (mappedParams rows)).map
      (fun a => (a.2.1 == .shr,a.1))) := by
  rw [mapped_records_zip,allCompat_pairwise,List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [mappedRecords] at hi hj
  let fi : Fin rows.size := ⟨i,hi⟩
  let fj : Fin rows.size := ⟨j,hj⟩
  have allowed := hp i j hij (rows[fi.val]'fi.isLt) (rows[fj.val]'fj.isLt)
    (Array.getElem?_eq_getElem fi.isLt) (Array.getElem?_eq_getElem fj.isLt)
  have comp:=mapped_actual_compat (hd fi) (hd fj) allowed mapping
  simpa [mappedRecords,fi,fj] using comp

theorem bors_of_indexed (G : Pcg) {n : Nat} (ps : Fin n→Place) (ms : Fin n→Mu)
    (read : ∀ i,G.read (ps i)=some .nat)
    (write : ∀ i,ms i=.mut → G.Writable (ps i)) :
    BorsOK G (List.ofFn ps) (List.ofFn fun i=>(ms i,.nat)) := by
  induction n with
  | zero => simp [BorsOK]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact ⟨read 0,write 0,ih (fun i=>ps i.succ) (fun i=>ms i.succ)
      (fun i=>read i.succ) (fun i=>write i.succ)⟩

theorem mapped_scalar_bors {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
    (writeAuthority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
      G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot)) :
    BorsOK G (mappedPlaces mapping rows ds) (mappedParams rows) := by
  apply bors_of_indexed
  · intro i
    exact mapped_scalar_read frame (hd i) mapping (scalarRows i).1 (scalarRows i).2
  · intro i mode
    exact mapped_writable mapping _ _ (writeAuthority i ((decoded_mode_mut _).mp mode))

def mappedLoc {c base scalar vacant pre fr} (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (r : ContractLoan) (d : Decoded) : Loc :=
  resolve pre.length fr (mappedPlace mapping r d,(decodedMode r,.nat))

theorem mapped_locs_list {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded) :
    resolvedLocs pre fr (mappedPlaces mapping rows ds) (mappedParams rows) =
      List.ofFn (fun i=>mappedLoc mapping (rows[i.val]'i.isLt) (ds i)) := by
  apply List.ext_getElem
  · simp [resolvedLocs,mappedPlaces,mappedParams]
  · intro n h1 h2
    simp [resolvedLocs,mappedPlaces,mappedParams,mappedLoc]

-- Flatten the checked logical root. The actual source saved/current
-- descriptors are retained; shared rows are not made artificially fresh.
def normalizedLoan {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (r : ContractLoan) (d : Decoded) : Loan :=
  let loc:=mappedLoc mapping r d
  ⟨⟨table.encode loc.pos loc.x,pathWords loc.path⟩,r.writes,versionOf d.saved,versionOf d.current⟩

def normalizedAddress {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (r : ContractLoan) (d : Decoded) : Nat :=
  let loc:=mappedLoc mapping r d
  address (table.encode loc.pos loc.x,loc.path)

theorem mapped_location_typed {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G)
    {c base after r d scalar vacant}
    (hd : ArenaDecodeEvidence c base after r d)
    (mapping : MappedSourceLocals c base scalar vacant pre fr)
    (known : d.current.kind≠5) (scalarKind : d.current.kind≠7) :
    VT ((Vesper.Metatheory.Places.stGet (pre++[fr]) (mappedLoc mapping r d).pos
      (mappedLoc mapping r d).x).at (mappedLoc mapping r d).path) .nat := by
  have read:=mapped_scalar_read frame hd mapping known scalarKind
  exact (Vesper.Metatheory.Places.arg_slot_ok (ss:=[]) (fr1:=fr) frame.vals frame.slots read
    (fun _=>⟨rfl,rfl⟩) (μ:=decodedMode r)).2.2

theorem root_table_loc_hit {stack : List RuntimeFrame} (table : RootTable stack) {loc : Loc}
    {t : Ty} (typed : VT ((Vesper.Metatheory.Places.stGet stack loc.pos loc.x).at loc.path) t) :
    table.decode (table.encode loc.pos loc.x)=some (loc.pos,loc.x) := by
  have pos:=Vesper.Metatheory.Places.stGet_lt typed
  let fr:=stack[loc.pos]
  have frameHit:stack[loc.pos]?=some fr:=List.getElem?_eq_getElem pos
  have value : Vesper.Metatheory.Places.stGet stack loc.pos loc.x=fr.get loc.x := by
    simp [Vesper.Metatheory.Places.stGet,frameHit]
  have initialized : VT ((fr.get loc.x).at loc.path) t := by rwa [value] at typed
  have ix:=Vesper.Metatheory.Places.get_lt initialized
  exact table.complete _ _ _ _ frameHit (List.getElem?_eq_getElem ix)

theorem mapped_root_ids {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7) :
    RootIdsAgree table.encode (resolvedLocs pre fr (mappedPlaces mapping rows ds) (mappedParams rows)) := by
  rw [mapped_locs_list]
  intro l hl m hm same
  rw [List.mem_ofFn] at hl hm
  obtain ⟨i,rfl⟩:=hl
  obtain ⟨j,rfl⟩:=hm
  have a:=root_table_loc_hit table (mapped_location_typed frame (hd i) mapping (scalarRows i).1 (scalarRows i).2)
  have b:=root_table_loc_hit table (mapped_location_typed frame (hd j) mapping (scalarRows j).1 (scalarRows j).2)
  rw [same] at a
  have eq:=Option.some.inj (a.symm.trans b)
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.mapped_records_zip
#print axioms VesperAdmissionBridge.mapped_all_compat
#print axioms VesperAdmissionBridge.bors_of_indexed
#print axioms VesperAdmissionBridge.mapped_scalar_bors
#print axioms VesperAdmissionBridge.mapped_locs_list
#print axioms VesperAdmissionBridge.mapped_location_typed
#print axioms VesperAdmissionBridge.root_table_loc_hit
#print axioms VesperAdmissionBridge.mapped_root_ids

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg Prog FrameOK StackOK rd VT Pre Ovl Compat AllCompat BorsOK resolve)
open Vesper.UpdateCorrespondence (Loan Actual Allowed Fresh checked check_iff pathWords treeEnvironment verifyLoan verifyPath certified packRows pathPool pack_rows_stored pack_rows_actuals storedRows)
open Vesper.OccurrenceRepresentation (address RepresentsAt representsAt_root)
open Vesper.PartialOccurrenceRepresentation (RootTable partialStore partialTree rootValue resolved_graph_path)
open Vesper.PhysicalCallPermissions (RootIdsAgree physicalLoan physical_allowed_at physical_pairwise resolvedLocs)

theorem normalized_mode {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (r : ContractLoan) (d : Decoded) :
    Bool.not ((mappedLoc mapping r d).mu == .shr)=r.writes := by
  rw [mappedLoc,Vesper.Metatheory.Places.resolve_mu]
  exact decoded_mode_bit r

theorem normalized_allowed_iff {c base scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (r s : ContractLoan) (d e : Decoded) (version : Loc→Vesper.UpdateCorrespondence.Version) :
    Allowed (normalizedLoan mapping table r d) (normalizedLoan mapping table s e) ↔
      Allowed (physicalLoan table.encode version (mappedLoc mapping r d))
        (physicalLoan table.encode version (mappedLoc mapping s e)) := by
  unfold Allowed normalizedLoan physicalLoan
  simp only [normalized_mode mapping r d,normalized_mode mapping s e]

theorem normalized_pairwise {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
    (authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
      G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot)) :
    (List.ofFn fun i=>normalizedLoan mapping table (rows[i.val]'i.isLt) (ds i)).Pairwise Allowed := by
  have reads:=mapped_scalar_bors frame mapping rows ds hd scalarRows authority
  have compat:=mapped_all_compat mapping rows ds hd hp
  have roots:=mapped_root_ids frame mapping table rows ds hd scalarRows
  let version : Loc→Vesper.UpdateCorrespondence.Version := fun _=>⟨0,0,0⟩
  have accepted:=physical_pairwise stack frame reads compat table.encode version roots
  rw [mapped_locs_list,List.map_ofFn,List.pairwise_iff_getElem] at accepted
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp at hi hj
  have prior:=accepted i j (by simpa using hi) (by simpa using hj) lt
  let fi : Fin rows.size := ⟨i,hi⟩
  let fj : Fin rows.size := ⟨j,hj⟩
  have res:Allowed (normalizedLoan mapping table (rows[fi.val]'fi.isLt) (ds fi))
      (normalizedLoan mapping table (rows[fj.val]'fj.isLt) (ds fj)) :=
    (normalized_allowed_iff mapping table _ _ _ _ version).mpr (by simpa [fi,fj] using prior)
  simpa [fi,fj] using res

theorem normalized_fresh {c base after r d scalar vacant pre fr}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (hd : ArenaDecodeEvidence c base after r d) : Fresh (normalizedLoan mapping table r d) := by
  intro writes
  exact congrArg versionOf (hd.1.2.2.2 writes)

theorem normalized_checked {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    {c base after scalar vacant}
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (rows : Array ContractLoan) (ds : Fin rows.size→Decoded)
    (hd : ∀ i,ArenaDecodeEvidence c base after (rows[i.val]'i.isLt) (ds i))
    (hp : PairwisePacked after.loan_path rows)
    (scalarRows : ∀ i,(ds i).current.kind≠5 ∧ (ds i).current.kind≠7)
    (authority : ∀ i : Fin rows.size,(rows[i.val]'i.isLt).writes=true →
      G.Writable (mapping.placeFor (rows[i.val]'i.isLt).slot)) :
    checked (List.ofFn fun i=>normalizedLoan mapping table (rows[i.val]'i.isLt) (ds i))=true := by
  apply (check_iff _).mpr
  refine ⟨?_,normalized_pairwise stack frame mapping table rows ds hd hp scalarRows authority⟩
  intro loan mem
  rw [List.mem_ofFn] at mem
  obtain ⟨i,rfl⟩:=mem
  exact normalized_fresh mapping table (hd i)

-- Actual flattened older-owner path, including the inherited borrow
-- prefix, and occurrence graph ownership. The old/current descriptors
-- continue to refer to the selected model value via the source path.
theorem normalized_graph_row {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    {c base after r d scalar vacant}
    (hd : ArenaDecodeEvidence c base after r d)
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (payload : RuntimeVal→Int)
    (known : d.current.kind≠5) (scalarKind : d.current.kind≠7)
    (authority : r.writes=true → G.Writable (mapping.placeFor r.slot)) :
    verifyPath (treeEnvironment (partialTree table payload)) (partialStore table payload)
      (normalizedLoan mapping table r d).place=some (normalizedAddress mapping table r d,true) ∧
    RepresentsAt payload (partialStore table payload) (normalizedAddress mapping table r d)
      (rd pre fr (mappedPlace mapping r d)) ∧
    (match (mappedPlace mapping r d).root with
      | .own _ => (mappedLoc mapping r d).pos=pre.length
      | .bor b => ∃ original, fr.slots[b]?=some original ∧
          (mappedLoc mapping r d).pos=original.pos ∧
          (mappedLoc mapping r d).x=original.x ∧
          (mappedLoc mapping r d).path=original.path++(mappedPlace mapping r d).path ∧
          (decodedMode r=.mut → original.mu=.mut)) := by
  have read:=mapped_scalar_read frame hd mapping known scalarKind
  have write : decodedMode r=.mut → G.Writable (mappedPlace mapping r d) :=
    fun m=>mapped_writable mapping r d (authority ((decoded_mode_mut r).mp m))
  obtain ⟨_,path,rep,_,owner⟩:=resolved_graph_path stack frame read write table payload
  exact ⟨path,rep,owner⟩

theorem normalized_graph_verify {P : Prog} {pre : List RuntimeFrame} {fr : RuntimeFrame} {G : Pcg}
    (stack : StackOK P (pre++[fr])) (frame : FrameOK P pre pre.length fr G)
    {c base after r d scalar vacant}
    (hd : ArenaDecodeEvidence c base after r d)
    (mapping : MappedSourceLocals c base scalar vacant pre fr) (table : RootTable (pre++[fr]))
    (payload : RuntimeVal→Int)
    (known : d.current.kind≠5) (scalarKind : d.current.kind≠7)
    (authority : r.writes=true → G.Writable (mapping.placeFor r.slot)) (result : ModelSnapshot→ModelNode) :
    verifyLoan (treeEnvironment (partialTree table payload)) (partialStore table payload)
      ⟨normalizedLoan mapping table r d,normalizedAddress mapping table r d,result⟩=true := by
  obtain ⟨path,rep,_⟩:=normalized_graph_row stack frame hd mapping table payload known scalarKind authority
  obtain ⟨n,hit,_⟩:=representsAt_root rep
  unfold verifyLoan
  rw [path]
  simp only [hit,Option.isSome_some,Bool.true_or,Bool.and_true,BEq.rfl]

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.normalized_mode
#print axioms VesperAdmissionBridge.normalized_allowed_iff
#print axioms VesperAdmissionBridge.normalized_pairwise
#print axioms VesperAdmissionBridge.normalized_fresh
#print axioms VesperAdmissionBridge.normalized_checked
#print axioms VesperAdmissionBridge.normalized_graph_row
#print axioms VesperAdmissionBridge.normalized_graph_verify
