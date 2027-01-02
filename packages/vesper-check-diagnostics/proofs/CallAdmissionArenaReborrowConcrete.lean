import ArenaNormalizedCall

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg FrameOK StackOK rd VT)
open Vesper.PartialOccurrenceRepresentation (partialExample reborrowExample partialExampleStack exampleTable
  partialPayload reborrowExamplePcg example_reborrow_frame example_stack_ok partialStore partialTree)
open Vesper.OccurrenceRepresentation (address RepresentsAt)
open Vesper.UpdateCorrespondence (verifyLoan verifyPath treeEnvironment)
set_option maxRecDepth 18000
set_option maxHeartbeats 400000

-- One actual source local is a logical view of the live right field of
-- an older owner, whose left field is moved. The source descriptor is a
-- literal fixture word, interpreted explicitly as that scalar value.
def movedReborrowSource : CallInput :=
  ⟨⟨#[⟨2,0,0,10,0,0,0,0⟩],#[]⟩,
    #[⟨1,true,0,0⟩],⟨#[⟨10,leaf 28⟩],0⟩,#[true],#[⟨100,leaf 28⟩]⟩
def movedReborrowBase : Prover := ⟨#[999],#[],#[],#[],#[],20,false⟩
def movedReborrowAfter : Prover := {movedReborrowBase with loan_path:=#[]}
def movedReborrowRow : ContractLoan := ⟨0,0,0,true⟩
def movedReborrowDecoded : Decoded := ⟨[],leaf 28,leaf 28,0⟩

theorem actual_moved_reborrow_admission :
    «call_places$fuel» (m:=Option) 80 movedReborrowSource.ast movedReborrowBase
      movedReborrowSource.frame movedReborrowSource.args movedReborrowSource.old movedReborrowSource.moved=
      some (true,movedReborrowAfter) := by
  rfl

def sourceFixtureScalar (v : Val) (n : Nat) : Prop := v=leaf n.toUInt64

theorem sampled_reborrow_decode :
    ArenaDecodeEvidence movedReborrowSource movedReborrowBase movedReborrowAfter
      movedReborrowRow movedReborrowDecoded := by
  let p:Prover := {movedReborrowBase with loan_path:=#[]}
  let steps:Array Step:=#[]
  let prior:Array ContractLoan:=#[]
  let arg:ArgNode:=⟨1,true,0,0⟩
  let binding:Local:=⟨10,leaf 28⟩
  have path : ResolvedPath steps 0 0 p binding.val [] p binding.val := .done (by decide)
  refine ⟨⟨⟨⟨100,leaf 28⟩,rfl,rfl⟩,?_,?_,fun _=>rfl⟩,?_⟩
  · refine ⟨prior,p,p,arg,10,steps,0,binding,20,20,rfl,?_,?_,rfl,path,?_⟩
    · rfl
    · rfl
    · rfl
  · refine ⟨[],[],rfl,rfl,rfl,by decide⟩
  · exact ⟨p,p,steps,binding,⟨rfl,rfl,rfl,rfl⟩,rfl,path⟩

def movedReborrowMapping : MappedSourceLocals movedReborrowSource movedReborrowBase sourceFixtureScalar
    (fun _=>False) [partialExample] reborrowExample := by
  refine ⟨fun _=>⟨.bor 0,[]⟩,?_,?_⟩
  · intro i j a b ha hb _
    have ii : i.toNat<1 := get_some_in_range movedReborrowSource.frame.locals _ _ ha
    have jj : j.toNat<1 := get_some_in_range movedReborrowSource.frame.locals _ _ hb
    apply UInt64.toNat_inj.mp
    omega
  · intro i binding found
    have ii : i.toNat<1 := get_some_in_range movedReborrowSource.frame.locals _ _ found
    have zero : i=0 := UInt64.toNat_inj.mp (by change i.toNat=0; omega)
    subst i
    have eq : (⟨10,leaf 28⟩ : Local)=binding := Option.some.inj found
    subst binding
    exact .atom (by decide) (by decide) rfl

theorem actual_moved_reborrow_normalized :
    normalizedLoan movedReborrowMapping exampleTable movedReborrowRow movedReborrowDecoded =
      ⟨⟨0,[1]⟩,true,⟨3,8,28⟩,⟨3,8,28⟩⟩ ∧
    normalizedAddress movedReborrowMapping exampleTable movedReborrowRow movedReborrowDecoded=
      address (0,[true]) := by
  exact ⟨rfl,rfl⟩

theorem actual_moved_neighbor_reborrow_graph :
    verifyPath (treeEnvironment (partialTree exampleTable partialPayload))
      (partialStore exampleTable partialPayload)
      (normalizedLoan movedReborrowMapping exampleTable movedReborrowRow movedReborrowDecoded).place =
      some (address (0,[true]),true) ∧
    RepresentsAt partialPayload (partialStore exampleTable partialPayload)
      (address (0,[true])) (.nat 28) ∧
    partialStore exampleTable partialPayload (address (0,[false]))=Option.none := by
  have graph:=normalized_graph_row example_stack_ok example_reborrow_frame sampled_reborrow_decode
    movedReborrowMapping exampleTable partialPayload (by decide) (by decide)
    (fun _=>⟨.nat,rfl⟩)
  exact ⟨graph.1,graph.2.1,Vesper.PartialOccurrenceRepresentation.example_moved_node_absent⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.actual_moved_reborrow_admission
#print axioms VesperAdmissionBridge.sampled_reborrow_decode
#print axioms VesperAdmissionBridge.actual_moved_reborrow_normalized
#print axioms VesperAdmissionBridge.actual_moved_neighbor_reborrow_graph

namespace VesperAdmissionBridge
open VesperActualAdmission

theorem actual_moved_reborrow_stale_reject :
    «call_places$fuel» (m:=Option) 80 movedReborrowSource.ast movedReborrowBase
      movedReborrowSource.frame movedReborrowSource.args #[⟨100,leaf 27⟩] movedReborrowSource.moved=
      some (false,movedReborrowAfter) := by rfl

theorem actual_moved_reborrow_shared_stale_accept :
    «call_places$fuel» (m:=Option) 80 movedReborrowSource.ast movedReborrowBase
      movedReborrowSource.frame movedReborrowSource.args #[⟨100,leaf 27⟩] #[false]=
      some (true,movedReborrowAfter) := by rfl
end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.actual_moved_reborrow_stale_reject
#print axioms VesperAdmissionBridge.actual_moved_reborrow_shared_stale_accept

namespace VesperAdmissionBridge
open VesperActualAdmission
open Vesper.Metatheory.Places (Place Root Mu Ty Loc Pcg FrameOK StackOK rd VT)
open Vesper.PartialOccurrenceRepresentation (RootTable partialExample partialExamplePcg example_partial_owner_frame
  partialPayload partialStore partialTree)
open Vesper.OccurrenceRepresentation (address RepresentsAt)
open Vesper.UpdateCorrespondence (verifyPath treeEnvironment)

-- Finite fixture: actual source product construction retains a vacant
-- left descriptor and a live right scalar. This fixture declares the
-- unknown descriptor to be moved; arbitrary unknowns do not imply moves.
def movedProduct := product fresh_fixture (unknown) (leaf 28) 21 22
def movedProductBase : Prover := {movedProduct.2 with loan_path:=#[999]}
def movedProductAfter : Prover := {movedProductBase with loan_path:=#[1]}
def movedProductSource (right : Bool) : CallInput :=
  ⟨⟨#[⟨2,0,0,10,0,0,0,0⟩,⟨7,0,0,0,if right then 22 else 21,0,0,0⟩],#[]⟩,
    #[⟨1,true,1,0⟩],⟨#[⟨10,movedProduct.1⟩],0⟩,#[true],
    #[⟨100,if right then leaf 28 else unknown⟩]⟩
def movedProductRow : ContractLoan := ⟨0,0,1,true⟩
def movedProductDecoded : Decoded := ⟨[1],leaf 28,leaf 28,0⟩

theorem actual_moved_product_right_accept :
    «call_places$fuel» (m:=Option) 100 (movedProductSource true).ast movedProductBase
      (movedProductSource true).frame (movedProductSource true).args (movedProductSource true).old
      (movedProductSource true).moved=some (true,movedProductAfter) := by rfl

theorem actual_moved_product_left_refuse :
    «call_places$fuel» (m:=Option) 100 (movedProductSource false).ast movedProductBase
      (movedProductSource false).frame (movedProductSource false).args (movedProductSource false).old
      (movedProductSource false).moved=some (false,{movedProductBase with loan_path:=#[]}) := by rfl

theorem actual_partial_product_descriptor :
    PartialDescriptorTree movedProductBase sourceFixtureScalar (fun v=>v=unknown)
      movedProduct.1 (.pair .undef (.nat 28)) := by
  apply PartialDescriptorTree.pair
  · decide
  · decide
  · exact .moved (by decide) rfl
  · exact .atom (by decide) (by decide) rfl

theorem sampled_partial_product_decode :
    ArenaDecodeEvidence (movedProductSource true) movedProductBase movedProductAfter
      movedProductRow movedProductDecoded := by
  let p:Prover := {movedProductBase with loan_path:=#[]}
  let q:Prover := pushOrdinal p 1
  let steps:Array Step:=#[⟨22,0⟩]
  let prior:Array ContractLoan:=#[]
  let arg:ArgNode:=⟨1,true,1,0⟩
  let binding:Local:=⟨10,movedProduct.1⟩
  have tail : ResolvedPath steps 1 1 q (leaf 28) [] q (leaf 28) := .done (by decide)
  have path : ResolvedPath steps 1 0 p binding.val [1] q (leaf 28) :=
    .more (by decide) rfl (f:=20) rfl (by decide) tail
  refine ⟨⟨⟨⟨100,leaf 28⟩,rfl,rfl⟩,?_,?_,fun _=>rfl⟩,?_⟩
  · refine ⟨prior,p,q,arg,10,steps,0,binding,20,20,rfl,?_,?_,rfl,path,?_⟩
    · rfl
    · rfl
    · rfl
  · refine ⟨[],[],rfl,rfl,rfl,by decide⟩
  · exact ⟨p,q,steps,binding,⟨rfl,rfl,rfl,rfl⟩,rfl,path⟩

def movedProductMapping : MappedSourceLocals (movedProductSource true) movedProductBase
    sourceFixtureScalar (fun v=>v=unknown) [] partialExample := by
  refine ⟨fun _=>⟨.own 0,[]⟩,?_,?_⟩
  · intro i j a b ha hb _
    have ii : i.toNat<1 := get_some_in_range (movedProductSource true).frame.locals _ _ ha
    have jj : j.toNat<1 := get_some_in_range (movedProductSource true).frame.locals _ _ hb
    apply UInt64.toNat_inj.mp
    omega
  · intro i binding found
    have ii : i.toNat<1 := get_some_in_range (movedProductSource true).frame.locals _ _ found
    have zero : i=0 := UInt64.toNat_inj.mp (by change i.toNat=0; omega)
    subst i
    have eq : (⟨10,movedProduct.1⟩ : Local)=binding := Option.some.inj found
    subst binding
    exact actual_partial_product_descriptor

def movedProductTable : RootTable [partialExample] := by
  refine ⟨fun _ _=>0,fun slot=>if slot=0 then some (0,0) else Option.none,?_,?_⟩
  · intro slot pos x hit
    by_cases zero : slot=0
    · exact zero.symm
    · simp [zero] at hit
  · intro pos fr x v hit value
    cases pos with
    | zero =>
      simp at hit
      subst fr
      cases x with
      | zero => rfl
      | succ x => simp [partialExample] at value
    | succ pos => simp at hit

theorem moved_product_stack_ok : StackOK [] [partialExample] := by
  constructor
  · change Vesper.Metatheory.Places.PreOK [] ([]++[partialExample])
    apply Vesper.Metatheory.Places.preOK_snoc.mpr
    refine ⟨?_,partialExamplePcg,example_partial_owner_frame⟩
    intro i f hit
    simp at hit
  · intro i a j b la lb first second distinct _ _
    cases i <;> simp [Vesper.Metatheory.Places.slotAt,partialExample] at first

theorem actual_partial_product_read :
    partialExamplePcg.read (mappedPlace movedProductMapping movedProductRow movedProductDecoded)=some .nat := by
  exact mapped_scalar_read example_partial_owner_frame sampled_partial_product_decode movedProductMapping
    (by decide) (by decide)

theorem actual_partial_product_graph :
    verifyPath (treeEnvironment (partialTree movedProductTable partialPayload))
      (partialStore movedProductTable partialPayload)
      (normalizedLoan movedProductMapping movedProductTable movedProductRow movedProductDecoded).place=
      some (address (0,[true]),true) ∧
    RepresentsAt partialPayload (partialStore movedProductTable partialPayload)
      (address (0,[true])) (.nat 28) ∧
    partialStore movedProductTable partialPayload (address (0,[false]))=Option.none := by
  have graph:=normalized_graph_row moved_product_stack_ok example_partial_owner_frame
    sampled_partial_product_decode movedProductMapping movedProductTable partialPayload
      (by decide) (by decide) (fun _=>trivial)
  have absent : partialStore movedProductTable partialPayload (address (0,[false]))=Option.none :=
    Vesper.PartialOccurrenceRepresentation.partial_store_absent rfl
  exact ⟨graph.1,graph.2.1,absent⟩

end VesperAdmissionBridge
#print axioms VesperAdmissionBridge.actual_moved_product_right_accept
#print axioms VesperAdmissionBridge.actual_moved_product_left_refuse
#print axioms VesperAdmissionBridge.actual_partial_product_descriptor
#print axioms VesperAdmissionBridge.sampled_partial_product_decode
#print axioms VesperAdmissionBridge.moved_product_stack_ok
#print axioms VesperAdmissionBridge.actual_partial_product_read
#print axioms VesperAdmissionBridge.actual_partial_product_graph
