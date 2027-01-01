import OrdinalFrame
import OrdinalBridge
namespace Vesper

-- The checker emits symbolic descriptors, not concrete runtime scalar
-- values. A separately typed scalar interpretation supplies local values.
-- This theorem combines actual direct source path selection and a typed
-- initial frame read without equating wire IDs to physical addresses.
theorem actual_ordinal_initial_frame {p v tree val path modelTy}
    (shape : OrdInitShape p v tree)
    (interpret : Vesper.OrdinalPlaces.VT val (ordinalModelTy tree))
    (typed : (ordinalModelTy tree).at path=some modelTy) :
    (∃ sub, ordinalModelTy sub=modelTy ∧
      OrdInitShape p (actualOrdinalRead p v path) sub) ∧
    (∃ c, (Vesper.OrdinalPlaces.fullCell val).at path=some c ∧
      Vesper.OrdinalPlaces.CellOK c modelTy) :=
  ⟨actual_ordinal_typed_projection shape typed,
    Vesper.OrdinalPlaces.cell_at_typed (Vesper.OrdinalPlaces.full_cell_ok interpret) typed⟩
#print axioms actual_ordinal_initial_frame

end Vesper

namespace Vesper.OrdinalPlaces
private def trioTy : Ty := .prod 3 (fun _ => .nat)
private def trioVal : Val := .prod 3 (fun i => .nat (10+i.val))
private def g : Typing := fun r => if r=0 then some trioTy else Option.none
private def start : Frame := fun r => if r=0 then fullCell trioVal else .empty
private def root : LocalPlace := ⟨0,[]⟩
private def child : LocalPlace := ⟨0,[2]⟩
private def sibling : LocalPlace := ⟨0,[1]⟩
private def outerArg : Arg := ⟨root,trioTy,.inout⟩
private def innerArg : Arg := ⟨child,.nat,.inout⟩

private theorem initialOK : FrameOK g start := by
  intro r t ht
  by_cases hr : r=0
  · subst r
    have he : trioTy=t := Option.some.inj (by simpa [g] using ht)
    subst t
    simp only [start,ite_true]
    exact full_cell_ok (.prod (fun i => .nat _))
  · simp [g,hr] at ht

private def base : Machine := ⟨g,start,[]⟩
private def outerPark : Frame := Frame.put start root (emptyCell trioTy)
private def outer : Machine :=
  ⟨paramTypes [outerArg],paramFrame [fullCell trioVal],
    [⟨g,outerPark,[outerArg],[fullCell trioVal]⟩]⟩

private theorem outerPush : Push base [outerArg] outer := by
  apply Push.call
  · simp
  · intro a ha _
    trivial
  · exact .cons (.inout (by exact ⟨trioTy,rfl,rfl⟩) rfl
      (full_cell_read (.prod (fun i => .nat _)))) (.nil _)

private def innerPark : Frame := Frame.put outer.active child (emptyCell .nat)
private def inner : Machine :=
  ⟨paramTypes [innerArg],paramFrame [.full (.nat 12)],
    ⟨outer.g,innerPark,[innerArg],[.full (.nat 12)]⟩::outer.stack⟩

private theorem innerPush : Push outer [innerArg] inner := by
  apply Push.call
  · simp
  · intro a ha _
    have he : a=innerArg := by simpa using ha
    subst a
    exact ⟨outerArg,rfl,by decide⟩
  · exact .cons (.inout (by exact ⟨trioTy,rfl,rfl⟩) rfl (.nat 12)) (.nil _)

private def innerChanged : Machine :=
  ⟨inner.g,Frame.put inner.active root (.full (.nat 42)),inner.stack⟩

private theorem innerWrite : MachineStep inner innerChanged := by
  exact .replace (by exact ⟨innerArg,rfl,by decide⟩) (by exact ⟨Ty.nat,rfl,rfl⟩) (.nat 42) (Or.inl rfl)

private def returnedInner : Machine :=
  ⟨outer.g,Frame.put innerPark child (.full (.nat 42)),outer.stack⟩

private theorem innerPop : Pop innerChanged returnedInner := by
  refine Pop.done (s:=⟨outer.g,innerPark,[innerArg],[.full (.nat 12)]⟩)
    (rest:=outer.stack) (active:=innerChanged.active) (caller:=returnedInner.active)
    (ends:=[.full (.nat 42)]) ?_ ?_
  · simp [FrameRows,innerChanged,inner,Frame.put,root,paramFrame,Cell.set]
  · apply ReturnRows.cons
    · apply ReturnArg.inout (v:=.nat 42)
      · exact ⟨trioTy,by rfl,by simp [child,trioTy,Ty.at]⟩
      · simp [innerPark,outer,Frame.get,Frame.put,child,paramFrame,fullCell,trioVal,Cell.set,Cell.at,emptyCell]
      · exact .nat 42
    · exact .nil _

private def changedTrio : Val := .prod 3 (fun i => if i.val=2 then .nat 42 else .nat (10+i.val))
private def returnedOuter : Machine :=
  ⟨g,Frame.put outerPark root (fullCell changedTrio),[]⟩

private theorem changedRead : CellRead (returnedInner.active 0) changedTrio := by
  simp [returnedInner,innerPark,outer,Frame.put,child,paramFrame,fullCell,trioVal,Cell.set,emptyCell,changedTrio]
  apply CellRead.prod
  intro i
  by_cases hi : i.val=2
  · simp [hi]
    exact .nat 42
  · simp [hi]
    exact .nat _

private theorem outerPop : Pop returnedInner returnedOuter := by
  refine Pop.done (s:=⟨g,outerPark,[outerArg],[fullCell trioVal]⟩)
    (rest:=[]) (active:=returnedInner.active) (caller:=returnedOuter.active)
    (ends:=[returnedInner.active 0]) ?_ ?_
  · rfl
  · apply ReturnRows.cons
    · apply ReturnArg.inout (v:=changedTrio)
      · exact ⟨trioTy,rfl,rfl⟩
      · simp [outerPark,Frame.get,Frame.put,root,Cell.set,Cell.at]
      · exact changedRead
    · exact .nil _

theorem concrete_nested_ordinal_reborrow :
    MachineOK returnedOuter ∧
    Frame.get returnedOuter.active child=some (.full (.nat 42)) ∧
    Frame.get returnedOuter.active sibling=some (.full (.nat 11)) ∧
    Frame.get returnedOuter.active ⟨0,[0]⟩=some (.full (.nat 10)) := by
  have steps : MachineTrace base returnedOuter :=
    .cons (.push outerPush) (.cons (.push innerPush) (.cons innerWrite
      (.cons (.pop innerPop) (.cons (.pop outerPop) (.nil _)))))
  refine ⟨trace_preserves ⟨initialOK,by simp [base]⟩ steps,?_,?_,?_⟩ <;>
    simp [returnedOuter,Frame.get,Frame.put,child,sibling,root,Cell.set,Cell.at,fullCell,changedTrio]
#print axioms concrete_nested_ordinal_reborrow

theorem concrete_shared_reborrow_refused :
    ¬ ReborrowOK
      ⟨paramTypes [⟨root,trioTy,.shared⟩],paramFrame [fullCell trioVal],
        [⟨g,start,[⟨root,trioTy,.shared⟩],[fullCell trioVal]⟩]⟩ [innerArg] := by
  intro h
  obtain ⟨a,ha,hn⟩ := h innerArg (by simp) (by decide)
  have he : a=⟨root,trioTy,.shared⟩ := Option.some.inj ha.symm
  subst a
  exact hn rfl
#print axioms concrete_shared_reborrow_refused

-- Sink leaves a vacant subtree, out accepts that exact vacant shape and
-- must reinitialize all fields before returning.
private def sinkArg : Arg := ⟨child,.nat,.sink⟩
private def outArg : Arg := ⟨child,.nat,.out⟩
private def sinkPark : Frame := Frame.put start child (.empty)
private def outRestored : Frame := Frame.put sinkPark child (.full (.nat 42))

theorem concrete_sink_out :
    EnterArg g start sinkArg (.full (.nat 12)) sinkPark ∧
    EnterArg g sinkPark outArg .empty sinkPark ∧
    ReturnArg g sinkPark outArg .empty (.full (.nat 42)) outRestored ∧
    FrameOK g outRestored ∧
    Frame.get sinkPark child=some .empty ∧ Frame.get outRestored child=some (.full (.nat 42)) ∧
    Frame.get outRestored sibling=some (.full (.nat 11)) := by
  have h1 : EnterArg g start sinkArg (.full (.nat 12)) sinkPark :=
    .sink (by exact ⟨trioTy,rfl,rfl⟩) rfl (.nat 12)
  have vacant : Frame.get sinkPark child=some (emptyCell .nat) := by
    simp [sinkPark,Frame.get,Frame.put,child,start,fullCell,trioVal,Cell.set,Cell.at,emptyCell]
  have h2 : EnterArg g sinkPark outArg .empty sinkPark :=
    .out (by exact ⟨trioTy,rfl,rfl⟩) vacant
  have h3 : ReturnArg g sinkPark outArg .empty (.full (.nat 42)) outRestored :=
    .out (by exact ⟨trioTy,rfl,rfl⟩) vacant (.nat 42)
  refine ⟨h1,h2,h3,return_preserves (enter_preserves initialOK h1).1 (.nat 42) h3,vacant,?_,?_⟩ <;>
    simp [outRestored,sinkPark,Frame.get,Frame.put,child,sibling,start,fullCell,trioVal,Cell.set,Cell.at]
#print axioms concrete_sink_out

theorem concrete_moved_read_refused : ∀ v, ¬ CellRead (emptyCell .nat) v := by
  intro v h
  cases h
#print axioms concrete_moved_read_refused
end Vesper.OrdinalPlaces
