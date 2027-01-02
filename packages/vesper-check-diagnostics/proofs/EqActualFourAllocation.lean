import EqFreshArenaSegments
import EqActualAssumeCuts
import EqCommonAssumptionMeaning
namespace Vesper.EqActual
open Vesper
open Vesper.FreshArenaActual
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

-- A genuine successful actual assume_pred cutpoint. For the narrow
-- source name-operand Eq fragment, the old arena and next cursor are
-- preserved by actual read-only operand extraction and Eq-only
-- context gate changes; the corresponding encode proof must supply
-- those exact fields, not a blanket predicate-hook assumption.
structure ActualAssumptionEvent (a : Ast) (p : Prover) (reach : UInt64) (pred : Pred)
    (value : Val) (old : Array Local) (out : Prover) where
  n : Nat
  encodedState : Prover
  firstGraph : Builder
  finalGraph : Builder
  term : Term
  held : UInt64
  joined : UInt64
  ok : pred.state=1
  encode : «encode_pred$fuel» (m:=Option) (n+6) a p pred value old=
    some (some term,encodedState)
  holds : «holds$fuel» (m:=Option) (n+4) encodedState.ctx term=
    some (some held,{encodedState.ctx with g:=firstGraph})
  assume : «assume_under$fuel» (m:=Option) (n+2) {encodedState.ctx with g:=firstGraph} reach held=
    some (true,{encodedState.ctx with g:=finalGraph,assumed:=joined})
  final : out={encodedState with ctx := ({encodedState.ctx with g:=finalGraph,assumed:=joined})}
  wireReadOnly : encodedState.wires=p.wires
  nextReadOnly : encodedState.ctx.next=p.ctx.next
  prefixAssumed : encodedState.ctx.assumed=p.ctx.assumed

theorem actual_assumption_event_result {a p reach pred value old out}
    (e : ActualAssumptionEvent a p reach pred value old out) :
    «assume_pred$fuel» (m:=Option) (e.n+10) a p reach pred value old=some (true,out) := by
  exact (actual_assume_pred_some e.n e.ok e.encode e.holds e.assume).trans
    (congrArg (fun q : Prover=>some (true,q)) e.final.symm)
#print axioms actual_assumption_event_result

theorem actual_assumption_event_arena {a p reach pred value old out}
    (e : ActualAssumptionEvent a p reach pred value old out) :
    out.wires=p.wires ∧ out.ctx.next=p.ctx.next ∧ out.ctx.assumed=e.joined ∧ out.ctx.g=e.finalGraph := by
  exact ⟨(congrArg Prover.wires e.final).trans e.wireReadOnly,
    (congrArg (fun q : Prover=>q.ctx.next) e.final).trans e.nextReadOnly,
    congrArg (fun q : Prover=>q.ctx.assumed) e.final,
    congrArg (fun q : Prover=>q.ctx.g) e.final⟩
#print axioms actual_assumption_event_arena

-- Actual four allocations in source order. New0's actual source
-- assumption can update graph/assumed, but preserves the arena and
-- cursor before actual new1. This represents the narrow direct scalar
-- source writeback schedule, rather than all-at-once fictitious
-- descriptors. Caller preparation old rows and publication indices
-- must be related by the actual original apply_function event map.
structure ActualFourAllocations (a : Ast) (p0 p1 p2 p3 p4 p5 p6 : Prover)
    (s0 s1 : Shape) (x0 x1 y0 y1 : Val) (reach : UInt64)
    (pred0 pred1 : Pred) (old : Array Local) where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  guard0 : ScalarAllocGuard p0 s0
  guard1 : ScalarAllocGuard p1 s1
  guard2 : ScalarAllocGuard p2 s0
  guard3 : ScalarAllocGuard p4 s1
  old0 : «fresh_val$fuel» (m:=Option) (n0+3*s0.width.toNat+24) p0 s0=some (x0,p1)
  old1 : «fresh_val$fuel» (m:=Option) (n1+3*s1.width.toNat+24) p1 s1=some (x1,p2)
  fresh0 : «fresh_val$fuel» (m:=Option) (n2+3*s0.width.toNat+24) p2 s0=some (y0,p3)
  assume0 : ActualAssumptionEvent a p3 reach pred0 y0 old p4
  fresh1 : «fresh_val$fuel» (m:=Option) (n3+3*s1.width.toNat+24) p4 s1=some (y1,p5)
  assume1 : ActualAssumptionEvent a p5 reach pred1 y1 old p6

theorem actual_ordered_four_segments
    {a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old}
    (e : ActualFourAllocations a p0 p1 p2 p3 p4 p5 p6 s0 s1 x0 x1 y0 y1 reach pred0 pred1 old)
    (bounds : p0.wires.size+s0.width.toNat+s1.width.toNat+s0.width.toNat+s1.width.toNat<2^64) :
    x0.at.toNat=p0.wires.size ∧
    x1.at.toNat=x0.at.toNat+x0.width.toNat ∧
    y0.at.toNat=x1.at.toNat+x1.width.toNat ∧
    y1.at.toNat=y0.at.toNat+y0.width.toNat ∧
    p6.wires.size=y1.at.toNat+y1.width.toNat ∧
    WirePrefix p0 p6 ∧ WirePrefix p1 p6 ∧ WirePrefix p2 p6 ∧ WirePrefix p3 p6 ∧ WirePrefix p5 p6 := by
  obtain ⟨_,wx0,ax0,_,_⟩:=scalar_fresh_arena_state e.guard0 e.old0
  obtain ⟨_,wx1,ax1,_,_⟩:=scalar_fresh_arena_state e.guard1 e.old1
  obtain ⟨_,wy0,ay0,_,_⟩:=scalar_fresh_arena_state e.guard2 e.fresh0
  obtain ⟨_,wy1,ay1,_,_⟩:=scalar_fresh_arena_state e.guard3 e.fresh1
  obtain ⟨size1,old1⟩:=scalar_fresh_arena_growth e.guard0 e.old0
  obtain ⟨size2,old2⟩:=scalar_fresh_arena_growth e.guard1 e.old1
  obtain ⟨size3,old3⟩:=scalar_fresh_arena_growth e.guard2 e.fresh0
  obtain ⟨arena4,_,_,_⟩:=actual_assumption_event_arena e.assume0
  obtain ⟨size5,old5⟩:=scalar_fresh_arena_growth e.guard3 e.fresh1
  obtain ⟨arena6,_,_,_⟩:=actual_assumption_event_arena e.assume1
  have size4 : p4.wires.size=p3.wires.size:=congrArg Array.size arena4
  have size6 : p6.wires.size=p5.wires.size:=congrArg Array.size arena6
  have x0Nat:x0.at.toNat=p0.wires.size:=by
    rw [ax0]; change p0.wires.size%2^64=p0.wires.size; exact Nat.mod_eq_of_lt (by omega)
  have x1Nat:x1.at.toNat=p1.wires.size:=by
    rw [ax1]; change p1.wires.size%2^64=p1.wires.size; exact Nat.mod_eq_of_lt (by omega)
  have y0Nat:y0.at.toNat=p2.wires.size:=by
    rw [ay0]; change p2.wires.size%2^64=p2.wires.size; exact Nat.mod_eq_of_lt (by omega)
  have y1Nat:y1.at.toNat=p4.wires.size:=by
    rw [ay1]; change p4.wires.size%2^64=p4.wires.size; exact Nat.mod_eq_of_lt (by omega)
  have growPrefix {p q : Prover}
      (h : ∀ j<p.wires.size,q.wires[j]?=p.wires[j]?) : WirePrefix p q := by
    intro j w read
    have inside : j<p.wires.size:=by
      by_cases h:j<p.wires.size
      · exact h
      · simp [h] at read
    rw [h _ inside,read]
  have p01:=growPrefix old1
  have p12:=growPrefix old2
  have p23:=growPrefix old3
  have p34:WirePrefix p3 p4:=by intro j w read; simpa [arena4] using read
  have p45:=growPrefix old5
  have p56:WirePrefix p5 p6:=by intro j w read; simpa [arena6] using read
  have comp {u v w : Prover} (x : WirePrefix u v) (y : WirePrefix v w) : WirePrefix u w :=
    fun j bit read=>y j bit (x j bit read)
  have p36:=comp p34 (comp p45 p56)
  have p26:=comp p23 p36
  have p16:=comp p12 p26
  refine ⟨x0Nat,?_,?_,?_,?_,comp p01 p16,p16,p26,p36,p56⟩
  · rw [x0Nat,x1Nat,wx0]; exact size1
  · rw [x1Nat,y0Nat,wx1]; exact size2
  · rw [y0Nat,y1Nat,wy0]; omega
  · rw [y1Nat,wy1]; omega
#print axioms actual_ordered_four_segments

end Vesper.EqActual
