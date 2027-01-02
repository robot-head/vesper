import RealFreshLoop
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

def freshWires (kind width : UInt64) : UInt64 := if kind=0 then 1 else width
def FreshAllowed (ctx : Context) (kind width : UInt64) : Prop :=
  let wires := freshWires kind width
  wires≠0 ∧ wires≤128 ∧ (kind=0 → width=1) ∧
    ctx.next+wires≤ctx.g.inputs ∧ ctx.next≤ctx.next+wires

theorem fresh_accepted_route (fuel : Nat) (ctx : Context) (kind width : UInt64)
    (h : FreshAllowed ctx kind width) :
    «fresh$fuel» (m:=Option) (fuel+16) ctx kind width =
      «$block_fresh_23$fuel» (m:=Option) fuel 0 (freshWires kind width) #[] (freshWires kind width) ctx kind := by
  by_cases hk : kind=0
  · have h0 : (1:UInt64)≠0 ∧ (1:UInt64)≤128 ∧ width=1 ∧ ctx.next+1≤ctx.g.inputs ∧ ctx.next≤ctx.next+1 := by
      simpa [FreshAllowed,freshWires,hk] using h
    have hwidth := h0.2.2.1
    have hbound : ¬ ctx.g.inputs < ctx.next+1 := UInt64.not_lt.mpr h0.2.2.2.1
    have hwrap : ¬ ctx.next+1 < ctx.next := UInt64.not_lt.mpr h0.2.2.2.2
    simp [«fresh$fuel», freshWires,hk,hwidth,hbound,hwrap]
  · have h0 : width≠0 ∧ width≤128 ∧ ctx.next+width≤ctx.g.inputs ∧ ctx.next≤ctx.next+width := by
      simpa [FreshAllowed,freshWires,hk] using h
    have hz : width≠0 := h0.1
    have hlimit : ¬ (128:UInt64)<width := UInt64.not_lt.mpr h0.2.1
    have hbound : ¬ ctx.g.inputs<ctx.next+width := UInt64.not_lt.mpr h0.2.2.1
    have hwrap : ¬ ctx.next+width<ctx.next := UInt64.not_lt.mpr h0.2.2.2
    simp [«fresh$fuel»,freshWires,hk,hz,hlimit,hbound,hwrap]

theorem fresh_accepted_success (fuel : Nat) (ctx : Context) (kind width : UInt64)
    (t : Term) (q : Context) (allowed : FreshAllowed ctx kind width)
    (h : «fresh$fuel» (m:=Option) (fuel+16) ctx kind width=some (some t,q)) :
    t.kind=kind ∧ FreshBits ctx (freshWires kind width) t.bits ∧
      q={ctx with next:=ctx.next+freshWires kind width} ∧ t.defined=truth q := by
  rw [fresh_accepted_route fuel ctx kind width allowed] at h
  exact fresh_loop_success fuel ctx kind (freshWires kind width) 0 (freshWires kind width) #[] t q
    (UInt64.le_iff_toNat_le.mpr (by simp)) (fresh_bits_zero ctx) h
end Vesper
#print axioms Vesper.fresh_accepted_route
#print axioms Vesper.fresh_accepted_success
