import EqFreshAssume
namespace Vesper.FreshArenaActual
open Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def buildBits (ctx : Context) (i : UInt64) (count : Nat) (bits : Array UInt64) : Array UInt64 :=
  match count with
  | 0=>bits
  | k+1=>buildBits ctx (i+1) k (bits.push (input_bit (ctx.next+i)))

def freshLoop (ctx : Context) (kind wires i bound : UInt64)
    (bits : Array UInt64) (fuel : Nat) :=
  «$block_fresh_23$fuel» (m:=Option) fuel i bound bits wires ctx kind

theorem fresh_loop_step {ctx : Context} {kind wires i bound : UInt64}
    (bits : Array UInt64) (n : Nat) (inside : i<bound) :
    freshLoop ctx kind wires i bound bits (n+3)=
      freshLoop ctx kind wires (i+1) bound (bits.push (input_bit (ctx.next+i))) n := by
  simp only [freshLoop,«$block_fresh_23$fuel»,inside,decide_true,ite_true,
    «$block_fresh_24$fuel»,«$block_fresh_26$fuel»]
#print axioms fresh_loop_step

theorem fresh_loop_end {ctx : Context} {kind wires i bound : UInt64}
    (bits : Array UInt64) (n : Nat) (outside : ¬i<bound) :
    freshLoop ctx kind wires i bound bits (n+2)=
      some (some (make kind bits (truth ctx)),{ctx with next:=ctx.next+wires}) := by
  simp [freshLoop,«$block_fresh_23$fuel»,outside,«$block_fresh_25$fuel»,truth,«$block_truth_0»]
#print axioms fresh_loop_end

theorem actual_fresh_loop {ctx : Context} {kind wires i bound : UInt64}
    {count : Nat} (bits : Array UInt64) (n : Nat)
    (interval : i.toNat+count=bound.toNat) :
    freshLoop ctx kind wires i bound bits (n+3*count+2)=
      some (some (make kind (buildBits ctx i count bits) (truth ctx)),
        {ctx with next:=ctx.next+wires}) := by
  induction count generalizing i bits with
  | zero =>
    have eq:i=bound:=UInt64.toNat_inj.mp (by simpa using interval)
    subst i
    simpa [buildBits] using fresh_loop_end (ctx:=ctx) (kind:=kind) (wires:=wires) (i:=bound) (bound:=bound) bits n (by simp)
  | succ k ih =>
    have inside:i<bound:=UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next:(i+1).toNat+k=bound.toNat:=by
      rw [UInt64.toNat_add]
      have b:=bound.toNat_lt
      change (i.toNat+1)%2^64+k=bound.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have fuelEq:n+3*(k+1)+2=(n+3*k+2)+3:=by omega
    rw [fuelEq,fresh_loop_step _ _ inside]
    simpa [buildBits] using ih (i:=i+1) (bits:=bits.push (input_bit (ctx.next+i))) next
#print axioms actual_fresh_loop

theorem actual_fresh_nonbool_prefix {ctx : Context} {kind width : UInt64}
    (n : Nat) (kindNZ : kind≠0) (widthNZ : width≠0) (widthBound : ¬width>128)
    (capacity : ¬ctx.next+width>ctx.g.inputs) (noWrap : ¬ctx.next+width<ctx.next) :
    «fresh$fuel» (m:=Option) (n+16) ctx kind width=
      freshLoop ctx kind width 0 width #[] n := by
  simp only [«fresh$fuel»,«$block_fresh_0$fuel»,kindNZ,beq_iff_eq,ite_false,
    «$block_fresh_2$fuel»,«$block_fresh_3$fuel»,widthNZ,«$block_fresh_5$fuel»,
    widthBound,decide_false,«$block_fresh_6$fuel»,Bool.false_eq_true,
    «$block_fresh_8$fuel»,«$block_fresh_11$fuel»,«$block_fresh_12$fuel»,
    «$block_fresh_9$fuel»,«$block_fresh_14$fuel»,capacity,«$block_fresh_15$fuel»,
    «$block_fresh_17$fuel»,noWrap,«$block_fresh_18$fuel»,«$block_fresh_20$fuel»,
    «$block_fresh_21$fuel»,freshLoop]
  rfl
#print axioms actual_fresh_nonbool_prefix

theorem actual_fresh_nonbool {ctx : Context} {kind width : UInt64}
    (n : Nat) (kindNZ : kind≠0) (widthNZ : width≠0) (widthBound : ¬width>128)
    (capacity : ¬ctx.next+width>ctx.g.inputs) (noWrap : ¬ctx.next+width<ctx.next) :
    «fresh$fuel» (m:=Option) (n+3*width.toNat+18) ctx kind width=
      some (some (make kind (buildBits ctx 0 width.toNat #[]) (truth ctx)),
        {ctx with next:=ctx.next+width}) := by
  have f:n+3*width.toNat+18=(n+3*width.toNat+2)+16:=by omega
  rw [f,actual_fresh_nonbool_prefix _ kindNZ widthNZ widthBound capacity noWrap]
  apply actual_fresh_loop
  simp
#print axioms actual_fresh_nonbool

theorem actual_intern_append (p : Prover) (t : Term) :
    intern p t=(⟨t.kind,t.bits.size.toUInt64,p.wires.size.toUInt64⟩,
      {p with wires:=p.wires++t.bits}) := by rfl
#print axioms actual_intern_append

theorem actual_fresh_val_some {p : Prover} {s : Shape} {t : Term} {ctx : Context}
    (n : Nat) (notOpaque : s.kind≠8) (valid : typed s=true)
    (read : «fresh$fuel» (m:=Option) (n+2) p.ctx s.kind s.width=some (some t,ctx)) :
    «fresh_val$fuel» (m:=Option) (n+8) p s=some (intern {p with ctx:=ctx} t) := by
  simp [«fresh_val$fuel»,notOpaque,valid,read,actual_intern_append]
#print axioms actual_fresh_val_some

end Vesper.FreshArenaActual
