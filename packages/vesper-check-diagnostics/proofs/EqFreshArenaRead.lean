import EqFreshArenaProof
namespace Vesper.FreshArenaActual
open Vesper
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

theorem build_bits_size (ctx : Context) (i : UInt64) (count : Nat) (bits : Array UInt64) :
    (buildBits ctx i count bits).size=bits.size+count := by
  induction count generalizing i bits with
  | zero=>simp [buildBits]
  | succ k ih=>simp [buildBits,ih]; omega
#print axioms build_bits_size

theorem build_bits_old (ctx : Context) (i : UInt64) (count : Nat) (bits : Array UInt64)
    {j : Nat} (inside : j<bits.size) :
    (buildBits ctx i count bits)[j]?=bits[j]? := by
  induction count generalizing i bits with
  | zero=>rfl
  | succ k ih=>
    unfold buildBits
    rw [ih (i:=i+1) (bits:=bits.push (input_bit (ctx.next+i))) (by simp; omega)]
    simp [Array.getElem?_push,inside,show j≠bits.size by omega]
#print axioms build_bits_old

theorem build_bits_new (ctx : Context) (i : UInt64) (count : Nat) (bits : Array UInt64)
    {j : Nat} (inside : j<count) (bound : i.toNat+count<2^64) :
    (buildBits ctx i count bits)[bits.size+j]?=
      some (input_bit (ctx.next+(i.toNat+j).toUInt64)) := by
  induction count generalizing i bits j with
  | zero=>omega
  | succ k ih=>
    unfold buildBits
    cases j with
    | zero =>
      have sz : bits.size<(bits.push (input_bit (ctx.next+i))).size:=by simp
      simp only [Nat.add_zero]
      rw [build_bits_old _ _ _ _ sz]
      simp
    | succ j=>
      have step : (i+1).toNat=i.toNat+1:=by
        rw [UInt64.toNat_add]
        change (i.toNat+1)%2^64=i.toNat+1
        exact Nat.mod_eq_of_lt (by omega)
      have next : (i+1).toNat+k<2^64:=by rw [step]; omega
      have hi:j<k:=by omega
      have h:=ih (i:=i+1) (bits:=bits.push (input_bit (ctx.next+i))) hi next
      simp only [Array.size_push] at h
      have idx:bits.size+(j+1)=bits.size+1+j:=by omega
      rw [idx,h,step]
      congr 4
      omega
#print axioms build_bits_new

-- Actual fresh value formation: original Context is modified only in
-- next; actual wire arena receives exactly the newly allocated word.
theorem actual_scalar_fresh_val {p : Prover} {s : Shape}
    (n : Nat) (kind : s.kind=1 ∨ s.kind=2)
    (widthNZ : s.width≠0) (widthBound : ¬s.width>128)
    (capacity : ¬p.ctx.next+s.width>p.ctx.g.inputs)
    (noWrap : ¬p.ctx.next+s.width<p.ctx.next) :
    «fresh_val$fuel» (m:=Option) (n+3*s.width.toNat+24) p s=
      some (⟨s.kind,s.width,p.wires.size.toUInt64⟩,
        {p with ctx := ({ p.ctx with next := p.ctx.next+s.width }), wires := p.wires++buildBits p.ctx 0 s.width.toNat #[]}) := by
  have kindNZ : s.kind≠0:=by rcases kind with h|h <;> simp [h]
  have notOpaque : s.kind≠8:=by rcases kind with h|h <;> simp [h]
  have valid : typed s=true:=by rcases kind with h|h <;> simp [typed,h]
  let t:=make s.kind (buildBits p.ctx 0 s.width.toNat #[]) (truth p.ctx)
  have read:=actual_fresh_nonbool (ctx:=p.ctx) (kind:=s.kind) (width:=s.width) n kindNZ widthNZ widthBound capacity noWrap
  have fuelEq:n+3*s.width.toNat+24=(n+3*s.width.toNat+16)+8:=by omega
  rw [fuelEq,actual_fresh_val_some _ notOpaque valid read,actual_intern_append]
  have size : (buildBits p.ctx 0 s.width.toNat #[]).size=s.width.toNat:=by
    simpa using build_bits_size p.ctx 0 s.width.toNat #[]
  simp [make,«$block_make_0»,size]
#print axioms actual_scalar_fresh_val

end Vesper.FreshArenaActual
