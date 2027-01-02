import OrdinaryRawTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Construct actual wire sequence by the original one-step input_bit
-- append. This is not an AIG valuation and does not use an assumed return.
def freshAppendBits (ctx : Context) (i : UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, bits => bits
  | n+1, bits => freshAppendBits ctx (i+1) n (bits.push (input_bit (ctx.next+i)))

theorem fresh_loop_forward (n slack : Nat) (ctx : Context) (kind wires i bound : UInt64)
    (bits : Array UInt64) (endIndex : i.toNat+n=bound.toNat) :
    «$block_fresh_23$fuel» (m:=Option) (slack+2+3*n) i bound bits wires ctx kind =
      some (some (make kind (freshAppendBits ctx i n bits) (truth {ctx with next:=ctx.next+wires})),
        {ctx with next:=ctx.next+wires}) := by
  induction n generalizing i bits with
  | zero =>
    have he : i=bound := UInt64.toNat_inj.mp (by simpa using endIndex)
    subst i
    exact fresh_loop_terminal slack bound bound bits wires ctx kind (by simp)
  | succ n ih =>
    have hi : i<bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hh : i.toNat+1<2^64 := by have h:=UInt64.toNat_lt bound;omega
    have hn : (i+1).toNat=i.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hh]
    rw [show slack+2+3*(n+1)=slack+2+3*n+3 by omega,
      fresh_loop_step (slack+2+3*n) i bound bits wires ctx kind hi]
    exact ih (i+1) (bits.push (input_bit (ctx.next+i))) (by rw [hn];omega)

theorem fresh_unsigned_forward (slack : Nat) (ctx : Context) (width : UInt64)
    (allowed : FreshAllowed ctx 1 width) :
    «fresh$fuel» (m:=Option) (slack+18+3*width.toNat) ctx 1 width =
      some (some (make 1 (freshAppendBits ctx 0 width.toNat #[]) (truth {ctx with next:=ctx.next+width})),
        {ctx with next:=ctx.next+width}) := by
  have hf : slack+18+3*width.toNat=slack+2+3*width.toNat+16 := by omega
  rw [hf,fresh_accepted_route (slack+2+3*width.toNat) ctx 1 width allowed]
  have hwire : freshWires 1 width=width := rfl
  rw [hwire]
  exact fresh_loop_forward width.toNat slack ctx 1 width 0 width #[] (by simp)

-- Actual scalar ordinary entry, exact residual metadata queries and
-- original projected scalar return. No whole-entry definitional reduction.
theorem ordinary_unsigned_forward (slack : Nat) (a : Ast) (p : Prover)
    (written : UInt32) (depth width : UInt64)
    (hs : type_shape a (normalizedTy a written)=shape 1 width)
    (hop : «option_payload$fuel» (m:=Option) (slack+33+3*width.toNat) a (normalizedTy a written)=some none)
    (henum : enum_of_type_at a (normalizedTy a written) depth=Option.none)
    (hseq : sequence_element a (normalizedTy a written)=none)
    (hres : «result_type$fuel» (m:=Option) (slack+27+3*width.toNat) a (normalizedTy a written)=some false)
    (allowed : FreshAllowed p.ctx 1 width) :
    «fresh_typed$fuel» (m:=Option) (slack+35+3*width.toNat) a p written depth =
      some (projectedScalar p (intern {p with ctx:={p.ctx with next:=p.ctx.next+width}}
        (make 1 (freshAppendBits p.ctx 0 width.toNat #[]) (truth {p.ctx with next:=p.ctx.next+width})))) := by
  let n:=slack+16+3*width.toNat
  have hn : n+19=slack+35+3*width.toNat := by dsimp [n];omega
  have hm : n+17=slack+33+3*width.toNat := by dsimp [n];omega
  have hr : n+11=slack+27+3*width.toNat := by dsimp [n];omega
  have hf : n+2=slack+18+3*width.toNat := by dsimp [n];omega
  have hleaf : leaf (shape 1 width)=true := by simp [leaf,typed,shape]
  have hterm : «fresh$fuel» (m:=Option) (n+2) p.ctx 1 width =
      some (some (make 1 (freshAppendBits p.ctx 0 width.toNat #[]) (truth {p.ctx with next:=p.ctx.next+width})),
        {p.ctx with next:=p.ctx.next+width}) := by rw [hf];exact fresh_unsigned_forward slack p.ctx width allowed
  rw [←hn,ordinary_leaf_dispatch (n+8) a p written depth (normalizedTy a written) (shape 1 width)
    rfl hs (by rw [show n+8+9=n+17 by omega,hm];exact hop) henum hseq
    (by rw [show n+8+3=n+11 by omega,hr];exact hres) hleaf,
    fresh_val_unsigned_dispatch n p width _ _ hterm]
  rfl

end Vesper
#print axioms Vesper.fresh_loop_forward
#print axioms Vesper.fresh_unsigned_forward
#print axioms Vesper.ordinary_unsigned_forward
