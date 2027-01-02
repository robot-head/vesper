import PendingJoin
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

def normalizedTy (a : Ast) (written : UInt32) := base a (resolve a written)
def projectedScalar (p : Prover) (r : Val × Prover) : Val × Prover :=
  (r.1,{p with ctx:=r.2.ctx,wires:=r.2.wires})

-- Original entry dispatch: exact residuals 9 and 3 for the read-only
-- option/result metadata queries, 11 total successor decrements to fresh_val.
theorem ordinary_leaf_dispatch (fuel : Nat) (a : Ast) (p : Prover)
    (written : UInt32) (depth : UInt64) (ty : UInt32) (s : Shape)
    (hty : normalizedTy a written=ty) (hs : type_shape a ty=s)
    (hop : «option_payload$fuel» (m:=Option) (fuel+9) a ty = some none)
    (henum : enum_of_type_at a ty depth=Option.none)
    (hseq : sequence_element a ty=none)
    (hres : «result_type$fuel» (m:=Option) (fuel+3) a ty=some false)
    (hleaf : leaf s=true) :
    «fresh_typed$fuel» (m:=Option) (fuel+11) a p written depth =
      («fresh_val$fuel» (m:=Option) fuel p s).bind fun (v,q) => some (projectedScalar p (v,q)) := by
  have hbase : base a (resolve a written)=ty := hty
  simp only [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hbase,hs,hop,
    Bind.bind,Option.bind,bne_self_eq_false,Bool.false_eq_true,ite_false,
    «$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,henum,
    «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,hseq,
    «$block_fresh_typed_24$fuel»,«$block_fresh_typed_25$fuel»,hres,
    «$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,ite_true,
    «$block_fresh_typed_52$fuel»,Pure.pure,projectedScalar]

-- Ordinary direct product branch; metadata s is actual resolved type shape,
-- not a synthetic tree. The source depth guard is 6, and mark is captured
-- from the original pending arena length, not a caller's chosen address.
theorem ordinary_product_dispatch (fuel : Nat) (a : Ast) (p : Prover)
    (written : UInt32) (depth : UInt64) (ty : UInt32) (s : Shape)
    (hty : normalizedTy a written=ty) (hs : type_shape a ty=s)
    (hop : «option_payload$fuel» (m:=Option) (fuel+14) a ty = some none)
    (henum : enum_of_type_at a ty depth=Option.none)
    (hseq : sequence_element a ty=none)
    (hres : «result_type$fuel» (m:=Option) (fuel+8) a ty=some false)
    (hleaf : leaf s=false) (hkind : s.kind=7) (hd : depth<6) :
    «fresh_typed$fuel» (m:=Option) (fuel+16) a p written depth =
      «$block_fresh_typed_63$fuel» (m:=Option) fuel 0 (element_count a ty)
        p.pending_kids.size.toUInt64 ty a depth p := by
  have hbase : base a (resolve a written)=ty := hty
  have hn : ¬ depth ≥ 6 := UInt64.not_le.mpr hd
  simp only [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hbase,hs,hop,
    Bind.bind,Option.bind,bne_self_eq_false,Bool.false_eq_true,ite_false,
    «$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,henum,
    «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,hseq,
    «$block_fresh_typed_24$fuel»,«$block_fresh_typed_25$fuel»,hres,
    «$block_fresh_typed_32$fuel»,«$block_fresh_typed_33$fuel»,hleaf,
    «$block_fresh_typed_53$fuel»,«$block_fresh_typed_54$fuel»,hkind,
    «$block_fresh_typed_57$fuel»,hn,decide_false,
    «$block_fresh_typed_58$fuel»,«$block_fresh_typed_60$fuel»,«$block_fresh_typed_61$fuel»]

-- Actual scalar producer route. The scalar fresh loop's complete term width
-- theorem must be checked separately at its exact emitted recurrence; this
-- theorem only composes the actual successful term response and intern.
theorem fresh_val_unsigned_dispatch (fuel : Nat) (p : Prover) (width : UInt64)
    (t : Term) (ctx : Context)
    (h : «fresh$fuel» (m:=Option) (fuel+2) p.ctx 1 width = some (some t,ctx)) :
    «fresh_val$fuel» (m:=Option) (fuel+8) p (shape 1 width) =
      some (intern {p with ctx:=ctx} t) := by
  simp [«fresh_val$fuel»,shape,typed,h]
  rfl


-- Pure original intern copies actual term bits into the original wire arena.
theorem intern_exact_descriptor (p : Prover) (t : Term) :
    intern p t = (⟨t.kind,t.bits.size.toUInt64,p.wires.size.toUInt64⟩,
      {p with wires:=p.wires++t.bits}) := rfl

end Vesper
#print axioms Vesper.ordinary_leaf_dispatch
#print axioms Vesper.ordinary_product_dispatch
#print axioms Vesper.fresh_val_unsigned_dispatch
#print axioms Vesper.intern_exact_descriptor
