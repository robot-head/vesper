import OrdinaryDescriptorModel
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- A finite admitted ordinary source execution certificate. These
-- constructors record actual branch metadata, exact resource guards and
-- real recursive source schedule. No constructor assumes a child
-- RealizesOrdinary, InitPrefix, FreshCustody or pending equality.
-- Completeness (extracting this certificate from every possible successful
-- actual ordinary source run) is separate from the planned soundness.
mutual
inductive OrdinaryRun : Ast → UInt32 → UInt64 → Nat → Prover →
    OrdinaryDescriptorSchema → Val → Prover → Prop where
  | unsigned {a written depth fuel p ty width t ctx} :
      normalizedTy a written=ty →
      type_shape a ty=shape 1 width →
      «option_payload$fuel» (m:=Option) (fuel+17) a ty=some none →
      enum_of_type_at a ty depth=Option.none →
      sequence_element a ty=none →
      «result_type$fuel» (m:=Option) (fuel+11) a ty=some false →
      «fresh$fuel» (m:=Option) (fuel+2) p.ctx 1 width=some (some t,ctx) →
      p.wires.size+t.bits.size≤2^64 →
      OrdinaryRun a written depth (fuel+19) p (.unsigned width.toNat)
        (intern {p with ctx:=ctx} t).1 (projectedScalar p (intern {p with ctx:=ctx} t)).2
  | product {a written depth fuel p ty s tail j final fields ks} :
      normalizedTy a written=ty →
      type_shape a ty=s →
      «option_payload$fuel» (m:=Option) (fuel+14) a ty=some none →
      enum_of_type_at a ty depth=Option.none →
      sequence_element a ty=none →
      «result_type$fuel» (m:=Option) (fuel+8) a ty=some false →
      leaf s=false → s.kind=7 → depth<6 →
      OrdinaryRowsRun a ty depth (element_count a ty) p.pending_kids.size.toUInt64
        fuel 0 p (tail+2) j final fields ks →
      ¬ j<element_count a ty →
      0<ks.length → ks.length≤256 →
      p.pending_kids.size=p.pending_labels.size →
      p.pending_kids.size+ks.length<2^64 →
      final.kids.size≤65536 →
      OrdinaryRun a written depth (fuel+16) p (.product fields)
        ⟨7,ks.length.toUInt64,final.kids.size.toUInt64⟩
        (publishRows (restorePending p final) ks.toArray (fields.map Prod.fst).toArray)
inductive OrdinaryRowsRun : Ast → UInt32 → UInt64 → UInt64 → UInt64 →
    Nat → UInt64 → Prover → Nat → UInt64 → Prover →
    List (UInt32 × OrdinaryDescriptorSchema) → List Val → Prop where
  | done {a ty depth bound mark fuel i p} :
      OrdinaryRowsRun a ty depth bound mark fuel i p fuel i p [] []
  | next {a ty depth bound mark fuel i p q tail j final fields ks schema item} :
      i<bound →
      PendingBudget p (fuel+3) →
      OrdinaryRun a (element_type a ty i) (depth+1) (fuel+3) p schema item q →
      OrdinaryRowsRun a ty depth bound mark fuel (i+1)
        (appendChild q item (element_label a ty i)) tail j final fields ks →
      OrdinaryRowsRun a ty depth bound mark (fuel+5) i p tail j final
        ((element_label a ty i,schema)::fields) (item::ks)
end

-- The scalar-width/term-bit producer theorem and mutually recursive
-- source soundness remain to be proved, not axioms. A precise actual
-- product read rule can be checked independently from the live descriptor.
theorem realizes_product_read {p : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {v : Val}
    (h : RealizesOrdinary p (.product fields) v) (i : Fin fields.length) :
    ∃ child, kid p v i.val.toUInt64=child ∧
      p.labels[(v.at+i.val.toUInt64).toNat]?=some (fields.get i).1 ∧
      RealizesOrdinary p (fields.get i).2 child := by
  cases h with
  | product fs v children kind count positive bounded kidSpan labelSpan addrSpan rows sub older =>
    have hi : i.val<2^64 := by omega
    have hs : v.at.toNat+i.val<2^64 := by omega
    have hi64 : i.val.toUInt64<v.width := by
      apply UInt64.lt_iff_toNat_lt.mpr
      simp [Nat.mod_eq_of_lt hi,count]
    have haddr : (v.at+i.val.toUInt64).toNat=v.at.toNat+i.val := by
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    refine ⟨children i,?_,?_,sub i⟩
    · simp [kid,kind,UInt64.not_le.mpr hi64,haddr,(rows i).1,«Option::unwrap_or»]
    · rw [haddr]
      exact (rows i).2

end Vesper
#print axioms Vesper.realizes_product_read
