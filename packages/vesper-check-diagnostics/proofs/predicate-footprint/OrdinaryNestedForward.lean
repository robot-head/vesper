import ActualScalarForward
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- One direct two-child ordinary product with exact actual predecessor fuel.
-- Each child result is derived separately by its own actual source theorem,
-- not assumed in the observed-case proof. The terminal uses original
-- make_product and only the fields copied by the original block65.
def ordinaryProductTerminal (p : Prover) (mark : UInt64) : Val × Prover :=
  let v := make_product p mark
  (v.1,{p with kids:=v.2.kids,labels:=v.2.labels,pending_kids:=v.2.pending_kids,pending_labels:=v.2.pending_labels})

theorem ordinary_two_forward (tail : Nat) (a : Ast) (p q0 q1 : Prover)
    (written ty : UInt32) (depth : UInt64) (s : Shape) (v0 v1 : Val)
    (hty : normalizedTy a written=ty) (hs : type_shape a ty=s)
    (hop : «option_payload$fuel» (m:=Option) (tail+26) a ty=some none)
    (henum : enum_of_type_at a ty depth=Option.none)
    (hseq : sequence_element a ty=none)
    (hres : «result_type$fuel» (m:=Option) (tail+20) a ty=some false)
    (hleaf : leaf s=false) (hk : s.kind=7) (hd : depth<6)
    (count : element_count a ty=2)
    (first : «fresh_typed$fuel» (m:=Option) (tail+10) a p
      (element_type a ty 0) (depth+1)=some (v0,q0))
    (h0 : v0.kind≠5)
    (second : «fresh_typed$fuel» (m:=Option) (tail+5) a
      (appendChild q0 v0 (element_label a ty 0))
      (element_type a ty 1) (depth+1)=some (v1,q1))
    (h1 : v1.kind≠5) :
    «fresh_typed$fuel» (m:=Option) (tail+28) a p written depth =
      some (ordinaryProductTerminal
        (appendChild q1 v1 (element_label a ty 1)) p.pending_kids.size.toUInt64) := by
  rw [show tail+28=tail+12+16 by omega,
      ordinary_product_dispatch (tail+12) a p written depth ty s hty hs
      (by simpa only [Nat.add_assoc] using hop) henum hseq
      (by simpa only [Nat.add_assoc] using hres) hleaf hk hd,count]
  rw [show tail+12=tail+7+5 by omega,
      fresh_ordinary_iteration (tail+7) 0 2 p.pending_kids.size.toUInt64
        ty a depth p q0 v0 (by decide) (by simpa only [Nat.add_assoc] using first) h0]
  change «$block_fresh_typed_63$fuel» (m:=Option) (tail+7) 1 2 p.pending_kids.size.toUInt64
    ty a depth (appendChild q0 v0 (element_label a ty 0)) = _
  rw [show tail+7=tail+2+5 by omega,
      fresh_ordinary_iteration (tail+2) 1 2 p.pending_kids.size.toUInt64
        ty a depth (appendChild q0 v0 (element_label a ty 0)) q1 v1
        (by decide) (by simpa only [Nat.add_assoc] using second) h1]
  change «$block_fresh_typed_63$fuel» (m:=Option) (tail+2) 2 2 p.pending_kids.size.toUInt64 ty a depth
    (appendChild q1 v1 (element_label a ty 1)) = _
  rw [show tail+2=tail+1+1 by omega,
      fresh_ordinary_terminal_dispatch (tail+1) 2 2 p.pending_kids.size.toUInt64
        ty a depth (appendChild q1 v1 (element_label a ty 1)) (by decide),
      fresh_terminal_projected tail]
  rfl

end Vesper
#print axioms Vesper.ordinary_two_forward
