import OrdinaryTableDomain
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

theorem projected_list_count (a : Ast) (id : UInt32) (row : ListRef)
    (h : a.lists[id.toNat]?=some row) :
    (list_len a id).toNat=row.len.toNat := by
  have hi:=projected_index_exact id
  have hl:=projected_index_exact row.len
  change (match a.lists[projectedIndex id]? with
    | some l=>UInt64.ofInt (Int.ofNat l.len.toNat)
    | Option.none=>0).toNat=row.len.toNat
  rw [hi,h]
  exact hl

theorem projected_list_word (a : Ast) (id : UInt32) (row : ListRef) (i : UInt64) (word : UInt32)
    (h : a.lists[id.toNat]?=some row)
    (hi : i.toNat<row.len.toNat)
    (hw : a.pool[row.first.toNat+i.toNat]?=some word) :
    list_at a id i=word := by
  have hidx:=projected_index_exact id
  have hlen:=projected_index_exact row.len
  have hfirst:=projected_index_exact row.first
  have hmax : row.first.toNat+i.toNat<2^64 := by
    have h1:=UInt32.toNat_lt row.first
    have h2:=UInt32.toNat_lt row.len
    omega
  have hbound : ¬i≥UInt64.ofInt (Int.ofNat row.len.toNat) :=
    UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr (by change i.toNat<projectedIndex row.len; rw [hlen]; exact hi))
  have hadd : ((UInt64.ofInt (Int.ofNat row.first.toNat))+i).toNat=row.first.toNat+i.toNat := by
    rw [UInt64.toNat_add]
    change (projectedIndex row.first+i.toNat)%2^64=row.first.toNat+i.toNat
    rw [hfirst,Nat.mod_eq_of_lt hmax]
  unfold list_at
  simp only [«$block_list_at_0»,Id.run,pure]
  change (match a.lists[projectedIndex id]? with
    | some l=> «$block_list_at_2» l a i
    | Option.none=>none)=word
  rw [hidx,h]
  simp only [«$block_list_at_2»,«$block_list_at_1»,Id.run,pure,hbound,decide_false,Bool.false_eq_true,ite_false,«$block_list_at_6»,«$block_list_at_7»]
  change (a.pool[((UInt64.ofInt (Int.ofNat row.first.toNat))+i).toNat]?.getD none)=word
  rw [hadd,hw]
  rfl

-- Explicit real raw finite rows with presence and bounds; no fallback
-- child/type result is accepted. Ordered labels are separately represented.
structure ProjectedProductRows (a : Ast) (id : UInt32) (types labels : List UInt32) : Prop where
  metadata : ∃ q : TypeQuery, a.metadata[id.toNat]?=some q ∧
    ∃ tr lr : ListRef,
      a.lists[q.elements.toNat]?=some tr ∧ a.lists[q.labels.toNat]?=some lr ∧
      tr.len.toNat=types.length ∧ lr.len.toNat=labels.length ∧ types.length=labels.length ∧
      (∀ i (hi:i<types.length), a.pool[tr.first.toNat+i]?=some (types[i]'hi)) ∧
      (∀ i (hi:i<labels.length), a.pool[lr.first.toNat+i]?=some (labels[i]'hi))
theorem product_rows_project (a : Ast) (id : UInt32) (types labels : List UInt32)
    (r : ProjectedProductRows a id types labels) :
    (element_count a id).toNat=types.length ∧
    ∀ i : UInt64, ∀ hi : i.toNat<types.length,
      element_type a id i=types[i.toNat]'hi ∧ element_label a id i=labels[i.toNat]?.getD none := by
  obtain ⟨q,hq,tr,lr,ht,hl,htl,hll,eqh,getTy,getLabel⟩:=r.metadata
  have hqr:=projected_query_row a id q hq
  constructor
  · simpa [element_count,hqr,htl] using projected_list_count a q.elements tr ht
  · intro i hi
    have hj : i.toNat<labels.length := by omega
    have hty:=projected_list_word a q.elements tr i (types[i.toNat]'hi) ht (by omega) (getTy _ hi)
    have hlabel:=projected_list_word a q.labels lr i (labels[i.toNat]'hj) hl (by omega) (getLabel _ hj)
    exact ⟨by simpa [element_type,hqr] using hty,by simpa [element_label,hqr,List.getElem?_eq_getElem hj] using hlabel⟩

inductive OrdinaryRawTableTree (a : Ast) : UInt32 → UInt64 → Prop where
  | unsigned {written depth width} :
      PlainTableRow a (normalizedTy a written) (shape 1 width) →
      OrdinaryRawTableTree a written depth
  | product {written depth s types labels} :
      PlainTableRow a (normalizedTy a written) s →
      leaf s=false → s.kind=7 →
      ProjectedProductRows a (normalizedTy a written) types labels →
      (∀ i (hi:i<types.length), OrdinaryRawTableTree a (types[i]'hi) (depth+1)) →
      OrdinaryRawTableTree a written depth

theorem ordinary_domain_from_raw_table {a written depth}
    (h : OrdinaryRawTableTree a written depth) : OrdinaryDomain a written depth := by
  induction h with
  | @unsigned written depth width row =>
    exact .unsigned (plain_table_queries a (normalizedTy a written) (shape 1 width) depth row)
      (projected_shape_row a (normalizedTy a written) (shape 1 width) row.shape)
  | @product written depth s types labels row hleaf hkind raw sub ih =>
    have hs:=projected_shape_row a (normalizedTy a written) s row.shape
    obtain ⟨hc,hrows⟩:=product_rows_project a (normalizedTy a written) types labels raw
    refine .product (plain_table_queries a (normalizedTy a written) s depth row)
      (by rw [hs];exact hleaf) (by rw [hs];exact hkind) ?_
    intro i hi
    have hin : i.toNat<types.length := by rw [←hc];exact UInt64.lt_iff_toNat_lt.mp hi
    rw [(hrows i hin).1]
    exact ih i.toNat hin
end Vesper
#print axioms Vesper.projected_list_count
#print axioms Vesper.projected_list_word
#print axioms Vesper.product_rows_project
#print axioms Vesper.ordinary_domain_from_raw_table
