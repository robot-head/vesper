import OrdinaryPlainQueries
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

def projectedIndex (id : UInt32) : Nat := (UInt64.ofInt (Int.ofNat id.toNat)).toNat

theorem projected_index_exact (id : UInt32) : projectedIndex id=id.toNat := by
  unfold projectedIndex
  simp [UInt64.ofInt]
  have h:=UInt32.toNat_lt id
  omega

theorem projected_shape_row (a : Ast) (id : UInt32) (s : Shape)
    (row : a.shapes[id.toNat]?=some s) : type_shape a id=s := by
  have hi:=projected_index_exact id
  change (a.shapes[projectedIndex id]?.getD unknown_shape)=s
  rw [hi,row]
  rfl

theorem projected_query_row (a : Ast) (id : UInt32) (row : TypeQuery)
    (h : a.metadata[id.toNat]?=some row) : query a id=row := by
  have hi:=projected_index_exact id
  change (a.metadata[projectedIndex id]?.getD _)=row
  rw [hi,h]
  rfl

theorem projected_enum_none_row (a : Ast) (id : UInt32) (depth : UInt64) (info : EnumInfo)
    (row : a.enum_types[id.toNat]?=some info) (hn : info.name=none) :
    enum_of_type_at a id depth=Option.none := by
  have hi:=projected_index_exact id
  by_cases hd : depth≥6
  · simp [enum_of_type_at,hd]
  · simp [enum_of_type_at,hd]
    change (match a.enum_types[projectedIndex id]? with | some e=>if e.name=none then Option.none else some e | Option.none=>Option.none)=Option.none
    rw [hi,row]
    simp [hn]

-- Finite static metadata publication in the explicit read-only source table
-- interface. Row presence, no-enum and sequence classifications, and exact
-- projected shape are data, not assumed query response theorems. Production
-- observed metadata mapping remains a separate input relation.
structure PlainTableRow (a : Ast) (id : UInt32) (s : Shape) : Prop where
  plain : PlainArguments a id
  shape : a.shapes[id.toNat]?=some s
  sequence : ∃ row : TypeQuery, a.metadata[id.toNat]?=some row ∧ row.sequence_element=none
  enumRow : ∃ info : EnumInfo, a.enum_types[id.toNat]?=some info ∧ info.name=none

theorem plain_table_queries (a : Ast) (id : UInt32) (s : Shape) (depth : UInt64)
    (h : PlainTableRow a id s) : OrdinaryQueries a id depth := by
  obtain ⟨row,hr,hs⟩:=h.sequence
  obtain ⟨info,he,hn⟩:=h.enumRow
  exact ordinary_queries_from_plain a id depth h.plain
    (projected_enum_none_row a id depth info he hn)
    (by simp [sequence_element,projected_query_row a id row hr,hs])

inductive OrdinaryTableTree (a : Ast) : UInt32 → UInt64 → Prop where
  | unsigned {written depth width} :
      PlainTableRow a (normalizedTy a written) (shape 1 width) →
      OrdinaryTableTree a written depth
  | product {written depth s} :
      PlainTableRow a (normalizedTy a written) s →
      leaf s=false → s.kind=7 →
      (∀ i : UInt64, i<element_count a (normalizedTy a written) →
        OrdinaryTableTree a (element_type a (normalizedTy a written) i) (depth+1)) →
      OrdinaryTableTree a written depth

theorem ordinary_domain_from_table {a written depth}
    (h : OrdinaryTableTree a written depth) : OrdinaryDomain a written depth := by
  induction h with
  | @unsigned written depth width row =>
    exact .unsigned (plain_table_queries a (normalizedTy a written) (shape 1 width) depth row)
      (projected_shape_row a (normalizedTy a written) (shape 1 width) row.shape)
  | @product written depth s row hleaf hkind sub ih =>
    have hs:=projected_shape_row a (normalizedTy a written) s row.shape
    exact .product (plain_table_queries a (normalizedTy a written) s depth row)
      (by rw [hs];exact hleaf) (by rw [hs];exact hkind) ih

end Vesper
#print axioms Vesper.projected_index_exact
#print axioms Vesper.projected_shape_row
#print axioms Vesper.projected_query_row
#print axioms Vesper.projected_enum_none_row
#print axioms Vesper.plain_table_queries
#print axioms Vesper.ordinary_domain_from_table
