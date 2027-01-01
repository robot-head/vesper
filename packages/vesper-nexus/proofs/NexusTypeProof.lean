import NexusExtract
open Vesper
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Preserve the distinction between a present unmapped row and a missing
-- row at the table boundary; both translate to no identity.
theorem mapped_present (m : Array (Option UInt64)) (i : UInt64) (x : Option UInt64)
    (h : m[i.toNat]? = some x) : mapped_type m i = x := by simp [mapped_type,h]
theorem mapped_missing (m : Array (Option UInt64)) (i : UInt64)
    (h : m[i.toNat]? = none) : mapped_type m i = none := by simp [mapped_type,h]
theorem translated_absent (m : Array (Option UInt64)) : translated m none = none := rfl
theorem translated_present (m : Array (Option UInt64)) (i : UInt64) :
    translated m (some i) = mapped_type m i := rfl

theorem raw_typed_index (k : UInt8) (h : k ≥ 128) :
    indexed_kind k = some (UInt64.ofInt (Int.ofNat (k &&& 63).toNat)) := by
  simp [indexed_kind,h]

theorem raw_struct_index (k : UInt8) (h : ¬ k ≥ 128) (hs : struct_ref k = true) :
    indexed_kind k = some (UInt64.ofInt (Int.ofNat (k &&& 15).toNat)) := by
  simp [indexed_kind,h,hs]

theorem raw_array_index (k : UInt8) (h : ¬ k ≥ 128) (hs : struct_ref k = false)
    (ha : array_ref k = true) :
    indexed_kind k = some (UInt64.ofInt (Int.ofNat (k &&& 7).toNat)) := by
  simp [indexed_kind,h,hs,ha]

theorem raw_unindexed (k : UInt8) (h : ¬ k ≥ 128) (hs : struct_ref k = false)
    (ha : array_ref k = false) : indexed_kind k = none := by
  simp [indexed_kind,h,hs,ha]

-- Canonical linkage compares binder positions only after both references
-- agree on nullability and on whether they are external to the group.
theorem matching_index_decision (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64)) :
    matching_index a b x y l r m =
      if (non_null a == a) != (non_null b == b) then false
      else if x ≥ l.pos ∨ y ≥ r.pos then
        decide (x ≥ l.pos ∧ y ≥ r.pos) && (x-l.pos == y-r.pos)
      else if m.size.toUInt64 > 0 then mapped_type m x == some y
      else x == y := by
  by_cases hnull : (non_null a == a) = (non_null b == b) <;>
  by_cases hx : x ≥ l.pos <;> by_cases hy : y ≥ r.pos <;>
  by_cases hm : m.size.toUInt64 > 0 <;>
  simp [matching_index,hnull,hx,hy,hm]

theorem matching_none_left (a b : UInt8) (l r : Cursor) (m : Array (Option UInt64))
    (h : indexed_kind a = none) : matching_kind a b l r m = (a==b) := by
  simp [matching_kind,h]
theorem matching_none_right (a b : UInt8) (l r : Cursor) (m : Array (Option UInt64))
    (x : UInt64) (ha : indexed_kind a = some x) (hb : indexed_kind b = none) :
    matching_kind a b l r m = (a==b) := by simp [matching_kind,ha,hb]
theorem matching_both_indices (a b : UInt8) (l r : Cursor) (m : Array (Option UInt64))
    (x y : UInt64) (ha : indexed_kind a = some x) (hb : indexed_kind b = some y) :
    matching_kind a b l r m = matching_index a b x y l r m := by simp [matching_kind,ha,hb]

-- Complete value-position equations under the supplied raw UInt64 ranges.
theorem parameter_position (s : Signature) (i : UInt64) (h : i < s.arity) :
    value_position s i = s.params-s.base+i := by simp [value_position,h]
theorem result_position (s : Signature) (i : UInt64) (h : ¬ i < s.arity) :
    value_position s i = s.returns.pos-s.base+(i-s.arity) := by simp [value_position,h]

theorem comparable_shape (s : Signature) :
    comparable s = ((s.result != 5) && (s.result != 4)) := by
  simp [comparable]
  by_cases h : s.result = 5 <;> simp [h]

theorem subtype_reflexive (t : UInt8) : subtype t t = true := by simp [subtype]
theorem subtype_continuation : subtype 1 2 = true := rfl


-- Corollaries keep provider mapping and internal binder identity separate.
theorem binder_relative (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hnull : (non_null a == a) = (non_null b == b))
    (hl : x ≥ l.pos) (hr : y ≥ r.pos) :
    matching_index a b x y l r m = (x-l.pos == y-r.pos) := by
  rw [matching_index_decision]
  simp [hnull,hl,hr]

theorem binder_mixed_left (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64)) (hl : x ≥ l.pos) (hr : ¬ y ≥ r.pos) :
    matching_index a b x y l r m = false := by
  rw [matching_index_decision]
  by_cases h : (non_null a == a) = (non_null b == b) <;> simp [h,hl,hr]

theorem binder_mixed_right (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64)) (hl : ¬ x ≥ l.pos) (hr : y ≥ r.pos) :
    matching_index a b x y l r m = false := by
  rw [matching_index_decision]
  by_cases h : (non_null a == a) = (non_null b == b) <;> simp [h,hl,hr]

theorem binder_nullability_mismatch (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64)) (h : (non_null a == a) ≠ (non_null b == b)) :
    matching_index a b x y l r m = false := by
  rw [matching_index_decision]
  simp [h]

theorem binder_external_map (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hn : (non_null a == a) = (non_null b == b))
    (hl : ¬ x ≥ l.pos) (hr : ¬ y ≥ r.pos) (hm : m.size.toUInt64 > 0) :
    matching_index a b x y l r m = (mapped_type m x == some y) := by
  rw [matching_index_decision]
  simp [hn,hl,hr,hm]

theorem binder_external_no_mapping (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hn : (non_null a == a) = (non_null b == b))
    (hl : ¬ x ≥ l.pos) (hr : ¬ y ≥ r.pos) (hm : ¬ m.size.toUInt64 > 0) :
    matching_index a b x y l r m = (x == y) := by
  rw [matching_index_decision]
  simp [hn,hl,hr,hm]

theorem binder_external_missing_row (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hn : (non_null a == a) = (non_null b == b))
    (hl : ¬ x ≥ l.pos) (hr : ¬ y ≥ r.pos) (hm : m.size.toUInt64 > 0)
    (missing : m[x.toNat]? = none) :
    matching_index a b x y l r m = false := by
  rw [binder_external_map a b x y l r m hn hl hr hm, mapped_missing m x missing]
  rfl

theorem binder_external_missing_identity (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hn : (non_null a == a) = (non_null b == b))
    (hl : ¬ x ≥ l.pos) (hr : ¬ y ≥ r.pos) (hm : m.size.toUInt64 > 0)
    (missing : m[x.toNat]? = some none) :
    matching_index a b x y l r m = false := by
  rw [binder_external_map a b x y l r m hn hl hr hm, mapped_present m x none missing]
  rfl

theorem binder_external_exact_identity (a b : UInt8) (x y : UInt64) (l r : Cursor)
    (m : Array (Option UInt64))
    (hn : (non_null a == a) = (non_null b == b))
    (hl : ¬ x ≥ l.pos) (hr : ¬ y ≥ r.pos) (hm : m.size.toUInt64 > 0)
    (mapping : m[x.toNat]? = some (some y)) :
    matching_index a b x y l r m = true := by
  rw [binder_external_map a b x y l r m hn hl hr hm, mapped_present m x (some y) mapping]
  simp

theorem nonnull_abstract_or_aggregate (k : UInt8)
    (h : reference k = true ∨ struct_ref k = true ∨ array_ref k = true) :
    non_null k = k &&& 63 := by
  rcases h with h|h|h <;> simp [non_null,h]

theorem nonnull_typed (k : UInt8) (h : reference k = false) (hs : struct_ref k = false)
    (ha : array_ref k = false) (ht : k ≥ 128) :
    non_null k = 192 ||| k := by simp [non_null,h,hs,ha,ht]

theorem nonnull_other (k : UInt8) (h : reference k = false) (hs : struct_ref k = false)
    (ha : array_ref k = false) (ht : ¬ k ≥ 128) :
    non_null k = k := by simp [non_null,h,hs,ha,ht]
