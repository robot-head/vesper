import OrdinaryDescriptorDispatch
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Ordinary structural schema only. Each nominal field spelling/type query
-- must be supplied by the actual metadata correspondence at the source
-- admission boundary. This is not a theorem about arbitrary name interning.
inductive OrdinaryDescriptorSchema where
  | unsigned (width : Nat)
  | product (fields : List (UInt32 × OrdinaryDescriptorSchema))

-- Exact physical descriptor interpretation, not semantic truth of any SMT
-- bit or aggregate value. Child descriptors have direct ordinal locations.
-- Product children are strictly older allocations than the parent root
-- because their whole product extent ends at or before the parent at.
inductive RealizesOrdinary (p : Prover) : OrdinaryDescriptorSchema → Val → Prop where
  | unsigned (width : Nat) (v : Val)
      (kind : v.kind=1) (bits : v.width.toNat=width)
      (positive : 0<width) (bounded : width≤128)
      (wireSpan : v.at.toNat+width≤p.wires.size)
      (addrSpan : v.at.toNat+width≤2^64) :
      RealizesOrdinary p (.unsigned width) v
  | product (fields : List (UInt32 × OrdinaryDescriptorSchema)) (v : Val)
      (children : Fin fields.length → Val)
      (kind : v.kind=7) (count : v.width.toNat=fields.length)
      (positive : 0<fields.length) (bounded : fields.length≤256)
      (kidSpan : v.at.toNat+fields.length≤p.kids.size)
      (labelSpan : v.at.toNat+fields.length≤p.labels.size)
      (addrSpan : v.at.toNat+fields.length≤2^64)
      (rows : ∀ i : Fin fields.length,
        p.kids[v.at.toNat+i.val]?=some (children i) ∧
        p.labels[v.at.toNat+i.val]?=some (fields.get i).1)
      (sub : ∀ i : Fin fields.length, RealizesOrdinary p (fields.get i).2 (children i))
      (older : ∀ i : Fin fields.length, (children i).kind=7 →
        (children i).at.toNat+(children i).width.toNat≤v.at.toNat) :
      RealizesOrdinary p (.product fields) v

theorem append_prefix_size {A : Type} {x y : Array A} (h : AppendPrefix x y) : x.size≤y.size := by
  obtain ⟨z,hz⟩ := h
  rw [hz,Array.size_append]
  omega

theorem realizes_healthy {p : Prover} {s : OrdinaryDescriptorSchema} {v : Val}
    (h : RealizesOrdinary p s v) : v.kind≠5 := by
  cases h with
  | unsigned w v kind bits positive bounded wireSpan addrSpan => rw [kind]; decide
  | product fields v children kind count positive bounded kidSpan labelSpan addrSpan rows sub older =>
    rw [kind]; decide

theorem realizes_product_span {p : Prover} {s : OrdinaryDescriptorSchema} {v : Val}
    (h : RealizesOrdinary p s v) (hk : v.kind=7) : v.at.toNat+v.width.toNat≤p.kids.size := by
  cases h with
  | unsigned w v kind bits positive bounded wireSpan addrSpan =>
    rw [kind] at hk
    contradiction
  | product fields v children kind count positive bounded kidSpan labelSpan addrSpan rows sub older =>
    simpa only [count] using kidSpan

-- Physical old descriptors stay meaningful when the actual fresh producer
-- appends arenas. No old out-of-range row is made meaningful by this lemma.
theorem realizes_arena_grow {p q : Prover} (grow : ArenaGrow p q)
    {s : OrdinaryDescriptorSchema} {v : Val}
    (h : RealizesOrdinary p s v) : RealizesOrdinary q s v := by
  induction h with
  | unsigned w v kind bits positive bounded wireSpan addrSpan =>
    exact .unsigned w v kind bits positive bounded (Nat.le_trans wireSpan (append_prefix_size grow.1)) addrSpan
  | product fields v children kind count positive bounded kidSpan labelSpan addrSpan rows sub older ih =>
    refine .product fields v children kind count positive bounded
      (Nat.le_trans kidSpan (append_prefix_size grow.2.1))
      (Nat.le_trans labelSpan (append_prefix_size grow.2.2)) addrSpan ?_ ih older
    intro i
    have hk : v.at.toNat+i.val<p.kids.size := by omega
    have hl : v.at.toNat+i.val<p.labels.size := by omega
    exact ⟨(arena_old_kid grow _ hk).trans (rows i).1,
      (arena_old_label grow _ hl).trans (rows i).2⟩

-- Actual intern returns the descriptor for the actual term's bit array;
-- source fresh-loop theorem later derives term.kind/bits.size from its
-- accepted finite wire schedule (not an assumed arbitrary scalar response).
theorem intern_realizes_unsigned (p : Prover) (t : Term) (width : Nat)
    (hk : t.kind=1) (hw : t.bits.size=width)
    (positive : 0<width) (bounded : width≤128)
    (fit : p.wires.size+t.bits.size≤2^64) :
    RealizesOrdinary (intern p t).2 (.unsigned width) (intern p t).1 := by
  have hstart : p.wires.size<2^64 := by omega
  have hwidth : t.bits.size<2^64 := by omega
  rw [intern_exact_descriptor]
  refine .unsigned width _ hk ?_ positive bounded ?_ ?_
  · change t.bits.size % 2^64=width
    rw [Nat.mod_eq_of_lt hwidth,hw]
  · change p.wires.size % 2^64+width≤(p.wires++t.bits).size
    rw [Nat.mod_eq_of_lt hstart,Array.size_append,hw]
    exact Nat.le_refl _
  · change p.wires.size % 2^64+width≤2^64
    rw [Nat.mod_eq_of_lt hstart]
    omega

-- Exact accepted product publication. The field order and raw label are
-- supplied by the actual admitted source element_type/element_label trace.
-- The child realization premise is intended to come from recursive
-- admitted child induction; it is not asserted for arbitrary input rows.
theorem publish_rows_realizes (p : Prover)
    (fields : List (UInt32 × OrdinaryDescriptorSchema)) (kids : Array Val)
    (hc : kids.size=fields.length) (positive : 0<fields.length) (bounded : fields.length≤256)
    (aligned : p.kids.size=p.labels.size) (poolBound : p.kids.size≤65536)
    (sub : ∀ i : Fin fields.length,
      RealizesOrdinary p (fields.get i).2 (kids[i.val]'(by omega))) :
    RealizesOrdinary (publishRows p kids (fields.map Prod.fst).toArray)
      (.product fields) ⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩ := by
  let labels := (fields.map Prod.fst).toArray
  let q := publishRows p kids labels
  let children : Fin fields.length → Val := fun i => kids[i.val]'(by omega)
  have hstart : p.kids.size<2^64 := by omega
  have hwidth : kids.size<2^64 := by omega
  have hlabels : labels.size=fields.length := by simp [labels]
  have grow : ArenaGrow p q :=
    let h := publish_many_prefix p kids labels
    ⟨h.1,h.2.1,h.2.2.1⟩
  refine .product fields _ children rfl ?_ positive bounded ?_ ?_ ?_ ?_ ?_ ?_
  · change kids.size % 2^64=fields.length
    rw [Nat.mod_eq_of_lt hwidth,hc]
  · change p.kids.size % 2^64+fields.length≤(p.kids++kids).size
    rw [Nat.mod_eq_of_lt hstart,Array.size_append,hc]
    exact Nat.le_refl _
  · change p.kids.size % 2^64+fields.length≤(p.labels++labels).size
    rw [Nat.mod_eq_of_lt hstart,Array.size_append,aligned,hlabels]
    exact Nat.le_refl _
  · change p.kids.size % 2^64+fields.length≤2^64
    rw [Nat.mod_eq_of_lt hstart]
    omega
  · intro i
    have hi : i.val<kids.size := by omega
    constructor
    · change (p.kids++kids)[p.kids.size % 2^64+i.val]?=some (children i)
      rw [Nat.mod_eq_of_lt hstart]
      simp [children,hi]
    · change (p.labels++labels)[p.kids.size % 2^64+i.val]?=some (fields.get i).1
      rw [Nat.mod_eq_of_lt hstart,aligned]
      simp [labels,List.get_eq_getElem]
  · intro i
    exact realizes_arena_grow grow (sub i)
  · intro i hi
    have h := realizes_product_span (sub i) hi
    change (children i).at.toNat+(children i).width.toNat≤p.kids.size % 2^64
    rw [Nat.mod_eq_of_lt hstart]
    exact h

end Vesper
#print axioms Vesper.append_prefix_size
#print axioms Vesper.realizes_healthy
#print axioms Vesper.realizes_product_span
#print axioms Vesper.realizes_arena_grow
#print axioms Vesper.intern_realizes_unsigned
#print axioms Vesper.publish_rows_realizes
