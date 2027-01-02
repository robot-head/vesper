import Full
namespace Vesper

inductive InitTree where
  | scalar (kind width : UInt64)
  | pair (leftLabel rightLabel : UInt32) (left right : InitTree)

-- Every metadata observation is from the supplied finite resolved type
-- table. Ordinary excludes the special branches of fresh_typed itself.
def resolvedType (a : Ast) (written : UInt32) : UInt32 := base a (resolve a written)

def ordinary (a : Ast) (ty : UInt32) : Prop :=
  option_payload a ty=none ∧
  (∀ depth : UInt64, enum_of_type_at a ty depth=Option.none) ∧
  sequence_element a ty=none ∧ result_type a ty=false ∧
  cell_type a ty=false ∧ box_type a ty=false

inductive InitMetadata (a : Ast) : UInt32 → InitTree → Prop
  | atom {written kind width}
      (plain : ordinary a (resolvedType a written))
      (shape_eq : type_shape a (resolvedType a written)=shape kind width)
      (typed_ok : typed (shape kind width)=true) :
      InitMetadata a written (.scalar kind width)
  | pair {written leftTy rightTy leftLabel rightLabel left right}
      (plain : ordinary a (resolvedType a written))
      (shape_eq : type_shape a (resolvedType a written)=shape 7 0)
      (count : ∀ f n, «element_count$fuel» (m := Option) f a (resolvedType a written)=some n → n=2)
      (left_ty : ∀ f ty, «element_type$fuel» (m := Option) f a (resolvedType a written) 0=some ty → ty=leftTy)
      (right_ty : ∀ f ty, «element_type$fuel» (m := Option) f a (resolvedType a written) 1=some ty → ty=rightTy)
      (left_label : ∀ f l, «element_label$fuel» (m := Option) f a (resolvedType a written) 0=some l → l=leftLabel)
      (right_label : ∀ f l, «element_label$fuel» (m := Option) f a (resolvedType a written) 1=some l → l=rightLabel)
      (left_ordinary : leftLabel≠4294967294 ∧ leftLabel≠4294967293 ∧ leftLabel≠4294967292)
      (right_ordinary : rightLabel≠4294967294 ∧ rightLabel≠4294967293 ∧ rightLabel≠4294967292)
      (left_plan : InitMetadata a leftTy left)
      (right_plan : InitMetadata a rightTy right) :
      InitMetadata a written (.pair leftLabel rightLabel left right)

-- An actual descriptor relation over the produced pools, rather than a
-- model heap. Atoms preserve the actual fresh wire slice; product nodes
-- have exactly two real ordinal children and actual source labels.
inductive InitShape (p : Prover) : Val → InitTree → Prop
  | atom {v kind width}
      (hkind : v.kind=kind) (hwidth : v.width=width)
      (typed_ok : typed (shape kind width)=true)
      (hspan : v.at.toNat+width.toNat≤p.wires.size) :
      InitShape p v (.scalar kind width)
  | pair {v left right leftLabel rightLabel tl tr}
      (hkind : v.kind=7) (hwidth : v.width=2)
      (hbound : v.at.toNat+2≤p.kids.size)
      (hlabelBound : v.at.toNat+2≤p.labels.size)
      (hnonwrap : v.at.toNat+1<2^64)
      (hl : kid p v 0=left) (hr : kid p v 1=right)
      (hll : p.labels[v.at.toNat]?=some leftLabel)
      (hlr : p.labels[v.at.toNat+1]?=some rightLabel)
      (left_shape : InitShape p left tl)
      (right_shape : InitShape p right tr) :
      InitShape p v (.pair leftLabel rightLabel tl tr)

def InitPrefix (p q : Prover) : Prop :=
  (∃ w : Array UInt64, q.wires = p.wires++w) ∧
  (∃ k : Array Val, q.kids = p.kids++k) ∧
  (∃ l : Array UInt32, q.labels = p.labels++l) ∧
  q.pending_kids=p.pending_kids ∧ q.pending_labels=p.pending_labels

theorem InitPrefix.refl (p : Prover) : InitPrefix p p := by
  exact ⟨⟨#[],by simp⟩,⟨#[],by simp⟩,⟨#[],by simp⟩,rfl,rfl⟩
#print axioms InitPrefix.refl

theorem InitPrefix.trans {p q r : Prover} (h : InitPrefix p q) (h' : InitPrefix q r) : InitPrefix p r := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩,hp,hpl⟩ := h
  obtain ⟨⟨w',hw'⟩,⟨k',hk'⟩,⟨l',hl'⟩,hp',hpl'⟩ := h'
  exact ⟨⟨w++w',by simp [hw',hw,Array.append_assoc]⟩,⟨k++k',by simp [hk',hk,Array.append_assoc]⟩,
    ⟨l++l',by simp [hl',hl,Array.append_assoc]⟩,hp'.trans hp,hpl'.trans hpl⟩
#print axioms InitPrefix.trans

theorem init_shape_prefix {p q v tree} (h : InitShape p v tree) (hp : InitPrefix p q) :
    InitShape q v tree := by
  obtain ⟨⟨w,hw⟩,⟨k,hk⟩,⟨l,hl⟩,_,_⟩ := hp
  induction h with
  | atom hkind hwidth htyped hspan =>
    exact .atom hkind hwidth htyped (by rw [hw,Array.size_append]; omega)
  | @pair v left right ll lr tl tr hv hwidth hbound hlabelBound hnonwrap hleft hright hll hlr left_shape right_shape ihl ihr =>
    have he0 : (v.at+0).toNat=v.at.toNat := by simp
    have he1 : (v.at+1).toNat=v.at.toNat+1 := by
      simp [UInt64.toNat_add,Nat.mod_eq_of_lt hnonwrap]
    have hread0 : kid q v 0=kid p v 0 := by
      simp [kid,hv,hwidth,hk,Array.getElem?_append_left (show v.at.toNat<p.kids.size by omega)]
    have hread1 : kid q v 1=kid p v 1 := by
      simp [kid,hv,hwidth,hk,he1,Array.getElem?_append_left (show v.at.toNat+1<p.kids.size by omega)]
    exact .pair hv hwidth (by rw [hk,Array.size_append]; omega)
      (by rw [hl,Array.size_append]; omega) hnonwrap (hread0.trans hleft) (hread1.trans hright)
      (by rw [hl,Array.getElem?_append_left (by omega)]; exact hll)
      (by rw [hl,Array.getElem?_append_left (by omega)]; exact hlr) ihl ihr
#print axioms init_shape_prefix

-- Source ordinary scalar/product descriptor kinds are nonunknown.
theorem init_shape_known {p v tree} (h : InitShape p v tree) : v.kind≠5 := by
  cases h with
  | atom hk hw ht hs =>
    rw [hk]
    intro he
    subst_vars
    simp [typed,shape,he] at ht
  | pair hk hw hb hl hn hc0 hc1 hll hlr hs0 hs1 => simp [hk]
#print axioms init_shape_known

end Vesper
