import Shape
namespace Vesper

def appendPending (p : Prover) (v : Val) (label : UInt32) : Prover :=
  {p with pending_kids:=p.pending_kids.push v, pending_labels:=p.pending_labels.push label}

def publishPair (p : Prover) (left right : Val) (ll lr : UInt32) : Prover :=
  {p with kids:=p.kids++#[left,right],labels:=p.labels++#[ll,lr]}

theorem product_publish (p : Prover) (mark : UInt64)
    (hn : (p.pending_kids.size.toUInt64 - mark) ≠ 0)
    (hw : (p.pending_kids.size.toUInt64 - mark) ≤ 256)
    (hk : p.kids.size.toUInt64 ≤ 65536) :
    make_product p mark =
      (⟨7, p.pending_kids.size.toUInt64 - mark, p.kids.size.toUInt64⟩,
       { p with kids := p.kids ++ p.pending_kids.extract mark.toNat p.pending_kids.size.toUInt64.toNat,
                labels := p.labels ++ p.pending_labels.extract mark.toNat p.pending_kids.size.toUInt64.toNat,
                pending_kids := p.pending_kids.extract 0 mark.toNat,
                pending_labels := p.pending_labels.extract 0 mark.toNat }) := by
  have hw' : ¬ (256 : UInt64) < UInt64.ofNat p.pending_kids.size - mark := UInt64.not_lt.mpr hw
  have hk' : ¬ (65536 : UInt64) < UInt64.ofNat p.kids.size := UInt64.not_lt.mpr hk
  simp [make_product,hn,hw',hk']
#print axioms product_publish

theorem pair_extract_tail {α : Type} (xs : Array α) (a b : α) :
    (xs.push a |>.push b).extract xs.size (xs.size+2)=#[a,b] := by
  have h : (xs.push a |>.push b)=xs++#[a,b] := by
    simp only [Array.push_eq_append,Array.append_assoc]; rfl
  rw [h,Array.extract_append_right]
  rfl
#print axioms pair_extract_tail

theorem pair_extract_prefix {α : Type} (xs : Array α) (a b : α) :
    (xs.push a |>.push b).extract 0 xs.size=xs := by
  have h : (xs.push a |>.push b)=xs++#[a,b] := by simp only [Array.push_eq_append,Array.append_assoc]; rfl
  rw [h,Array.extract_append_left]
  exact Array.extract_size
#print axioms pair_extract_prefix

-- Exact actual make_product on two pending fields, with balanced label
-- storage and explicit finite word ranges. No hypothetical allocation.
theorem publish_two_exact (p : Prover) (left right : Val) (ll lr : UInt32)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hpmax : p.pending_kids.size+2<2^64)
    (hkmax : p.kids.size≤65536) :
    make_product (appendPending (appendPending p left ll) right lr) p.pending_kids.size.toUInt64=
      (⟨7,2,p.kids.size.toUInt64⟩,publishPair p left right ll lr) := by
  let q := appendPending (appendPending p left ll) right lr
  have hwidth : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64=(2:UInt64) := by
    apply UInt64.toNat_inj.mp
    have hsmall : p.pending_kids.size<2^64 := by omega
    simp [q,appendPending,UInt64.toNat_sub,Nat.mod_eq_of_lt hpmax,Nat.mod_eq_of_lt hsmall]
    omega
  have hksmall : p.kids.size<2^64 := by omega
  have hk : q.kids.size.toUInt64≤65536 := by
    apply UInt64.le_iff_toNat_le.mpr
    simpa [q,appendPending,Nat.mod_eq_of_lt hksmall] using hkmax
  have hn : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≠0 := by rw [hwidth]; decide
  have hw : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≤256 := by rw [hwidth]; decide
  rw [show appendPending (appendPending p left ll) right lr=q from rfl,product_publish q p.pending_kids.size.toUInt64 hn hw hk,hwidth]
  have hsmall : p.pending_kids.size<2^64 := by omega
  have hpmaxK : p.pending_kids.size+1+1<2^64 := by omega
  have htailL : ((p.pending_labels.push ll).push lr).extract p.pending_kids.size (p.pending_kids.size+2)=#[ll,lr] := by
    rw [hpend]; exact pair_extract_tail _ _ _
  have hpreL : ((p.pending_labels.push ll).push lr).extract 0 p.pending_kids.size=p.pending_labels := by
    rw [hpend]; exact pair_extract_prefix _ _ _
  simp [q,appendPending,publishPair,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hpmaxK,
    pair_extract_tail,pair_extract_prefix,htailL,hpreL,Nat.add_assoc]
#print axioms publish_two_exact

theorem publish_pair_prefix (p : Prover) (left right : Val) (ll lr : UInt32) :
    InitPrefix p (publishPair p left right ll lr) :=
  ⟨⟨#[],by simp [publishPair]⟩,⟨#[left,right],rfl⟩,⟨#[ll,lr],rfl⟩,rfl,rfl⟩
#print axioms publish_pair_prefix

theorem publish_pair_shape (p : Prover) (left right : Val) (ll lr : UInt32) (tl tr : InitTree)
    (hl : InitShape p left tl) (hr : InitShape p right tr)
    (hbal : p.kids.size=p.labels.size) (hmax : p.kids.size≤65536) :
    InitShape (publishPair p left right ll lr) ⟨7,2,p.kids.size.toUInt64⟩ (.pair ll lr tl tr) := by
  have hsmall : p.kids.size<2^64 := by omega
  have hsmall1 : p.kids.size+1<2^64 := by omega
  have hprefix := publish_pair_prefix p left right ll lr
  have hleft := init_shape_prefix hl hprefix
  have hright := init_shape_prefix hr hprefix
  apply InitShape.pair (left:=left) (right:=right)
  · rfl
  · rfl
  · simp [publishPair,Nat.mod_eq_of_lt hsmall]
  · simp [publishPair,Nat.mod_eq_of_lt hsmall,← hbal]
  · simp [Nat.mod_eq_of_lt hsmall]; omega
  · simp [kid,publishPair,Nat.mod_eq_of_lt hsmall,«Option::unwrap_or»]
  · simp [kid,publishPair,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hsmall1,«Option::unwrap_or»]
  · simp [publishPair,Nat.mod_eq_of_lt hsmall,← hbal]
  · simp [publishPair,Nat.mod_eq_of_lt hsmall,← hbal]
  · exact hleft
  · exact hright
#print axioms publish_pair_shape

theorem actual_fresh_atom_intern (p : Prover) (t : Term) (kind width : UInt64)
    (hkind : t.kind=kind) (hw : t.bits.size=width.toNat)
    (hsmall : p.wires.size<2^64) (ht : typed (shape kind width)=true) :
    InitShape (intern p t).2 (intern p t).1 (.scalar kind width) ∧ InitPrefix p (intern p t).2 := by
  have hwidth : t.bits.size.toUInt64=width := by rw [hw]; exact UInt64.ofNat_toNat
  constructor
  · apply InitShape.atom
    · simpa [intern] using hkind
    · simpa [intern] using hwidth
    · exact ht
    · simp [intern,Nat.mod_eq_of_lt hsmall,hw]
  · exact ⟨⟨t.bits,rfl⟩,⟨#[],by simp [intern]⟩,⟨#[],by simp [intern]⟩,rfl,rfl⟩
#print axioms actual_fresh_atom_intern

end Vesper
