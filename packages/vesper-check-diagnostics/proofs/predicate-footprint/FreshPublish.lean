import AssumePredCommon
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

-- Common emitted Prover: actual immutable custody and append-only arena
-- projections are separate, since fresh production intentionally grows
-- wires/kids/labels, and uses then restores pending storage.
def freshProtected (p : Prover) :=
  (p.loan_path,p.owned,p.unpacking,p.marker,p.wide_lits,p.proofs,p.declined,
    p.quiet,p.approximate,p.while_proof,p.failure)

def FreshPreservesState {A : Type} (p : Prover) (r : Option (A × Prover)) : Prop :=
  ∀ a q, r=some (a,q) → freshProtected q=freshProtected p

theorem fresh_state_pair_result {A : Type} {p : Prover} {r : Option (A × Prover)}
    (H : FreshPreservesState p r) (row : A × Prover) (h : r=some row) :
    freshProtected row.2=freshProtected p := by
  rcases row with ⟨a,q⟩
  exact H a q h

def FreshCustody (p q : Prover) : Prop :=
  p.loan_path=q.loan_path ∧ p.owned=q.owned ∧ p.unpacking=q.unpacking ∧
  p.marker=q.marker ∧ p.wide_lits=q.wide_lits ∧ p.proofs=q.proofs ∧
  p.declined=q.declined ∧ p.quiet=q.quiet ∧ p.approximate=q.approximate ∧
  p.while_proof=q.while_proof ∧ p.failure=q.failure

def InitPrefix (p q : Prover) : Prop :=
  (∃ w : Array UInt64, q.wires=p.wires++w) ∧
  (∃ k : Array Val, q.kids=p.kids++k) ∧
  (∃ l : Array UInt32, q.labels=p.labels++l) ∧
  q.pending_kids=p.pending_kids ∧ q.pending_labels=p.pending_labels

theorem fresh_custody_refl (p : Prover) : FreshCustody p p := by
  simp [FreshCustody]

theorem fresh_custody_trans {p q r : Prover} (h : FreshCustody p q) (h' : FreshCustody q r) :
    FreshCustody p r := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  obtain ⟨j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11⟩ := h'
  exact ⟨h1.trans j1,h2.trans j2,h3.trans j3,h4.trans j4,h5.trans j5,h6.trans j6,
    h7.trans j7,h8.trans j8,h9.trans j9,h10.trans j10,h11.trans j11⟩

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

def appendRows (p : Prover) (kids : Array Val) (labels : Array UInt32) : Prover :=
  {p with pending_kids:=p.pending_kids++kids,pending_labels:=p.pending_labels++labels}

def publishRows (p : Prover) (kids : Array Val) (labels : Array UInt32) : Prover :=
  {p with kids:=p.kids++kids, labels:=p.labels++labels}

theorem publish_many_exact (p : Prover) (kids : Array Val) (labels : Array UInt32)
    (hcount : 0<kids.size) (hlimit : kids.size≤256)
    (hrows : kids.size=labels.size)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hmax : p.pending_kids.size+kids.size<2^64) (hpool : p.kids.size≤65536) :
    make_product (appendRows p kids labels) p.pending_kids.size.toUInt64 =
      (⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩,publishRows p kids labels) := by
  let q := appendRows p kids labels
  have hsmall : p.pending_kids.size<2^64 := by omega
  have hrowSmall : kids.size<2^64 := by omega
  have hstoreSmall : p.kids.size<2^64 := by omega
  have hwidth : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64=kids.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [q,appendRows,UInt64.toNat_sub,Nat.mod_eq_of_lt hmax,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hrowSmall]
    omega
  have hkn : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≠0 := by
    rw [hwidth]
    have hpos : (0:UInt64)<kids.size.toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by simpa [Nat.mod_eq_of_lt hrowSmall] using hcount)
    intro hz
    rw [hz] at hpos
    simp at hpos
  have hkw : q.pending_kids.size.toUInt64-p.pending_kids.size.toUInt64≤256 := by
    rw [hwidth]
    apply UInt64.le_iff_toNat_le.mpr
    simpa [Nat.mod_eq_of_lt hrowSmall] using hlimit
  have hk : q.kids.size.toUInt64≤65536 := by
    apply UInt64.le_iff_toNat_le.mpr
    simpa [q,appendRows,Nat.mod_eq_of_lt hstoreSmall] using hpool
  rw [show appendRows p kids labels=q from rfl,product_publish q p.pending_kids.size.toUInt64 hkn hkw hk,hwidth]
  have htailK : (p.pending_kids++kids).extract p.pending_kids.size (p.pending_kids.size+kids.size)=kids := by
    rw [Array.extract_append_right]
    exact Array.extract_size
  have htailL : (p.pending_labels++labels).extract p.pending_kids.size (p.pending_kids.size+kids.size)=labels := by
    rw [hpend,hrows,Array.extract_append_right]
    exact Array.extract_size
  have hpreK : (p.pending_kids++kids).extract 0 p.pending_kids.size=p.pending_kids := by
    rw [Array.extract_append_left]
    exact Array.extract_size
  have hpreL : (p.pending_labels++labels).extract 0 p.pending_kids.size=p.pending_labels := by
    rw [hpend,Array.extract_append_left]
    exact Array.extract_size
  simp [q,appendRows,publishRows,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hmax,htailK,htailL,hpreK,hpreL]
#print axioms publish_many_exact

theorem publish_many_prefix (p : Prover) (kids : Array Val) (labels : Array UInt32) :
    InitPrefix p (publishRows p kids labels) :=
  ⟨⟨#[],by simp [publishRows]⟩,⟨kids,rfl⟩,⟨labels,rfl⟩,rfl,rfl⟩
#print axioms publish_many_prefix

theorem publish_many_ordinal (p : Prover) (kids : Array Val) (labels : Array UInt32)
    (hrows : kids.size=labels.size) (hbal : p.kids.size=p.labels.size)
    (hpool : p.kids.size≤65536) (hlimit : kids.size≤256)
    (i : Nat) (hi : i<kids.size) :
    kid (publishRows p kids labels) ⟨7,kids.size.toUInt64,p.kids.size.toUInt64⟩ i.toUInt64 = kids[i] ∧
    (publishRows p kids labels).labels[p.kids.size+i]?=some (labels[i]'(by omega)) := by
  have hs : p.kids.size<2^64 := by omega
  have hw : kids.size<2^64 := by omega
  have hi' : i<2^64 := by omega
  have hadd : p.kids.size+i<2^64 := by omega
  have hlt : i.toUInt64<kids.size.toUInt64 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    simpa [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hw] using hi
  have haddr : (p.kids.size.toUInt64+i.toUInt64).toNat=p.kids.size+i := by
    simp [UInt64.toNat_add,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hadd]
  constructor
  · simp [kid,publishRows,UInt64.not_le.mpr hlt,haddr,«Option::unwrap_or»,hi]
  · simp [publishRows,hbal,Array.getElem?_append_right]
#print axioms publish_many_ordinal


-- Exact production rollback branch. A pre-existing pending prefix must fit
-- the actual mark; it is not a claim that the append-only arenas roll back.
theorem abandon_known_prefix (p : Prover) (ks : Array Val) (ls : Array UInt32)
    (hpend : p.pending_kids.size=p.pending_labels.size)
    (hfit : p.pending_kids.size<2^64) :
    abandon_product (appendRows p ks ls) p.pending_kids.size.toUInt64 = (unknown,p) := by
  have hk : (p.pending_kids++ks).extract 0 p.pending_kids.size=p.pending_kids := by
    rw [Array.extract_append_left]
    exact Array.extract_size
  have hl : (p.pending_labels++ls).extract 0 p.pending_kids.size=p.pending_labels := by
    rw [hpend,Array.extract_append_left]
    exact Array.extract_size
  simp [abandon_product,appendRows,Nat.mod_eq_of_lt hfit,hk,hl]

theorem publish_rows_custody (p : Prover) (ks : Array Val) (ls : Array UInt32) :
    FreshCustody p (publishRows p ks ls) := by
  simp [FreshCustody,publishRows]
theorem append_rows_custody (p : Prover) (ks : Array Val) (ls : Array UInt32) :
    FreshCustody p (appendRows p ks ls) := by
  simp [FreshCustody,appendRows]

end Vesper
#print axioms Vesper.fresh_custody_refl
#print axioms Vesper.fresh_custody_trans
#print axioms Vesper.abandon_known_prefix
#print axioms Vesper.publish_rows_custody
#print axioms Vesper.append_rows_custody
#print axioms Vesper.fresh_state_pair_result
