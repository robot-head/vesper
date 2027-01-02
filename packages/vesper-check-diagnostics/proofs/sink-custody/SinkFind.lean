import SinkProof
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

theorem find_reverse_index (len j : UInt64) (h : j<len) :
    ((len-1)-j).toNat=len.toNat-1-j.toNat := by
  have hn:=UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1:UInt64)≤len := UInt64.le_iff_toNat_le.mpr (by change 1≤len.toNat;omega)
  have hsub:=UInt64.toNat_sub_of_le len 1 h1
  have hsub' : (len-1).toNat=len.toNat-1 := hsub
  have hej : j≤len-1 := UInt64.le_iff_toNat_le.mpr (by rw [hsub'];omega)
  rw [UInt64.toNat_sub_of_le _ _ hej,hsub']

theorem find_latest_loop (dist slack : Nat) (st : Proof) (name : UInt32) (len j i : UInt64)
    (range : j.toNat+dist+i.toNat+1=len.toNat)
    (hit : (bound_at st i).name=name)
    (later : ∀ k : UInt64, i<k → k<len → (bound_at st k).name≠name) :
    «$block_find_1$fuel» (m:=Option) (slack+3+5*dist) j len len name st=some i := by
  induction dist generalizing j with
  | zero =>
    have hj : j<len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hidx : (len-1)-j=i := UInt64.toNat_inj.mp (by rw [find_reverse_index len j hj];omega)
    simp [«$block_find_1$fuel»,«$block_find_2$fuel»,hj,hidx,hit]
  | succ d ih =>
    have hj : j<len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hn:=find_reverse_index len j hj
    have hmore : i<(len-1)-j := UInt64.lt_iff_toNat_lt.mpr (by rw [hn];omega)
    have hless : (len-1)-j<len := UInt64.lt_iff_toNat_lt.mpr (by rw [hn];omega)
    have hmiss:=later _ hmore hless
    have hwrap : j.toNat+1<2^64 := by
      have hb:=UInt64.toNat_lt len
      have hh:=UInt64.lt_iff_toNat_lt.mp hj
      omega
    have hnext : (j+1).toNat=j.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hwrap]
    rw [show slack+3+5*(d+1)=slack+3+5*d+5 by omega]
    simp only [«$block_find_1$fuel»,hj,decide_true,ite_true,«$block_find_2$fuel»,
      beq_eq_false_iff_ne.mpr hmiss,Bool.false_eq_true,ite_false,«$block_find_5$fuel»,«$block_find_6$fuel»,«$block_find_8$fuel»]
    exact ih (j+1) (by rw [hnext];omega)

theorem find_latest_actual (slack : Nat) (st : Proof) (name : UInt32) (i : UInt64)
    (fit : st.binds.size<2^64) (present : i.toNat<st.binds.size)
    (hit : (bound_at st i).name=name)
    (later : ∀ k : UInt64, i<k → k.toNat<st.binds.size → (bound_at st k).name≠name) :
    «find$fuel» (m:=Option) (slack+5+5*(st.binds.size-i.toNat-1)) st name=some i := by
  have hl : st.binds.size.toUInt64.toNat=st.binds.size := by simp [Nat.mod_eq_of_lt fit]
  rw [show slack+5+5*(st.binds.size-i.toNat-1)=slack+3+5*(st.binds.size-i.toNat-1)+2 by omega,
    «find$fuel»,«$block_find_0$fuel»]
  exact find_latest_loop _ slack st name st.binds.size.toUInt64 0 i (by simp [hl];omega) hit
    (fun k hk hlt=>later k hk (by have h:=UInt64.lt_iff_toNat_lt.mp hlt;rw [hl] at h;exact h))

theorem bound_at_present (st : Proof) (i : UInt64) (b : Bound)
    (h : st.binds[i.toNat]?=some b) : bound_at st i=b := by
  simp [bound_at,«$block_bound_at_0»,h]

theorem consume_same_occurrence (st : Proof) (i : UInt64) (b : Bound) (ex : Ex)
    (hi : i.toNat<st.binds.size) :
    let q:={st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b ex)}
    q.binds.size=st.binds.size ∧
    q.binds[i.toNat]?=some (consumedBound b ex) ∧
    (∀ j : Nat,j≠i.toNat → q.binds[j]?=st.binds[j]?) ∧
    q.unwinds=st.unwinds ∧ q.ok=st.ok := by
  dsimp
  refine ⟨Array.size_setIfInBounds,?_,?_,rfl,rfl⟩
  · rw [Array.getElem?_setIfInBounds]
    simp [hi]
  · intro j hj
    rw [Array.getElem?_setIfInBounds]
    simp [Ne.symm hj]

end Vesper
#print axioms Vesper.find_reverse_index
#print axioms Vesper.find_latest_loop
#print axioms Vesper.find_latest_actual
#print axioms Vesper.bound_at_present
#print axioms Vesper.consume_same_occurrence
