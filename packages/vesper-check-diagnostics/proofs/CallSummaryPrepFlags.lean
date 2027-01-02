import PrepTrace
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def expectedPrepBit (c : PrepContext) (completed j : Nat) : Bool :=
  if j<completed then (c.params[j]?.map (prepBit c)).getD false else false

def ExpectedPrepGate (c : PrepContext) (completed : Nat) : Prop :=
  ∃ j pm, j<completed ∧ c.params[j]?=some pm ∧ prepGate c pm=true

structure PrepFlags (c : PrepContext) (i : UInt64) (s : PrepState) : Prop where
  bounded : i.toNat≤c.count.toNat
  oldCount : s.old.size=i.toNat
  bitCount : s.moved.size=c.count.toNat
  bits : ∀ j, j<c.count.toNat → s.moved[j]?=some (expectedPrepBit c i.toNat j)
  gate : s.writes=true ↔ ExpectedPrepGate c i.toNat

theorem prep_index_succ {i bound : UInt64} (h : i<bound) :
    (i+1).toNat=i.toNat+1 := by
  have hb : bound.toNat<2^64 := bound.toNat_lt
  change i.toNat<bound.toNat at h
  rw [UInt64.toNat_add]
  change (i.toNat+1)%2^64=i.toNat+1
  exact Nat.mod_eq_of_lt (by omega)

theorem init_prep_flags (c : PrepContext) (fr : Frame) (p : Prover) :
    PrepFlags c 0 (initialPrep c fr p) := by
  constructor
  · simp
  · simp [initialPrep]
  · simp [initialPrep]
  · intro j hj
    simp [initialPrep, expectedPrepBit,hj]
  · simp [initialPrep,ExpectedPrepGate]

theorem expected_bit_other {c : PrepContext} {i j : Nat} (hne : j≠i) :
    expectedPrepBit c (i+1) j=expectedPrepBit c i j := by
  by_cases h : j<i
  · have h' : j<i+1 := by omega
    simp [expectedPrepBit,h,h']
  · have h' : ¬j<i+1 := by omega
    simp [expectedPrepBit,h,h']

theorem expected_bit_current {c : PrepContext} {i : Nat} {pm : ParamNode}
    (h : c.params[i]?=some pm) :
    expectedPrepBit c (i+1) i=prepBit c pm := by
  simp [expectedPrepBit,h]

theorem expected_gate_step {c : PrepContext} {i : Nat} {pm : ParamNode}
    (h : c.params[i]?=some pm) :
    ExpectedPrepGate c (i+1) ↔ ExpectedPrepGate c i ∨ prepGate c pm=true := by
  constructor
  · rintro ⟨j,other,hlt,hrow,hgate⟩
    by_cases hj : j=i
    · subst j
      have e : other=pm := Option.some.inj (hrow.symm.trans h)
      subst other
      exact Or.inr hgate
    · exact Or.inl ⟨j,other,by omega,hrow,hgate⟩
  · intro ha
    rcases ha with ⟨j,other,hlt,hrow,hgate⟩ | hgate
    · exact ⟨j,other,by omega,hrow,hgate⟩
    · exact ⟨i,pm,by omega,h,hgate⟩

-- Array control lemmas are separate from emitted source control.
theorem prep_set_size (xs : Array Bool) (i : Nat) (b : Bool) :
    (xs.setIfInBounds i b).size=xs.size := by
  unfold Array.setIfInBounds
  split <;> simp

theorem prep_set_current (xs : Array Bool) (i : Nat) (b : Bool) (hi : i<xs.size) :
    (xs.setIfInBounds i b)[i]?=some b := by
  simp [Array.setIfInBounds,hi]

theorem prep_set_other (xs : Array Bool) (i j : Nat) (b : Bool) (hi : i<xs.size) (hj : j≠i) :
    (xs.setIfInBounds i b)[j]?=xs[j]? := by
  simp [Array.setIfInBounds,hi,Ne.symm hj]

theorem prep_flags_step {c i s n m t} (step : PrepStep c i c.count s n m t)
    (prior : PrepFlags c i s) : PrepFlags c (i+1) t := by
  obtain ⟨active,pm,row,old,writes,moved⟩:=prep_step_effect step
  have next:=prep_index_succ active
  change i.toNat<c.count.toNat at active
  have hsize : i.toNat<s.moved.size := by rw [prior.bitCount]; exact active
  constructor
  · rw [next]; omega
  · rw [next,old,prior.oldCount]
  · rw [moved]
    split
    · exact prior.bitCount
    · rw [prep_set_size]; exact prior.bitCount
  · intro j hj
    rw [next,moved]
    by_cases here : j=i.toNat
    · subst j
      rw [expected_bit_current row]
      by_cases he : erased c.a pm.ty=true
      · simp only [he,ite_true]
        have hold:=prior.bits i.toNat active
        simp [expectedPrepBit] at hold
        simpa [prepBit,he] using hold
      · simp only [he, Bool.false_eq_true, ite_false]
        exact prep_set_current s.moved i.toNat _ hsize
    · rw [expected_bit_other here]
      by_cases he : erased c.a pm.ty=true
      · simpa only [he,ite_true] using prior.bits j hj
      · simp only [he, Bool.false_eq_true, ite_false]
        rw [prep_set_other s.moved i.toNat j _ hsize here]
        exact prior.bits j hj
  · rw [next,writes,Bool.or_eq_true,prior.gate,expected_gate_step row]

theorem prep_trace_flags {c n i s final j out} (trace : PrepTrace c n i s final j out)
    (prior : PrepFlags c i s) : PrepFlags c j out := by
  induction trace with
  | stop => exact prior
  | step step rest ih => exact ih (prep_flags_step step prior)

theorem prep_complete_flags {c n final j fr p out}
    (trace : PrepTrace c n 0 (initialPrep c fr p) (final+2) j out)
    (done : ¬j<c.count) :
    prepInit c (n+1) fr p=recheckLoop c final out ∧
    j.toNat=c.count.toNat ∧ PrepFlags c j out := by
  have flags:=prep_trace_flags trace (init_prep_flags c fr p)
  change ¬j.toNat<c.count.toNat at done
  exact ⟨actual_preparation_recheck trace done,by have h:=flags.bounded; omega,flags⟩

theorem prep_publication_moved {c j s i pm}
    (flags : PrepFlags c j s) (hi : i<j.toNat)
    (row : c.params[i]?=some pm) (he : erased c.a pm.ty=false)
    (mode : pm.pass=1 ∨ pm.pass=3) :
    s.moved[i]?=some true := by
  have hb : i<c.count.toNat := by have h:=flags.bounded; omega
  have got:=flags.bits i hb
  rw [expectedPrepBit,ite_eq_left hi,row] at got
  rcases mode with hm|hm <;> simpa [prepBit,he,hm] using got

theorem prep_inout_gate_true {c j s i pm} (flags : PrepFlags c j s)
    (hi : i<j.toNat) (row : c.params[i]?=some pm) (he : erased c.a pm.ty=false)
    (mode : pm.pass=1) : s.writes=true :=
  flags.gate.mpr ⟨i,pm,hi,row,by simp [prepGate,he,mode]⟩

end Vesper
#print axioms Vesper.prep_index_succ
#print axioms Vesper.init_prep_flags
#print axioms Vesper.expected_bit_other
#print axioms Vesper.expected_bit_current
#print axioms Vesper.expected_gate_step
#print axioms Vesper.prep_set_size
#print axioms Vesper.prep_set_current
#print axioms Vesper.prep_set_other
#print axioms Vesper.prep_flags_step
#print axioms Vesper.prep_trace_flags
#print axioms Vesper.prep_complete_flags
#print axioms Vesper.prep_publication_moved
#print axioms Vesper.prep_inout_gate_true
