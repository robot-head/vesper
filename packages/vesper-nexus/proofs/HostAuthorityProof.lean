import AuthExtract
namespace HostAuthorityProof
set_option linter.unusedSimpArgs false

open Vesper

abbrev M := Except UInt64

def specification (id : UInt64) : M UInt64 :=
  if id == 1 then .ok 1
  else if id == 2 then .ok 2
  else if id == 3 then .ok 4
  else if id == 4 then .ok 8
  else if id == 5 then .ok 16
  else if id == 6 then .ok 32
  else if id == 7 then .ok 64
  else if id == 8 then .ok 128
  else .error 2

theorem dispatch_exact (id : UInt64) :
    capability (m := M) id = specification id := by
  unfold specification capability
  split <;> simp_all [Pure.pure, Except.pure, Effect_Fail.raise, MonadExcept.throw, Except.bind, Functor.map, Except.map]
  all_goals repeat' (split <;> simp_all [Pure.pure, Except.pure, Effect_Fail.raise, MonadExcept.throw, Except.bind, Functor.map, Except.map])
  all_goals rfl

theorem final_grant (requested granted : UInt64) :
    «$block_authorize_13» (m := M) requested granted =
      if requested &&& granted = requested then Except.ok () else Except.error 38 := by
  by_cases h : requested &&& granted = requested
  · simp [permits_imports, h, Pure.pure, Bind.bind, Effect_Fail.raise, Id.run, Except.pure, Except.bind, MonadExcept.throw]
  · simp [permits_imports, h, Pure.pure, Bind.bind, Effect_Fail.raise, Id.run, Except.pure, Except.bind, MonadExcept.throw]
    rfl

theorem grant_union (a b granted : UInt64) :
    (a ||| b) &&& granted = (a ||| b) ↔
    a &&& granted = a ∧ b &&& granted = b := by
  simp only [UInt64.eq_iff_toBitVec_eq, BitVec.eq_of_getLsbD_eq_iff,
    UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  constructor
  · intro h
    constructor <;> intro i hi <;> specialize h i hi <;>
      cases h_a : a.toBitVec.getLsbD i <;> cases h_b : b.toBitVec.getLsbD i <;>
      cases h_granted : granted.toBitVec.getLsbD i <;> simp_all
  · rintro ⟨ha, hb⟩ i hi
    specialize ha i hi
    specialize hb i hi
    cases h_a : a.toBitVec.getLsbD i <;> cases h_b : b.toBitVec.getLsbD i <;>
      cases h_granted : granted.toBitVec.getLsbD i <;> simp_all

theorem every_requested_bit (requested granted : UInt64)
    (h : «$block_authorize_13» (m := M) requested granted = Except.ok ())
    (bit : UInt64) (included : bit &&& requested = bit) :
    bit &&& granted = bit := by
  rw [final_grant] at h
  split at h
  · rename_i hs
    simp only [UInt64.eq_iff_toBitVec_eq, BitVec.eq_of_getLsbD_eq_iff,
      UInt64.toBitVec_and, BitVec.getLsbD_and] at hs included ⊢
    intro i hi
    specialize hs i hi
    specialize included i hi
    cases h_bit : bit.toBitVec.getLsbD i <;> cases h_requested : requested.toBitVec.getLsbD i <;>
      cases h_granted : granted.toBitVec.getLsbD i <;> simp_all
  · contradiction

#print axioms dispatch_exact
#print axioms final_grant
#print axioms grant_union
#print axioms every_requested_bit
end HostAuthorityProof
