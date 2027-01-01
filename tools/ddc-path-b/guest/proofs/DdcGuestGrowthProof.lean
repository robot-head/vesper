import GuestGrowthExtract

namespace Vesper.DdcGuestGrowthProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616

def requested (length extra : UInt64) : Nat := length.toNat+extra.toNat

def validRequest (length capacity extra : UInt64) : Prop :=
  length.toNat≤capacity.toNat ∧ requested length extra<M

instance (length capacity extra : UInt64) : Decidable (validRequest length capacity extra) := by
  unfold validRequest
  infer_instance

def reserveNoGrowth (length capacity extra : UInt64) : Prop :=
  length.toNat≤capacity.toNat ∧ extra.toNat≤capacity.toNat-length.toNat

def capacitySpec (length capacity extra : UInt64) : Nat :=
  if validRequest length capacity extra then
    if 2*capacity.toNat<M then max (requested length extra) (2*capacity.toNat)
    else requested length extra
  else 0

theorem need_wrap (length extra : UInt64) :
    (length+extra).toNat=requested length extra%M := by
  rw [UInt64.toNat_add]
  rfl

theorem need_overflow (length extra : UInt64) :
    length+extra<length ↔ M≤requested length extra := by
  rw [UInt64.lt_iff_toNat_lt,need_wrap]
  unfold requested
  have hl:=length.toNat_lt
  have he:=extra.toNat_lt
  simp only [M] at *
  omega

theorem need_exact (length extra : UInt64) (h:requested length extra<M) :
    (length+extra).toNat=requested length extra := by
  rw [need_wrap,Nat.mod_eq_of_lt h]

theorem double_safe (capacity : UInt64) :
    capacity≤capacity+capacity ↔ 2*capacity.toNat<M := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_add]
  have hc:=capacity.toNat_lt
  simp only [M] at *
  omega

theorem double_exact (capacity : UInt64) (h:2*capacity.toNat<M) :
    (capacity+capacity).toNat=2*capacity.toNat := by
  rw [UInt64.toNat_add]
  change (capacity.toNat+capacity.toNat)%M=2*capacity.toNat
  rw [Nat.mod_eq_of_lt (by omega : capacity.toNat+capacity.toNat<M)]
  omega

theorem source_route (length capacity extra : UInt64) :
    grow length capacity extra =
      if capacity<length ∨ length+extra<length then 0
      else if capacity≤capacity+capacity ∧ length+extra<capacity+capacity then capacity+capacity
      else length+extra := by
  simp [grow,Id.run,pure]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

theorem grow_exact (length capacity extra : UInt64) :
    (grow length capacity extra).toNat=capacitySpec length capacity extra := by
  rw [source_route]
  by_cases hv:validRequest length capacity extra
  · have hl:¬capacity<length := by
      rw [UInt64.lt_iff_toNat_lt]
      unfold validRequest at hv
      omega
    have hn:¬length+extra<length := by
      rw [need_overflow]
      exact Nat.not_le.mpr hv.2
    simp [hl,hn,capacitySpec,hv]
    by_cases hd:2*capacity.toNat<M
    · have hs:= (double_safe capacity).mpr hd
      have hneed:=need_exact length extra hv.2
      have hdouble:=double_exact capacity hd
      by_cases hsmall:requested length extra<2*capacity.toNat
      · have hlt:length+extra<capacity+capacity := by
          rw [UInt64.lt_iff_toNat_lt,hneed,hdouble]
          exact hsmall
        simp [hs,hlt,hd,hdouble,show requested length extra≤2*capacity.toNat by omega]
      · have hlt:¬length+extra<capacity+capacity := by
          rw [UInt64.lt_iff_toNat_lt,hneed,hdouble]
          exact hsmall
        simp [hs,hlt,hd,hneed,show 2*capacity.toNat≤requested length extra by omega]
    · have hs:¬capacity≤capacity+capacity := fun h=>hd ((double_safe capacity).mp h)
      simp [hs,hd,need_exact length extra hv.2]
  · have hf:capacity<length ∨ length+extra<length := by
      rw [UInt64.lt_iff_toNat_lt,need_overflow]
      unfold validRequest at hv
      omega
    simp [hf,capacitySpec,hv]

theorem invalid_zero (length capacity extra : UInt64)
    (h:¬validRequest length capacity extra) :
    grow length capacity extra=0 := by
  rw [←UInt64.toNat_inj,grow_exact]
  simp [capacitySpec,h]

theorem valid_at_least_requested (length capacity extra : UInt64)
    (h:validRequest length capacity extra) :
    requested length extra≤(grow length capacity extra).toNat := by
  rw [grow_exact]
  simp [capacitySpec,h]
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

theorem valid_output_bound (length capacity extra : UInt64)
    (_h:validRequest length capacity extra) :
    (grow length capacity extra).toNat<M := by
  exact (grow length capacity extra).toNat_lt

theorem no_growth_guard (length capacity extra : UInt64) :
    reserveNoGrowth length capacity extra ↔
      length.toNat≤capacity.toNat ∧ requested length extra≤capacity.toNat := by
  unfold reserveNoGrowth requested
  omega

theorem actual_hook_needs_growth (length capacity extra : UInt64)
    (h:¬reserveNoGrowth length capacity extra)
    (hvalid:validRequest length capacity extra) :
    capacity.toNat<requested length extra := by
  rw [no_growth_guard] at h
  unfold validRequest at hvalid
  omega

theorem hook_success_iff (length capacity extra : UInt64)
    (h:¬reserveNoGrowth length capacity extra) :
    grow length capacity extra≠0 ↔ validRequest length capacity extra := by
  constructor
  · intro hn
    by_cases hv:validRequest length capacity extra
    · exact hv
    · exact False.elim (hn (invalid_zero _ _ _ hv))
  · intro hv hz
    have hlt:=actual_hook_needs_growth length capacity extra h hv
    have hc:=valid_at_least_requested length capacity extra hv
    rw [hz] at hc
    change requested length extra≤0 at hc
    omega

theorem hook_capacity (length capacity extra : UInt64)
    (h:¬reserveNoGrowth length capacity extra)
    (hs:grow length capacity extra≠0) :
    length.toNat≤capacity.toNat ∧
      capacity.toNat<(grow length capacity extra).toNat ∧
      requested length extra≤(grow length capacity extra).toNat ∧
      (grow length capacity extra).toNat<M := by
  have hv:=(hook_success_iff length capacity extra h).mp hs
  have hneed:=actual_hook_needs_growth length capacity extra h hv
  have hcap:=valid_at_least_requested length capacity extra hv
  exact ⟨hv.1,by omega,hcap,valid_output_bound _ _ _ hv⟩

theorem hook_slack (length capacity extra : UInt64)
    (h:¬reserveNoGrowth length capacity extra)
    (hs:grow length capacity extra≠0) :
    extra.toNat≤(grow length capacity extra).toNat-length.toNat := by
  have hc:=hook_capacity length capacity extra h hs
  unfold requested at hc
  omega

theorem valid_geometric (length capacity extra : UInt64)
    (hv:validRequest length capacity extra) (hd:2*capacity.toNat<M) :
    (grow length capacity extra).toNat=max (requested length extra) (2*capacity.toNat) := by
  simp [grow_exact,capacitySpec,hv,hd]

theorem valid_fallback (length capacity extra : UInt64)
    (hv:validRequest length capacity extra) (hd:M≤2*capacity.toNat) :
    (grow length capacity extra).toNat=requested length extra := by
  simp [grow_exact,capacitySpec,hv,show ¬2*capacity.toNat<M by omega]

theorem zero_outside_hook (length capacity extra : UInt64)
    (hv:validRequest length capacity extra)
    (hz:grow length capacity extra=0) :
    reserveNoGrowth length capacity extra := by
  by_cases h:reserveNoGrowth length capacity extra
  · exact h
  · have hn:grow length capacity extra≠0 := (hook_success_iff _ _ _ h).mpr hv
    exact False.elim (hn hz)

theorem hook_nonzero_fits_old (length capacity extra : UInt64)
    (h:¬reserveNoGrowth length capacity extra)
    (hs:grow length capacity extra≠0) :
    length.toNat≤(grow length capacity extra).toNat := by
  have hc:=hook_capacity length capacity extra h hs
  omega

-- Actual emitted growth controls.
example : grow 0 0 0 = 0 := by decide
example : grow 0 0 1 = 1 := by decide
example : grow 0 0 2 = 2 := by decide
example : grow 0 0 3 = 3 := by decide
example : grow 0 0 7 = 7 := by decide
example : grow 0 0 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 0 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 0 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 0 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 0 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 1 0 = 2 := by decide
example : grow 0 1 1 = 2 := by decide
example : grow 0 1 2 = 2 := by decide
example : grow 0 1 3 = 3 := by decide
example : grow 0 1 7 = 7 := by decide
example : grow 0 1 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 1 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 1 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 1 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 1 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 2 0 = 4 := by decide
example : grow 0 2 1 = 4 := by decide
example : grow 0 2 2 = 4 := by decide
example : grow 0 2 3 = 4 := by decide
example : grow 0 2 7 = 7 := by decide
example : grow 0 2 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 2 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 2 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 2 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 2 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 3 0 = 6 := by decide
example : grow 0 3 1 = 6 := by decide
example : grow 0 3 2 = 6 := by decide
example : grow 0 3 3 = 6 := by decide
example : grow 0 3 7 = 7 := by decide
example : grow 0 3 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 3 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 3 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 3 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 3 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 7 0 = 14 := by decide
example : grow 0 7 1 = 14 := by decide
example : grow 0 7 2 = 14 := by decide
example : grow 0 7 3 = 14 := by decide
example : grow 0 7 7 = 14 := by decide
example : grow 0 7 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 7 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 7 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 7 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 7 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 9223372036854775808 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 9223372036854775809 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 9223372036854775807 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 9223372036854775808 0 = 0 := by decide
example : grow 0 9223372036854775808 1 = 1 := by decide
example : grow 0 9223372036854775808 2 = 2 := by decide
example : grow 0 9223372036854775808 3 = 3 := by decide
example : grow 0 9223372036854775808 7 = 7 := by decide
example : grow 0 9223372036854775808 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 9223372036854775808 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 9223372036854775808 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 9223372036854775808 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 9223372036854775808 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 9223372036854775809 0 = 0 := by decide
example : grow 0 9223372036854775809 1 = 1 := by decide
example : grow 0 9223372036854775809 2 = 2 := by decide
example : grow 0 9223372036854775809 3 = 3 := by decide
example : grow 0 9223372036854775809 7 = 7 := by decide
example : grow 0 9223372036854775809 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 9223372036854775809 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 9223372036854775809 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 9223372036854775809 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 9223372036854775809 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 18446744073709551614 0 = 0 := by decide
example : grow 0 18446744073709551614 1 = 1 := by decide
example : grow 0 18446744073709551614 2 = 2 := by decide
example : grow 0 18446744073709551614 3 = 3 := by decide
example : grow 0 18446744073709551614 7 = 7 := by decide
example : grow 0 18446744073709551614 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 18446744073709551614 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 18446744073709551614 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 18446744073709551614 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 18446744073709551614 18446744073709551615 = 18446744073709551615 := by decide
example : grow 0 18446744073709551615 0 = 0 := by decide
example : grow 0 18446744073709551615 1 = 1 := by decide
example : grow 0 18446744073709551615 2 = 2 := by decide
example : grow 0 18446744073709551615 3 = 3 := by decide
example : grow 0 18446744073709551615 7 = 7 := by decide
example : grow 0 18446744073709551615 9223372036854775807 = 9223372036854775807 := by decide
example : grow 0 18446744073709551615 9223372036854775808 = 9223372036854775808 := by decide
example : grow 0 18446744073709551615 9223372036854775809 = 9223372036854775809 := by decide
example : grow 0 18446744073709551615 18446744073709551614 = 18446744073709551614 := by decide
example : grow 0 18446744073709551615 18446744073709551615 = 18446744073709551615 := by decide
example : grow 1 0 0 = 0 := by decide
example : grow 1 0 1 = 0 := by decide
example : grow 1 0 2 = 0 := by decide
example : grow 1 0 3 = 0 := by decide
example : grow 1 0 7 = 0 := by decide
example : grow 1 0 9223372036854775807 = 0 := by decide
example : grow 1 0 9223372036854775808 = 0 := by decide
example : grow 1 0 9223372036854775809 = 0 := by decide
example : grow 1 0 18446744073709551614 = 0 := by decide
example : grow 1 0 18446744073709551615 = 0 := by decide
example : grow 1 1 0 = 2 := by decide
example : grow 1 1 1 = 2 := by decide
example : grow 1 1 2 = 3 := by decide
example : grow 1 1 3 = 4 := by decide
example : grow 1 1 7 = 8 := by decide
example : grow 1 1 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 1 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 1 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 1 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 1 18446744073709551615 = 0 := by decide
example : grow 1 2 0 = 4 := by decide
example : grow 1 2 1 = 4 := by decide
example : grow 1 2 2 = 4 := by decide
example : grow 1 2 3 = 4 := by decide
example : grow 1 2 7 = 8 := by decide
example : grow 1 2 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 2 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 2 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 2 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 2 18446744073709551615 = 0 := by decide
example : grow 1 3 0 = 6 := by decide
example : grow 1 3 1 = 6 := by decide
example : grow 1 3 2 = 6 := by decide
example : grow 1 3 3 = 6 := by decide
example : grow 1 3 7 = 8 := by decide
example : grow 1 3 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 3 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 3 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 3 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 3 18446744073709551615 = 0 := by decide
example : grow 1 7 0 = 14 := by decide
example : grow 1 7 1 = 14 := by decide
example : grow 1 7 2 = 14 := by decide
example : grow 1 7 3 = 14 := by decide
example : grow 1 7 7 = 14 := by decide
example : grow 1 7 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 7 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 7 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 7 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 7 18446744073709551615 = 0 := by decide
example : grow 1 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 9223372036854775808 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 9223372036854775809 = 18446744073709551614 := by decide
example : grow 1 9223372036854775807 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 1 9223372036854775808 0 = 1 := by decide
example : grow 1 9223372036854775808 1 = 2 := by decide
example : grow 1 9223372036854775808 2 = 3 := by decide
example : grow 1 9223372036854775808 3 = 4 := by decide
example : grow 1 9223372036854775808 7 = 8 := by decide
example : grow 1 9223372036854775808 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 9223372036854775808 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 9223372036854775808 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 9223372036854775808 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 1 9223372036854775809 0 = 1 := by decide
example : grow 1 9223372036854775809 1 = 2 := by decide
example : grow 1 9223372036854775809 2 = 3 := by decide
example : grow 1 9223372036854775809 3 = 4 := by decide
example : grow 1 9223372036854775809 7 = 8 := by decide
example : grow 1 9223372036854775809 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 9223372036854775809 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 9223372036854775809 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 9223372036854775809 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 1 18446744073709551614 0 = 1 := by decide
example : grow 1 18446744073709551614 1 = 2 := by decide
example : grow 1 18446744073709551614 2 = 3 := by decide
example : grow 1 18446744073709551614 3 = 4 := by decide
example : grow 1 18446744073709551614 7 = 8 := by decide
example : grow 1 18446744073709551614 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 18446744073709551614 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 18446744073709551614 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 18446744073709551614 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 1 18446744073709551615 0 = 1 := by decide
example : grow 1 18446744073709551615 1 = 2 := by decide
example : grow 1 18446744073709551615 2 = 3 := by decide
example : grow 1 18446744073709551615 3 = 4 := by decide
example : grow 1 18446744073709551615 7 = 8 := by decide
example : grow 1 18446744073709551615 9223372036854775807 = 9223372036854775808 := by decide
example : grow 1 18446744073709551615 9223372036854775808 = 9223372036854775809 := by decide
example : grow 1 18446744073709551615 9223372036854775809 = 9223372036854775810 := by decide
example : grow 1 18446744073709551615 18446744073709551614 = 18446744073709551615 := by decide
example : grow 1 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 2 0 0 = 0 := by decide
example : grow 2 0 1 = 0 := by decide
example : grow 2 0 2 = 0 := by decide
example : grow 2 0 3 = 0 := by decide
example : grow 2 0 7 = 0 := by decide
example : grow 2 0 9223372036854775807 = 0 := by decide
example : grow 2 0 9223372036854775808 = 0 := by decide
example : grow 2 0 9223372036854775809 = 0 := by decide
example : grow 2 0 18446744073709551614 = 0 := by decide
example : grow 2 0 18446744073709551615 = 0 := by decide
example : grow 2 1 0 = 0 := by decide
example : grow 2 1 1 = 0 := by decide
example : grow 2 1 2 = 0 := by decide
example : grow 2 1 3 = 0 := by decide
example : grow 2 1 7 = 0 := by decide
example : grow 2 1 9223372036854775807 = 0 := by decide
example : grow 2 1 9223372036854775808 = 0 := by decide
example : grow 2 1 9223372036854775809 = 0 := by decide
example : grow 2 1 18446744073709551614 = 0 := by decide
example : grow 2 1 18446744073709551615 = 0 := by decide
example : grow 2 2 0 = 4 := by decide
example : grow 2 2 1 = 4 := by decide
example : grow 2 2 2 = 4 := by decide
example : grow 2 2 3 = 5 := by decide
example : grow 2 2 7 = 9 := by decide
example : grow 2 2 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 2 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 2 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 2 18446744073709551614 = 0 := by decide
example : grow 2 2 18446744073709551615 = 0 := by decide
example : grow 2 3 0 = 6 := by decide
example : grow 2 3 1 = 6 := by decide
example : grow 2 3 2 = 6 := by decide
example : grow 2 3 3 = 6 := by decide
example : grow 2 3 7 = 9 := by decide
example : grow 2 3 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 3 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 3 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 3 18446744073709551614 = 0 := by decide
example : grow 2 3 18446744073709551615 = 0 := by decide
example : grow 2 7 0 = 14 := by decide
example : grow 2 7 1 = 14 := by decide
example : grow 2 7 2 = 14 := by decide
example : grow 2 7 3 = 14 := by decide
example : grow 2 7 7 = 14 := by decide
example : grow 2 7 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 7 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 7 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 7 18446744073709551614 = 0 := by decide
example : grow 2 7 18446744073709551615 = 0 := by decide
example : grow 2 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 9223372036854775808 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 9223372036854775809 = 18446744073709551614 := by decide
example : grow 2 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 2 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 2 9223372036854775808 0 = 2 := by decide
example : grow 2 9223372036854775808 1 = 3 := by decide
example : grow 2 9223372036854775808 2 = 4 := by decide
example : grow 2 9223372036854775808 3 = 5 := by decide
example : grow 2 9223372036854775808 7 = 9 := by decide
example : grow 2 9223372036854775808 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 9223372036854775808 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 9223372036854775808 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 2 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 2 9223372036854775809 0 = 2 := by decide
example : grow 2 9223372036854775809 1 = 3 := by decide
example : grow 2 9223372036854775809 2 = 4 := by decide
example : grow 2 9223372036854775809 3 = 5 := by decide
example : grow 2 9223372036854775809 7 = 9 := by decide
example : grow 2 9223372036854775809 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 9223372036854775809 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 9223372036854775809 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 2 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 2 18446744073709551614 0 = 2 := by decide
example : grow 2 18446744073709551614 1 = 3 := by decide
example : grow 2 18446744073709551614 2 = 4 := by decide
example : grow 2 18446744073709551614 3 = 5 := by decide
example : grow 2 18446744073709551614 7 = 9 := by decide
example : grow 2 18446744073709551614 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 18446744073709551614 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 18446744073709551614 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 2 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 2 18446744073709551615 0 = 2 := by decide
example : grow 2 18446744073709551615 1 = 3 := by decide
example : grow 2 18446744073709551615 2 = 4 := by decide
example : grow 2 18446744073709551615 3 = 5 := by decide
example : grow 2 18446744073709551615 7 = 9 := by decide
example : grow 2 18446744073709551615 9223372036854775807 = 9223372036854775809 := by decide
example : grow 2 18446744073709551615 9223372036854775808 = 9223372036854775810 := by decide
example : grow 2 18446744073709551615 9223372036854775809 = 9223372036854775811 := by decide
example : grow 2 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 2 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 3 0 0 = 0 := by decide
example : grow 3 0 1 = 0 := by decide
example : grow 3 0 2 = 0 := by decide
example : grow 3 0 3 = 0 := by decide
example : grow 3 0 7 = 0 := by decide
example : grow 3 0 9223372036854775807 = 0 := by decide
example : grow 3 0 9223372036854775808 = 0 := by decide
example : grow 3 0 9223372036854775809 = 0 := by decide
example : grow 3 0 18446744073709551614 = 0 := by decide
example : grow 3 0 18446744073709551615 = 0 := by decide
example : grow 3 1 0 = 0 := by decide
example : grow 3 1 1 = 0 := by decide
example : grow 3 1 2 = 0 := by decide
example : grow 3 1 3 = 0 := by decide
example : grow 3 1 7 = 0 := by decide
example : grow 3 1 9223372036854775807 = 0 := by decide
example : grow 3 1 9223372036854775808 = 0 := by decide
example : grow 3 1 9223372036854775809 = 0 := by decide
example : grow 3 1 18446744073709551614 = 0 := by decide
example : grow 3 1 18446744073709551615 = 0 := by decide
example : grow 3 2 0 = 0 := by decide
example : grow 3 2 1 = 0 := by decide
example : grow 3 2 2 = 0 := by decide
example : grow 3 2 3 = 0 := by decide
example : grow 3 2 7 = 0 := by decide
example : grow 3 2 9223372036854775807 = 0 := by decide
example : grow 3 2 9223372036854775808 = 0 := by decide
example : grow 3 2 9223372036854775809 = 0 := by decide
example : grow 3 2 18446744073709551614 = 0 := by decide
example : grow 3 2 18446744073709551615 = 0 := by decide
example : grow 3 3 0 = 6 := by decide
example : grow 3 3 1 = 6 := by decide
example : grow 3 3 2 = 6 := by decide
example : grow 3 3 3 = 6 := by decide
example : grow 3 3 7 = 10 := by decide
example : grow 3 3 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 3 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 3 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 3 18446744073709551614 = 0 := by decide
example : grow 3 3 18446744073709551615 = 0 := by decide
example : grow 3 7 0 = 14 := by decide
example : grow 3 7 1 = 14 := by decide
example : grow 3 7 2 = 14 := by decide
example : grow 3 7 3 = 14 := by decide
example : grow 3 7 7 = 14 := by decide
example : grow 3 7 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 7 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 7 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 7 18446744073709551614 = 0 := by decide
example : grow 3 7 18446744073709551615 = 0 := by decide
example : grow 3 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 9223372036854775808 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 9223372036854775809 = 18446744073709551614 := by decide
example : grow 3 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 3 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 3 9223372036854775808 0 = 3 := by decide
example : grow 3 9223372036854775808 1 = 4 := by decide
example : grow 3 9223372036854775808 2 = 5 := by decide
example : grow 3 9223372036854775808 3 = 6 := by decide
example : grow 3 9223372036854775808 7 = 10 := by decide
example : grow 3 9223372036854775808 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 9223372036854775808 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 9223372036854775808 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 3 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 3 9223372036854775809 0 = 3 := by decide
example : grow 3 9223372036854775809 1 = 4 := by decide
example : grow 3 9223372036854775809 2 = 5 := by decide
example : grow 3 9223372036854775809 3 = 6 := by decide
example : grow 3 9223372036854775809 7 = 10 := by decide
example : grow 3 9223372036854775809 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 9223372036854775809 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 9223372036854775809 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 3 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 3 18446744073709551614 0 = 3 := by decide
example : grow 3 18446744073709551614 1 = 4 := by decide
example : grow 3 18446744073709551614 2 = 5 := by decide
example : grow 3 18446744073709551614 3 = 6 := by decide
example : grow 3 18446744073709551614 7 = 10 := by decide
example : grow 3 18446744073709551614 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 18446744073709551614 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 18446744073709551614 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 3 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 3 18446744073709551615 0 = 3 := by decide
example : grow 3 18446744073709551615 1 = 4 := by decide
example : grow 3 18446744073709551615 2 = 5 := by decide
example : grow 3 18446744073709551615 3 = 6 := by decide
example : grow 3 18446744073709551615 7 = 10 := by decide
example : grow 3 18446744073709551615 9223372036854775807 = 9223372036854775810 := by decide
example : grow 3 18446744073709551615 9223372036854775808 = 9223372036854775811 := by decide
example : grow 3 18446744073709551615 9223372036854775809 = 9223372036854775812 := by decide
example : grow 3 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 3 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 7 0 0 = 0 := by decide
example : grow 7 0 1 = 0 := by decide
example : grow 7 0 2 = 0 := by decide
example : grow 7 0 3 = 0 := by decide
example : grow 7 0 7 = 0 := by decide
example : grow 7 0 9223372036854775807 = 0 := by decide
example : grow 7 0 9223372036854775808 = 0 := by decide
example : grow 7 0 9223372036854775809 = 0 := by decide
example : grow 7 0 18446744073709551614 = 0 := by decide
example : grow 7 0 18446744073709551615 = 0 := by decide
example : grow 7 1 0 = 0 := by decide
example : grow 7 1 1 = 0 := by decide
example : grow 7 1 2 = 0 := by decide
example : grow 7 1 3 = 0 := by decide
example : grow 7 1 7 = 0 := by decide
example : grow 7 1 9223372036854775807 = 0 := by decide
example : grow 7 1 9223372036854775808 = 0 := by decide
example : grow 7 1 9223372036854775809 = 0 := by decide
example : grow 7 1 18446744073709551614 = 0 := by decide
example : grow 7 1 18446744073709551615 = 0 := by decide
example : grow 7 2 0 = 0 := by decide
example : grow 7 2 1 = 0 := by decide
example : grow 7 2 2 = 0 := by decide
example : grow 7 2 3 = 0 := by decide
example : grow 7 2 7 = 0 := by decide
example : grow 7 2 9223372036854775807 = 0 := by decide
example : grow 7 2 9223372036854775808 = 0 := by decide
example : grow 7 2 9223372036854775809 = 0 := by decide
example : grow 7 2 18446744073709551614 = 0 := by decide
example : grow 7 2 18446744073709551615 = 0 := by decide
example : grow 7 3 0 = 0 := by decide
example : grow 7 3 1 = 0 := by decide
example : grow 7 3 2 = 0 := by decide
example : grow 7 3 3 = 0 := by decide
example : grow 7 3 7 = 0 := by decide
example : grow 7 3 9223372036854775807 = 0 := by decide
example : grow 7 3 9223372036854775808 = 0 := by decide
example : grow 7 3 9223372036854775809 = 0 := by decide
example : grow 7 3 18446744073709551614 = 0 := by decide
example : grow 7 3 18446744073709551615 = 0 := by decide
example : grow 7 7 0 = 14 := by decide
example : grow 7 7 1 = 14 := by decide
example : grow 7 7 2 = 14 := by decide
example : grow 7 7 3 = 14 := by decide
example : grow 7 7 7 = 14 := by decide
example : grow 7 7 9223372036854775807 = 9223372036854775814 := by decide
example : grow 7 7 9223372036854775808 = 9223372036854775815 := by decide
example : grow 7 7 9223372036854775809 = 9223372036854775816 := by decide
example : grow 7 7 18446744073709551614 = 0 := by decide
example : grow 7 7 18446744073709551615 = 0 := by decide
example : grow 7 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 9223372036854775808 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 9223372036854775809 = 18446744073709551614 := by decide
example : grow 7 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 7 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 7 9223372036854775808 0 = 7 := by decide
example : grow 7 9223372036854775808 1 = 8 := by decide
example : grow 7 9223372036854775808 2 = 9 := by decide
example : grow 7 9223372036854775808 3 = 10 := by decide
example : grow 7 9223372036854775808 7 = 14 := by decide
example : grow 7 9223372036854775808 9223372036854775807 = 9223372036854775814 := by decide
example : grow 7 9223372036854775808 9223372036854775808 = 9223372036854775815 := by decide
example : grow 7 9223372036854775808 9223372036854775809 = 9223372036854775816 := by decide
example : grow 7 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 7 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 7 9223372036854775809 0 = 7 := by decide
example : grow 7 9223372036854775809 1 = 8 := by decide
example : grow 7 9223372036854775809 2 = 9 := by decide
example : grow 7 9223372036854775809 3 = 10 := by decide
example : grow 7 9223372036854775809 7 = 14 := by decide
example : grow 7 9223372036854775809 9223372036854775807 = 9223372036854775814 := by decide
example : grow 7 9223372036854775809 9223372036854775808 = 9223372036854775815 := by decide
example : grow 7 9223372036854775809 9223372036854775809 = 9223372036854775816 := by decide
example : grow 7 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 7 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 7 18446744073709551614 0 = 7 := by decide
example : grow 7 18446744073709551614 1 = 8 := by decide
example : grow 7 18446744073709551614 2 = 9 := by decide
example : grow 7 18446744073709551614 3 = 10 := by decide
example : grow 7 18446744073709551614 7 = 14 := by decide
example : grow 7 18446744073709551614 9223372036854775807 = 9223372036854775814 := by decide
example : grow 7 18446744073709551614 9223372036854775808 = 9223372036854775815 := by decide
example : grow 7 18446744073709551614 9223372036854775809 = 9223372036854775816 := by decide
example : grow 7 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 7 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 7 18446744073709551615 0 = 7 := by decide
example : grow 7 18446744073709551615 1 = 8 := by decide
example : grow 7 18446744073709551615 2 = 9 := by decide
example : grow 7 18446744073709551615 3 = 10 := by decide
example : grow 7 18446744073709551615 7 = 14 := by decide
example : grow 7 18446744073709551615 9223372036854775807 = 9223372036854775814 := by decide
example : grow 7 18446744073709551615 9223372036854775808 = 9223372036854775815 := by decide
example : grow 7 18446744073709551615 9223372036854775809 = 9223372036854775816 := by decide
example : grow 7 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 7 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 0 0 = 0 := by decide
example : grow 9223372036854775807 0 1 = 0 := by decide
example : grow 9223372036854775807 0 2 = 0 := by decide
example : grow 9223372036854775807 0 3 = 0 := by decide
example : grow 9223372036854775807 0 7 = 0 := by decide
example : grow 9223372036854775807 0 9223372036854775807 = 0 := by decide
example : grow 9223372036854775807 0 9223372036854775808 = 0 := by decide
example : grow 9223372036854775807 0 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 0 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 0 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 1 0 = 0 := by decide
example : grow 9223372036854775807 1 1 = 0 := by decide
example : grow 9223372036854775807 1 2 = 0 := by decide
example : grow 9223372036854775807 1 3 = 0 := by decide
example : grow 9223372036854775807 1 7 = 0 := by decide
example : grow 9223372036854775807 1 9223372036854775807 = 0 := by decide
example : grow 9223372036854775807 1 9223372036854775808 = 0 := by decide
example : grow 9223372036854775807 1 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 1 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 1 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 2 0 = 0 := by decide
example : grow 9223372036854775807 2 1 = 0 := by decide
example : grow 9223372036854775807 2 2 = 0 := by decide
example : grow 9223372036854775807 2 3 = 0 := by decide
example : grow 9223372036854775807 2 7 = 0 := by decide
example : grow 9223372036854775807 2 9223372036854775807 = 0 := by decide
example : grow 9223372036854775807 2 9223372036854775808 = 0 := by decide
example : grow 9223372036854775807 2 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 2 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 2 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 3 0 = 0 := by decide
example : grow 9223372036854775807 3 1 = 0 := by decide
example : grow 9223372036854775807 3 2 = 0 := by decide
example : grow 9223372036854775807 3 3 = 0 := by decide
example : grow 9223372036854775807 3 7 = 0 := by decide
example : grow 9223372036854775807 3 9223372036854775807 = 0 := by decide
example : grow 9223372036854775807 3 9223372036854775808 = 0 := by decide
example : grow 9223372036854775807 3 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 3 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 3 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 7 0 = 0 := by decide
example : grow 9223372036854775807 7 1 = 0 := by decide
example : grow 9223372036854775807 7 2 = 0 := by decide
example : grow 9223372036854775807 7 3 = 0 := by decide
example : grow 9223372036854775807 7 7 = 0 := by decide
example : grow 9223372036854775807 7 9223372036854775807 = 0 := by decide
example : grow 9223372036854775807 7 9223372036854775808 = 0 := by decide
example : grow 9223372036854775807 7 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 7 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 7 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 9223372036854775807 0 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 3 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 7 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775807 9223372036854775808 = 18446744073709551615 := by decide
example : grow 9223372036854775807 9223372036854775807 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 9223372036854775808 0 = 9223372036854775807 := by decide
example : grow 9223372036854775807 9223372036854775808 1 = 9223372036854775808 := by decide
example : grow 9223372036854775807 9223372036854775808 2 = 9223372036854775809 := by decide
example : grow 9223372036854775807 9223372036854775808 3 = 9223372036854775810 := by decide
example : grow 9223372036854775807 9223372036854775808 7 = 9223372036854775814 := by decide
example : grow 9223372036854775807 9223372036854775808 9223372036854775807 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775808 9223372036854775808 = 18446744073709551615 := by decide
example : grow 9223372036854775807 9223372036854775808 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 9223372036854775809 0 = 9223372036854775807 := by decide
example : grow 9223372036854775807 9223372036854775809 1 = 9223372036854775808 := by decide
example : grow 9223372036854775807 9223372036854775809 2 = 9223372036854775809 := by decide
example : grow 9223372036854775807 9223372036854775809 3 = 9223372036854775810 := by decide
example : grow 9223372036854775807 9223372036854775809 7 = 9223372036854775814 := by decide
example : grow 9223372036854775807 9223372036854775809 9223372036854775807 = 18446744073709551614 := by decide
example : grow 9223372036854775807 9223372036854775809 9223372036854775808 = 18446744073709551615 := by decide
example : grow 9223372036854775807 9223372036854775809 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 18446744073709551614 0 = 9223372036854775807 := by decide
example : grow 9223372036854775807 18446744073709551614 1 = 9223372036854775808 := by decide
example : grow 9223372036854775807 18446744073709551614 2 = 9223372036854775809 := by decide
example : grow 9223372036854775807 18446744073709551614 3 = 9223372036854775810 := by decide
example : grow 9223372036854775807 18446744073709551614 7 = 9223372036854775814 := by decide
example : grow 9223372036854775807 18446744073709551614 9223372036854775807 = 18446744073709551614 := by decide
example : grow 9223372036854775807 18446744073709551614 9223372036854775808 = 18446744073709551615 := by decide
example : grow 9223372036854775807 18446744073709551614 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 9223372036854775807 18446744073709551615 0 = 9223372036854775807 := by decide
example : grow 9223372036854775807 18446744073709551615 1 = 9223372036854775808 := by decide
example : grow 9223372036854775807 18446744073709551615 2 = 9223372036854775809 := by decide
example : grow 9223372036854775807 18446744073709551615 3 = 9223372036854775810 := by decide
example : grow 9223372036854775807 18446744073709551615 7 = 9223372036854775814 := by decide
example : grow 9223372036854775807 18446744073709551615 9223372036854775807 = 18446744073709551614 := by decide
example : grow 9223372036854775807 18446744073709551615 9223372036854775808 = 18446744073709551615 := by decide
example : grow 9223372036854775807 18446744073709551615 9223372036854775809 = 0 := by decide
example : grow 9223372036854775807 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 9223372036854775807 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 0 0 = 0 := by decide
example : grow 9223372036854775808 0 1 = 0 := by decide
example : grow 9223372036854775808 0 2 = 0 := by decide
example : grow 9223372036854775808 0 3 = 0 := by decide
example : grow 9223372036854775808 0 7 = 0 := by decide
example : grow 9223372036854775808 0 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 0 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 0 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 0 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 0 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 1 0 = 0 := by decide
example : grow 9223372036854775808 1 1 = 0 := by decide
example : grow 9223372036854775808 1 2 = 0 := by decide
example : grow 9223372036854775808 1 3 = 0 := by decide
example : grow 9223372036854775808 1 7 = 0 := by decide
example : grow 9223372036854775808 1 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 1 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 1 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 1 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 1 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 2 0 = 0 := by decide
example : grow 9223372036854775808 2 1 = 0 := by decide
example : grow 9223372036854775808 2 2 = 0 := by decide
example : grow 9223372036854775808 2 3 = 0 := by decide
example : grow 9223372036854775808 2 7 = 0 := by decide
example : grow 9223372036854775808 2 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 2 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 2 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 2 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 2 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 3 0 = 0 := by decide
example : grow 9223372036854775808 3 1 = 0 := by decide
example : grow 9223372036854775808 3 2 = 0 := by decide
example : grow 9223372036854775808 3 3 = 0 := by decide
example : grow 9223372036854775808 3 7 = 0 := by decide
example : grow 9223372036854775808 3 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 3 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 3 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 3 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 3 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 7 0 = 0 := by decide
example : grow 9223372036854775808 7 1 = 0 := by decide
example : grow 9223372036854775808 7 2 = 0 := by decide
example : grow 9223372036854775808 7 3 = 0 := by decide
example : grow 9223372036854775808 7 7 = 0 := by decide
example : grow 9223372036854775808 7 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 7 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 7 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 7 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 7 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 0 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 1 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 2 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 3 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 7 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 9223372036854775807 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 9223372036854775808 0 = 9223372036854775808 := by decide
example : grow 9223372036854775808 9223372036854775808 1 = 9223372036854775809 := by decide
example : grow 9223372036854775808 9223372036854775808 2 = 9223372036854775810 := by decide
example : grow 9223372036854775808 9223372036854775808 3 = 9223372036854775811 := by decide
example : grow 9223372036854775808 9223372036854775808 7 = 9223372036854775815 := by decide
example : grow 9223372036854775808 9223372036854775808 9223372036854775807 = 18446744073709551615 := by decide
example : grow 9223372036854775808 9223372036854775808 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 9223372036854775808 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 9223372036854775809 0 = 9223372036854775808 := by decide
example : grow 9223372036854775808 9223372036854775809 1 = 9223372036854775809 := by decide
example : grow 9223372036854775808 9223372036854775809 2 = 9223372036854775810 := by decide
example : grow 9223372036854775808 9223372036854775809 3 = 9223372036854775811 := by decide
example : grow 9223372036854775808 9223372036854775809 7 = 9223372036854775815 := by decide
example : grow 9223372036854775808 9223372036854775809 9223372036854775807 = 18446744073709551615 := by decide
example : grow 9223372036854775808 9223372036854775809 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 9223372036854775809 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 18446744073709551614 0 = 9223372036854775808 := by decide
example : grow 9223372036854775808 18446744073709551614 1 = 9223372036854775809 := by decide
example : grow 9223372036854775808 18446744073709551614 2 = 9223372036854775810 := by decide
example : grow 9223372036854775808 18446744073709551614 3 = 9223372036854775811 := by decide
example : grow 9223372036854775808 18446744073709551614 7 = 9223372036854775815 := by decide
example : grow 9223372036854775808 18446744073709551614 9223372036854775807 = 18446744073709551615 := by decide
example : grow 9223372036854775808 18446744073709551614 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 18446744073709551614 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 9223372036854775808 18446744073709551615 0 = 9223372036854775808 := by decide
example : grow 9223372036854775808 18446744073709551615 1 = 9223372036854775809 := by decide
example : grow 9223372036854775808 18446744073709551615 2 = 9223372036854775810 := by decide
example : grow 9223372036854775808 18446744073709551615 3 = 9223372036854775811 := by decide
example : grow 9223372036854775808 18446744073709551615 7 = 9223372036854775815 := by decide
example : grow 9223372036854775808 18446744073709551615 9223372036854775807 = 18446744073709551615 := by decide
example : grow 9223372036854775808 18446744073709551615 9223372036854775808 = 0 := by decide
example : grow 9223372036854775808 18446744073709551615 9223372036854775809 = 0 := by decide
example : grow 9223372036854775808 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 9223372036854775808 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 0 0 = 0 := by decide
example : grow 9223372036854775809 0 1 = 0 := by decide
example : grow 9223372036854775809 0 2 = 0 := by decide
example : grow 9223372036854775809 0 3 = 0 := by decide
example : grow 9223372036854775809 0 7 = 0 := by decide
example : grow 9223372036854775809 0 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 0 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 0 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 0 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 0 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 1 0 = 0 := by decide
example : grow 9223372036854775809 1 1 = 0 := by decide
example : grow 9223372036854775809 1 2 = 0 := by decide
example : grow 9223372036854775809 1 3 = 0 := by decide
example : grow 9223372036854775809 1 7 = 0 := by decide
example : grow 9223372036854775809 1 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 1 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 1 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 1 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 1 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 2 0 = 0 := by decide
example : grow 9223372036854775809 2 1 = 0 := by decide
example : grow 9223372036854775809 2 2 = 0 := by decide
example : grow 9223372036854775809 2 3 = 0 := by decide
example : grow 9223372036854775809 2 7 = 0 := by decide
example : grow 9223372036854775809 2 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 2 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 2 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 2 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 2 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 3 0 = 0 := by decide
example : grow 9223372036854775809 3 1 = 0 := by decide
example : grow 9223372036854775809 3 2 = 0 := by decide
example : grow 9223372036854775809 3 3 = 0 := by decide
example : grow 9223372036854775809 3 7 = 0 := by decide
example : grow 9223372036854775809 3 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 3 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 3 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 3 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 3 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 7 0 = 0 := by decide
example : grow 9223372036854775809 7 1 = 0 := by decide
example : grow 9223372036854775809 7 2 = 0 := by decide
example : grow 9223372036854775809 7 3 = 0 := by decide
example : grow 9223372036854775809 7 7 = 0 := by decide
example : grow 9223372036854775809 7 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 7 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 7 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 7 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 7 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 0 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 1 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 2 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 3 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 7 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 0 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 1 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 2 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 3 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 7 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 9223372036854775809 0 = 9223372036854775809 := by decide
example : grow 9223372036854775809 9223372036854775809 1 = 9223372036854775810 := by decide
example : grow 9223372036854775809 9223372036854775809 2 = 9223372036854775811 := by decide
example : grow 9223372036854775809 9223372036854775809 3 = 9223372036854775812 := by decide
example : grow 9223372036854775809 9223372036854775809 7 = 9223372036854775816 := by decide
example : grow 9223372036854775809 9223372036854775809 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 9223372036854775809 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 9223372036854775809 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 18446744073709551614 0 = 9223372036854775809 := by decide
example : grow 9223372036854775809 18446744073709551614 1 = 9223372036854775810 := by decide
example : grow 9223372036854775809 18446744073709551614 2 = 9223372036854775811 := by decide
example : grow 9223372036854775809 18446744073709551614 3 = 9223372036854775812 := by decide
example : grow 9223372036854775809 18446744073709551614 7 = 9223372036854775816 := by decide
example : grow 9223372036854775809 18446744073709551614 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 18446744073709551614 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 18446744073709551614 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 9223372036854775809 18446744073709551615 0 = 9223372036854775809 := by decide
example : grow 9223372036854775809 18446744073709551615 1 = 9223372036854775810 := by decide
example : grow 9223372036854775809 18446744073709551615 2 = 9223372036854775811 := by decide
example : grow 9223372036854775809 18446744073709551615 3 = 9223372036854775812 := by decide
example : grow 9223372036854775809 18446744073709551615 7 = 9223372036854775816 := by decide
example : grow 9223372036854775809 18446744073709551615 9223372036854775807 = 0 := by decide
example : grow 9223372036854775809 18446744073709551615 9223372036854775808 = 0 := by decide
example : grow 9223372036854775809 18446744073709551615 9223372036854775809 = 0 := by decide
example : grow 9223372036854775809 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 9223372036854775809 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 0 0 = 0 := by decide
example : grow 18446744073709551614 0 1 = 0 := by decide
example : grow 18446744073709551614 0 2 = 0 := by decide
example : grow 18446744073709551614 0 3 = 0 := by decide
example : grow 18446744073709551614 0 7 = 0 := by decide
example : grow 18446744073709551614 0 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 0 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 0 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 0 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 0 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 1 0 = 0 := by decide
example : grow 18446744073709551614 1 1 = 0 := by decide
example : grow 18446744073709551614 1 2 = 0 := by decide
example : grow 18446744073709551614 1 3 = 0 := by decide
example : grow 18446744073709551614 1 7 = 0 := by decide
example : grow 18446744073709551614 1 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 1 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 1 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 1 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 1 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 2 0 = 0 := by decide
example : grow 18446744073709551614 2 1 = 0 := by decide
example : grow 18446744073709551614 2 2 = 0 := by decide
example : grow 18446744073709551614 2 3 = 0 := by decide
example : grow 18446744073709551614 2 7 = 0 := by decide
example : grow 18446744073709551614 2 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 2 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 2 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 2 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 2 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 3 0 = 0 := by decide
example : grow 18446744073709551614 3 1 = 0 := by decide
example : grow 18446744073709551614 3 2 = 0 := by decide
example : grow 18446744073709551614 3 3 = 0 := by decide
example : grow 18446744073709551614 3 7 = 0 := by decide
example : grow 18446744073709551614 3 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 3 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 3 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 3 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 3 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 7 0 = 0 := by decide
example : grow 18446744073709551614 7 1 = 0 := by decide
example : grow 18446744073709551614 7 2 = 0 := by decide
example : grow 18446744073709551614 7 3 = 0 := by decide
example : grow 18446744073709551614 7 7 = 0 := by decide
example : grow 18446744073709551614 7 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 7 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 7 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 7 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 7 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 0 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 1 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 2 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 3 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 7 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 0 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 1 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 2 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 3 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 7 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 0 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 1 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 2 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 3 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 7 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 0 = 18446744073709551614 := by decide
example : grow 18446744073709551614 18446744073709551614 1 = 18446744073709551615 := by decide
example : grow 18446744073709551614 18446744073709551614 2 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 3 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 7 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 0 = 18446744073709551614 := by decide
example : grow 18446744073709551614 18446744073709551615 1 = 18446744073709551615 := by decide
example : grow 18446744073709551614 18446744073709551615 2 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 3 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 7 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 9223372036854775807 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 9223372036854775808 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 9223372036854775809 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 18446744073709551614 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 0 0 = 0 := by decide
example : grow 18446744073709551615 0 1 = 0 := by decide
example : grow 18446744073709551615 0 2 = 0 := by decide
example : grow 18446744073709551615 0 3 = 0 := by decide
example : grow 18446744073709551615 0 7 = 0 := by decide
example : grow 18446744073709551615 0 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 0 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 0 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 0 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 0 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 1 0 = 0 := by decide
example : grow 18446744073709551615 1 1 = 0 := by decide
example : grow 18446744073709551615 1 2 = 0 := by decide
example : grow 18446744073709551615 1 3 = 0 := by decide
example : grow 18446744073709551615 1 7 = 0 := by decide
example : grow 18446744073709551615 1 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 1 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 1 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 1 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 1 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 2 0 = 0 := by decide
example : grow 18446744073709551615 2 1 = 0 := by decide
example : grow 18446744073709551615 2 2 = 0 := by decide
example : grow 18446744073709551615 2 3 = 0 := by decide
example : grow 18446744073709551615 2 7 = 0 := by decide
example : grow 18446744073709551615 2 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 2 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 2 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 2 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 2 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 3 0 = 0 := by decide
example : grow 18446744073709551615 3 1 = 0 := by decide
example : grow 18446744073709551615 3 2 = 0 := by decide
example : grow 18446744073709551615 3 3 = 0 := by decide
example : grow 18446744073709551615 3 7 = 0 := by decide
example : grow 18446744073709551615 3 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 3 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 3 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 3 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 3 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 7 0 = 0 := by decide
example : grow 18446744073709551615 7 1 = 0 := by decide
example : grow 18446744073709551615 7 2 = 0 := by decide
example : grow 18446744073709551615 7 3 = 0 := by decide
example : grow 18446744073709551615 7 7 = 0 := by decide
example : grow 18446744073709551615 7 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 7 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 7 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 7 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 7 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 0 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 1 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 2 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 3 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 7 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 9223372036854775807 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 0 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 1 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 2 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 3 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 7 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 9223372036854775808 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 0 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 1 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 2 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 3 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 7 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 9223372036854775809 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 0 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 1 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 2 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 3 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 7 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 18446744073709551614 18446744073709551615 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 0 = 18446744073709551615 := by decide
example : grow 18446744073709551615 18446744073709551615 1 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 2 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 3 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 7 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 9223372036854775807 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 9223372036854775808 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 9223372036854775809 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 18446744073709551614 = 0 := by decide
example : grow 18446744073709551615 18446744073709551615 18446744073709551615 = 0 := by decide
example : grow 2 2 18446744073709551613 = 18446744073709551615 := by decide
example : grow 0 3 4 = 6 := by decide
example : grow 3 3 18446744073709551612 = 18446744073709551615 := by decide
example : grow 3 3 18446744073709551613 = 0 := by decide
example : grow 2 3 18446744073709551613 = 18446744073709551615 := by decide
example : grow 0 7 8 = 14 := by decide
example : grow 7 7 18446744073709551608 = 18446744073709551615 := by decide
example : grow 7 7 18446744073709551609 = 0 := by decide
example : grow 6 7 1 = 14 := by decide
example : grow 6 7 2 = 14 := by decide
example : grow 6 7 18446744073709551609 = 18446744073709551615 := by decide
example : grow 6 7 18446744073709551610 = 0 := by decide
example : grow 9223372036854775806 9223372036854775807 1 = 18446744073709551614 := by decide
example : grow 9223372036854775806 9223372036854775807 2 = 18446744073709551614 := by decide
example : grow 9223372036854775806 9223372036854775807 9223372036854775809 = 18446744073709551615 := by decide
example : grow 9223372036854775806 9223372036854775807 9223372036854775810 = 0 := by decide
example : grow 0 9223372036854775809 9223372036854775810 = 9223372036854775810 := by decide
example : grow 9223372036854775809 9223372036854775809 9223372036854775806 = 18446744073709551615 := by decide
example : grow 18446744073709551613 18446744073709551614 1 = 18446744073709551614 := by decide
example : grow 18446744073709551613 18446744073709551614 2 = 18446744073709551615 := by decide
example : grow 18446744073709551613 18446744073709551614 3 = 0 := by decide
example : grow 9 8 1 = 0 := by decide
example : grow 8 8 1 = 16 := by decide
example : grow 1 9223372036854775812 1 = 2 := by decide
example : grow 4 8 5 = 16 := by decide
#print axioms need_wrap
#print axioms need_overflow
#print axioms need_exact
#print axioms double_safe
#print axioms double_exact
#print axioms source_route
#print axioms grow_exact
#print axioms invalid_zero
#print axioms valid_at_least_requested
#print axioms valid_output_bound
#print axioms no_growth_guard
#print axioms actual_hook_needs_growth
#print axioms hook_success_iff
#print axioms hook_capacity
#print axioms hook_slack
#print axioms valid_geometric
#print axioms valid_fallback
#print axioms zero_outside_hook
#print axioms hook_nonzero_fits_old
end Vesper.DdcGuestGrowthProof
