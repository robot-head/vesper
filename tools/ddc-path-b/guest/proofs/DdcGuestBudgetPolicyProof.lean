import GuestBudgetPolicyExtract

namespace Vesper.DdcGuestBudgetPolicyProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev Umax : UInt64 := 18446744073709551615

def sumRank (a b : UInt64) : Nat := a.toNat+b.toNat

def replacement (aggregate current desired : UInt64) : Nat :=
  aggregate.toNat-current.toNat+desired.toNat

def validGrowth (aggregate current desired : UInt64) : Prop :=
  current.toNat≤aggregate.toNat ∧ current.toNat≤desired.toNat ∧
    replacement aggregate current desired<M

instance (aggregate current desired : UInt64) : Decidable (validGrowth aggregate current desired) := by
  unfold validGrowth
  infer_instance

theorem sub_exact (a b : UInt64) (h:b.toNat≤a.toNat) :
    (a-b).toNat=a.toNat-b.toNat := by
  simp [UInt64.toNat_sub]
  have ha:=a.toNat_lt
  have hb:=b.toNat_lt
  omega

theorem sum_wrap (a b : UInt64) : (a+b).toNat=sumRank a b%M := by
  rw [UInt64.toNat_add]
  rfl

theorem sum_overflow (a b : UInt64) :
    a+b<b ↔ M≤sumRank a b := by
  rw [UInt64.lt_iff_toNat_lt,sum_wrap]
  unfold sumRank
  have ha:=a.toNat_lt
  have hb:=b.toNat_lt
  simp only [M] at *
  omega

theorem sum_exact (a b : UInt64) (h:sumRank a b<M) :
    (a+b).toNat=sumRank a b := by
  rw [sum_wrap,Nat.mod_eq_of_lt h]

theorem sum_guard (a b : UInt64) :
    Umax-b<a ↔ M≤sumRank a b := by
  have hb:=b.toNat_lt
  have ha:=a.toNat_lt
  have hc:b.toNat≤Umax.toNat := by
    change b.toNat≤18446744073709551615
    omega
  rw [UInt64.lt_iff_toNat_lt,sub_exact Umax b hc]
  change 18446744073709551615-b.toNat<a.toNat ↔ M≤sumRank a b
  unfold sumRank M
  omega

theorem growth_route (a c d cap : UInt64) :
    policy_growth a c d cap =
      if a<c ∨ d<c then (false,Umax)
      else
        let total:=(a-c)+d
        if total<d then (false,Umax) else (decide (total≤cap),total) := by
  simp [policy_growth,Id.run,pure,Umax]
  (repeat' split) <;> simp_all [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

theorem replacement_sum (a c d : UInt64) (h:c.toNat≤a.toNat) :
    sumRank (a-c) d=replacement a c d := by
  unfold sumRank replacement
  rw [sub_exact a c h]

theorem growth_exact (a c d cap : UInt64) :
    ((policy_growth a c d cap).1,(policy_growth a c d cap).2.toNat) =
      if validGrowth a c d then
        (decide (replacement a c d≤cap.toNat),replacement a c d)
      else (false,M-1) := by
  rw [growth_route]
  by_cases h1:c.toNat≤a.toNat
  · have ha:¬a<c := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    by_cases h2:c.toNat≤d.toNat
    · have hd:¬d<c := by
        rw [UInt64.lt_iff_toNat_lt]
        omega
      have hsum:=replacement_sum a c d h1
      by_cases h3:replacement a c d<M
      · have hv:validGrowth a c d := ⟨h1,h2,h3⟩
        have hno:¬(a-c)+d<d := by
          rw [sum_overflow,hsum]
          omega
        have htot:=sum_exact (a-c) d (by rw [hsum]; exact h3)
        simp [ha,hd,hno,hv,htot,hsum,UInt64.le_iff_toNat_le]
      · have hv:¬validGrowth a c d := fun h=>h3 h.2.2
        have he:(a-c)+d<d := by
          rw [sum_overflow,hsum]
          omega
        simp [ha,hd,he,hv,Umax,M]
    · have hd:d<c := by
        rw [UInt64.lt_iff_toNat_lt]
        omega
      have hv:¬validGrowth a c d := fun h=>h2 h.2.1
      simp [hd,hv,Umax,M]
  · have ha:a<c := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have hv:¬validGrowth a c d := fun h=>h1 h.1
    simp [ha,hv,Umax,M]

theorem growth_valid_diagnostic (a c d cap : UInt64) (h:validGrowth a c d) :
    (policy_growth a c d cap).2.toNat=replacement a c d := by
  have he:=congrArg Prod.snd (growth_exact a c d cap)
  simpa [h] using he

theorem growth_invalid_diagnostic (a c d cap : UInt64) (h:¬validGrowth a c d) :
    policy_growth a c d cap=(false,Umax) := by
  have he:=growth_exact a c d cap
  simp [h] at he
  have hb: (policy_growth a c d cap).1=false := he.1
  have hv: (policy_growth a c d cap).2=Umax := by
    rw [←UInt64.toNat_inj]
    exact he.2
  exact Prod.ext hb hv

theorem growth_accept (a c d cap : UInt64) :
    (policy_growth a c d cap).1=true ↔
      c.toNat≤a.toNat ∧ c.toNat≤d.toNat ∧ replacement a c d≤cap.toNat := by
  have hcap:=cap.toNat_lt
  change cap.toNat<M at hcap
  have he:=congrArg Prod.fst (growth_exact a c d cap)
  by_cases hv:validGrowth a c d
  · have h1:=hv.1
    have h2:=hv.2.1
    simp [hv] at he
    rw [he]
    simp [h1,h2]
  · have hf:=congrArg Prod.fst (growth_invalid_diagnostic a c d cap hv)
    rw [hf]
    constructor
    · intro impossible
      contradiction
    · intro h
      exfalso
      apply hv
      exact ⟨h.1,h.2.1,by omega⟩

theorem growth_accepted_bounds (a c d cap : UInt64)
    (h:(policy_growth a c d cap).1=true) :
    a.toNat≤(policy_growth a c d cap).2.toNat ∧
      d.toNat≤(policy_growth a c d cap).2.toNat ∧
      (policy_growth a c d cap).2.toNat≤cap.toNat := by
  obtain ⟨h1,h2,h3⟩:=(growth_accept a c d cap).mp h
  have hcap:=cap.toNat_lt
  change cap.toNat<M at hcap
  have hv:validGrowth a c d := ⟨h1,h2,by omega⟩
  rw [growth_valid_diagnostic a c d cap hv]
  unfold replacement at *
  omega

theorem growth_over_cap_diagnostic (a c d cap : UInt64)
    (hv:validGrowth a c d) (h:cap.toNat<replacement a c d) :
    (policy_growth a c d cap).1=false ∧
      (policy_growth a c d cap).2.toNat=replacement a c d := by
  have he:=growth_exact a c d cap
  simp [hv,show ¬replacement a c d≤cap.toNat by omega] at he
  exact he

theorem span_accept (cursor n len : UInt64) :
    (policy_growth cursor 0 n len).1=true ↔ cursor.toNat+n.toNat≤len.toNat := by
  rw [growth_accept]
  simp [replacement]

theorem span_end (cursor n len : UInt64)
    (h:(policy_growth cursor 0 n len).1=true) :
    (policy_growth cursor 0 n len).2.toNat=cursor.toNat+n.toNat := by
  have hfit:=(span_accept cursor n len).mp h
  have hb:=len.toNat_lt
  change len.toNat<M at hb
  have hv:validGrowth cursor 0 n := by
    unfold validGrowth replacement
    simp <;> omega
  simpa [replacement] using growth_valid_diagnostic cursor 0 n len hv

theorem span_bounds (cursor n len : UInt64)
    (h:(policy_growth cursor 0 n len).1=true) :
    cursor.toNat≤(policy_growth cursor 0 n len).2.toNat ∧
      (policy_growth cursor 0 n len).2.toNat≤len.toNat ∧
      (policy_growth cursor 0 n len).2.toNat-cursor.toNat=n.toNat := by
  rw [span_end cursor n len h]
  have hf:=(span_accept cursor n len).mp h
  omega

theorem limits_route (fuel memory instances : UInt64) (backstopZero : Bool) :
    policy_validate_limits fuel memory instances backstopZero =
      if fuel=0 then 1 else if memory=0 then 2 else if instances=0 then 3
      else if backstopZero then 4 else 0 := by
  simp [policy_validate_limits,Id.run,pure]
  try (repeat' split) <;> simp_all

theorem limits_ok (fuel memory instances : UInt64) (backstopZero : Bool) :
    policy_validate_limits fuel memory instances backstopZero=0 ↔
      fuel≠0 ∧ memory≠0 ∧ instances≠0 ∧ backstopZero=false := by
  rw [limits_route]
  (repeat' split) <;> simp_all

theorem limits_fuel_priority (memory instances : UInt64) (backstopZero : Bool) :
    policy_validate_limits 0 memory instances backstopZero=1 := by
  simp [limits_route]

theorem limits_memory_priority (fuel instances : UInt64) (backstopZero : Bool)
    (h:fuel≠0) :
    policy_validate_limits fuel 0 instances backstopZero=2 := by
  simp [limits_route,h]

theorem limits_instance_priority (fuel memory : UInt64) (backstopZero : Bool)
    (h:fuel≠0) (h':memory≠0) :
    policy_validate_limits fuel memory 0 backstopZero=3 := by
  simp [limits_route,h,h']

theorem limits_backstop_priority (fuel memory instances : UInt64)
    (h:fuel≠0) (h':memory≠0) (h'':instances≠0) :
    policy_validate_limits fuel memory instances true=4 := by
  simp [limits_route,h,h',h'']

-- Actual emitted arithmetic and limit-precedence controls.
example : policy_growth 0 0 0 0 = (true,0) := by decide
example : policy_growth 0 0 0 1 = (true,0) := by decide
example : policy_growth 0 0 0 7 = (true,0) := by decide
example : policy_growth 0 0 0 9223372036854775808 = (true,0) := by decide
example : policy_growth 0 0 0 18446744073709551615 = (true,0) := by decide
example : policy_growth 0 0 1 0 = (false,1) := by decide
example : policy_growth 0 0 1 1 = (true,1) := by decide
example : policy_growth 0 0 1 7 = (true,1) := by decide
example : policy_growth 0 0 1 9223372036854775808 = (true,1) := by decide
example : policy_growth 0 0 1 18446744073709551615 = (true,1) := by decide
example : policy_growth 0 0 7 0 = (false,7) := by decide
example : policy_growth 0 0 7 1 = (false,7) := by decide
example : policy_growth 0 0 7 7 = (true,7) := by decide
example : policy_growth 0 0 7 9223372036854775808 = (true,7) := by decide
example : policy_growth 0 0 7 18446744073709551615 = (true,7) := by decide
example : policy_growth 0 0 9223372036854775808 0 = (false,9223372036854775808) := by decide
example : policy_growth 0 0 9223372036854775808 1 = (false,9223372036854775808) := by decide
example : policy_growth 0 0 9223372036854775808 7 = (false,9223372036854775808) := by decide
example : policy_growth 0 0 9223372036854775808 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 0 0 9223372036854775808 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 0 0 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 0 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 0 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 0 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 0 18446744073709551615 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 0 1 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 1 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 7 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 9223372036854775808 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 0 18446744073709551615 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 0 0 0 = (false,1) := by decide
example : policy_growth 1 0 0 1 = (true,1) := by decide
example : policy_growth 1 0 0 7 = (true,1) := by decide
example : policy_growth 1 0 0 9223372036854775808 = (true,1) := by decide
example : policy_growth 1 0 0 18446744073709551615 = (true,1) := by decide
example : policy_growth 1 0 1 0 = (false,2) := by decide
example : policy_growth 1 0 1 1 = (false,2) := by decide
example : policy_growth 1 0 1 7 = (true,2) := by decide
example : policy_growth 1 0 1 9223372036854775808 = (true,2) := by decide
example : policy_growth 1 0 1 18446744073709551615 = (true,2) := by decide
example : policy_growth 1 0 7 0 = (false,8) := by decide
example : policy_growth 1 0 7 1 = (false,8) := by decide
example : policy_growth 1 0 7 7 = (false,8) := by decide
example : policy_growth 1 0 7 9223372036854775808 = (true,8) := by decide
example : policy_growth 1 0 7 18446744073709551615 = (true,8) := by decide
example : policy_growth 1 0 9223372036854775808 0 = (false,9223372036854775809) := by decide
example : policy_growth 1 0 9223372036854775808 1 = (false,9223372036854775809) := by decide
example : policy_growth 1 0 9223372036854775808 7 = (false,9223372036854775809) := by decide
example : policy_growth 1 0 9223372036854775808 9223372036854775808 = (false,9223372036854775809) := by decide
example : policy_growth 1 0 9223372036854775808 18446744073709551615 = (true,9223372036854775809) := by decide
example : policy_growth 1 0 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 0 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 0 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 0 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 0 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 1 0 = (false,1) := by decide
example : policy_growth 1 1 1 1 = (true,1) := by decide
example : policy_growth 1 1 1 7 = (true,1) := by decide
example : policy_growth 1 1 1 9223372036854775808 = (true,1) := by decide
example : policy_growth 1 1 1 18446744073709551615 = (true,1) := by decide
example : policy_growth 1 1 7 0 = (false,7) := by decide
example : policy_growth 1 1 7 1 = (false,7) := by decide
example : policy_growth 1 1 7 7 = (true,7) := by decide
example : policy_growth 1 1 7 9223372036854775808 = (true,7) := by decide
example : policy_growth 1 1 7 18446744073709551615 = (true,7) := by decide
example : policy_growth 1 1 9223372036854775808 0 = (false,9223372036854775808) := by decide
example : policy_growth 1 1 9223372036854775808 1 = (false,9223372036854775808) := by decide
example : policy_growth 1 1 9223372036854775808 7 = (false,9223372036854775808) := by decide
example : policy_growth 1 1 9223372036854775808 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 1 1 9223372036854775808 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 1 1 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 1 18446744073709551615 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 1 7 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 7 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 9223372036854775808 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 1 18446744073709551615 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 0 0 0 = (false,7) := by decide
example : policy_growth 7 0 0 1 = (false,7) := by decide
example : policy_growth 7 0 0 7 = (true,7) := by decide
example : policy_growth 7 0 0 9223372036854775808 = (true,7) := by decide
example : policy_growth 7 0 0 18446744073709551615 = (true,7) := by decide
example : policy_growth 7 0 1 0 = (false,8) := by decide
example : policy_growth 7 0 1 1 = (false,8) := by decide
example : policy_growth 7 0 1 7 = (false,8) := by decide
example : policy_growth 7 0 1 9223372036854775808 = (true,8) := by decide
example : policy_growth 7 0 1 18446744073709551615 = (true,8) := by decide
example : policy_growth 7 0 7 0 = (false,14) := by decide
example : policy_growth 7 0 7 1 = (false,14) := by decide
example : policy_growth 7 0 7 7 = (false,14) := by decide
example : policy_growth 7 0 7 9223372036854775808 = (true,14) := by decide
example : policy_growth 7 0 7 18446744073709551615 = (true,14) := by decide
example : policy_growth 7 0 9223372036854775808 0 = (false,9223372036854775815) := by decide
example : policy_growth 7 0 9223372036854775808 1 = (false,9223372036854775815) := by decide
example : policy_growth 7 0 9223372036854775808 7 = (false,9223372036854775815) := by decide
example : policy_growth 7 0 9223372036854775808 9223372036854775808 = (false,9223372036854775815) := by decide
example : policy_growth 7 0 9223372036854775808 18446744073709551615 = (true,9223372036854775815) := by decide
example : policy_growth 7 0 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 0 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 0 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 0 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 0 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 1 0 = (false,7) := by decide
example : policy_growth 7 1 1 1 = (false,7) := by decide
example : policy_growth 7 1 1 7 = (true,7) := by decide
example : policy_growth 7 1 1 9223372036854775808 = (true,7) := by decide
example : policy_growth 7 1 1 18446744073709551615 = (true,7) := by decide
example : policy_growth 7 1 7 0 = (false,13) := by decide
example : policy_growth 7 1 7 1 = (false,13) := by decide
example : policy_growth 7 1 7 7 = (false,13) := by decide
example : policy_growth 7 1 7 9223372036854775808 = (true,13) := by decide
example : policy_growth 7 1 7 18446744073709551615 = (true,13) := by decide
example : policy_growth 7 1 9223372036854775808 0 = (false,9223372036854775814) := by decide
example : policy_growth 7 1 9223372036854775808 1 = (false,9223372036854775814) := by decide
example : policy_growth 7 1 9223372036854775808 7 = (false,9223372036854775814) := by decide
example : policy_growth 7 1 9223372036854775808 9223372036854775808 = (false,9223372036854775814) := by decide
example : policy_growth 7 1 9223372036854775808 18446744073709551615 = (true,9223372036854775814) := by decide
example : policy_growth 7 1 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 1 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 7 0 = (false,7) := by decide
example : policy_growth 7 7 7 1 = (false,7) := by decide
example : policy_growth 7 7 7 7 = (true,7) := by decide
example : policy_growth 7 7 7 9223372036854775808 = (true,7) := by decide
example : policy_growth 7 7 7 18446744073709551615 = (true,7) := by decide
example : policy_growth 7 7 9223372036854775808 0 = (false,9223372036854775808) := by decide
example : policy_growth 7 7 9223372036854775808 1 = (false,9223372036854775808) := by decide
example : policy_growth 7 7 9223372036854775808 7 = (false,9223372036854775808) := by decide
example : policy_growth 7 7 9223372036854775808 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 7 7 9223372036854775808 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 7 7 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 7 18446744073709551615 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 9223372036854775808 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 7 18446744073709551615 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 0 0 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 0 0 1 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 0 0 7 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 0 0 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 0 0 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 0 1 0 = (false,9223372036854775809) := by decide
example : policy_growth 9223372036854775808 0 1 1 = (false,9223372036854775809) := by decide
example : policy_growth 9223372036854775808 0 1 7 = (false,9223372036854775809) := by decide
example : policy_growth 9223372036854775808 0 1 9223372036854775808 = (false,9223372036854775809) := by decide
example : policy_growth 9223372036854775808 0 1 18446744073709551615 = (true,9223372036854775809) := by decide
example : policy_growth 9223372036854775808 0 7 0 = (false,9223372036854775815) := by decide
example : policy_growth 9223372036854775808 0 7 1 = (false,9223372036854775815) := by decide
example : policy_growth 9223372036854775808 0 7 7 = (false,9223372036854775815) := by decide
example : policy_growth 9223372036854775808 0 7 9223372036854775808 = (false,9223372036854775815) := by decide
example : policy_growth 9223372036854775808 0 7 18446744073709551615 = (true,9223372036854775815) := by decide
example : policy_growth 9223372036854775808 0 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 0 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 1 0 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 1 1 1 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 1 1 7 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 1 1 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 1 1 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 1 7 0 = (false,9223372036854775814) := by decide
example : policy_growth 9223372036854775808 1 7 1 = (false,9223372036854775814) := by decide
example : policy_growth 9223372036854775808 1 7 7 = (false,9223372036854775814) := by decide
example : policy_growth 9223372036854775808 1 7 9223372036854775808 = (false,9223372036854775814) := by decide
example : policy_growth 9223372036854775808 1 7 18446744073709551615 = (true,9223372036854775814) := by decide
example : policy_growth 9223372036854775808 1 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 9223372036854775808 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 1 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 7 0 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 7 7 1 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 7 7 7 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 7 7 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 7 7 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 7 9223372036854775808 0 = (false,18446744073709551609) := by decide
example : policy_growth 9223372036854775808 7 9223372036854775808 1 = (false,18446744073709551609) := by decide
example : policy_growth 9223372036854775808 7 9223372036854775808 7 = (false,18446744073709551609) := by decide
example : policy_growth 9223372036854775808 7 9223372036854775808 9223372036854775808 = (false,18446744073709551609) := by decide
example : policy_growth 9223372036854775808 7 9223372036854775808 18446744073709551615 = (true,18446744073709551609) := by decide
example : policy_growth 9223372036854775808 7 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 7 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 9223372036854775808 0 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 9223372036854775808 1 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 9223372036854775808 7 = (false,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 9223372036854775808 9223372036854775808 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 9223372036854775808 18446744073709551615 = (true,9223372036854775808) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 9223372036854775808 18446744073709551615 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 9223372036854775808 18446744073709551615 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 0 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 0 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 1 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 1 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 7 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 7 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 9223372036854775808 18446744073709551615 = (true,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 9223372036854775808 18446744073709551615 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 0 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 0 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 0 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 0 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 0 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 1 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 1 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 1 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 1 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 1 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 7 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 7 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 7 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 7 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 7 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 9223372036854775808 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 9223372036854775808 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 9223372036854775808 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 9223372036854775808 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 9223372036854775808 18446744073709551615 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 18446744073709551615 0 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 18446744073709551615 1 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 18446744073709551615 7 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775808 = (false,18446744073709551615) := by decide
example : policy_growth 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = (true,18446744073709551615) := by decide
example : sat_add 0 0 = 0 := by decide
example : add_checked 0 0 = some 0 := by decide
example : sat_add 0 1 = 1 := by decide
example : add_checked 0 1 = some 1 := by decide
example : sat_add 0 2 = 2 := by decide
example : add_checked 0 2 = some 2 := by decide
example : sat_add 0 7 = 7 := by decide
example : add_checked 0 7 = some 7 := by decide
example : sat_add 0 9223372036854775807 = 9223372036854775807 := by decide
example : add_checked 0 9223372036854775807 = some 9223372036854775807 := by decide
example : sat_add 0 9223372036854775808 = 9223372036854775808 := by decide
example : add_checked 0 9223372036854775808 = some 9223372036854775808 := by decide
example : sat_add 0 18446744073709551614 = 18446744073709551614 := by decide
example : add_checked 0 18446744073709551614 = some 18446744073709551614 := by decide
example : sat_add 0 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 0 18446744073709551615 = some 18446744073709551615 := by decide
example : sat_add 1 0 = 1 := by decide
example : add_checked 1 0 = some 1 := by decide
example : sat_add 1 1 = 2 := by decide
example : add_checked 1 1 = some 2 := by decide
example : sat_add 1 2 = 3 := by decide
example : add_checked 1 2 = some 3 := by decide
example : sat_add 1 7 = 8 := by decide
example : add_checked 1 7 = some 8 := by decide
example : sat_add 1 9223372036854775807 = 9223372036854775808 := by decide
example : add_checked 1 9223372036854775807 = some 9223372036854775808 := by decide
example : sat_add 1 9223372036854775808 = 9223372036854775809 := by decide
example : add_checked 1 9223372036854775808 = some 9223372036854775809 := by decide
example : sat_add 1 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 1 18446744073709551614 = some 18446744073709551615 := by decide
example : sat_add 1 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 1 18446744073709551615 = none := by decide
example : sat_add 2 0 = 2 := by decide
example : add_checked 2 0 = some 2 := by decide
example : sat_add 2 1 = 3 := by decide
example : add_checked 2 1 = some 3 := by decide
example : sat_add 2 2 = 4 := by decide
example : add_checked 2 2 = some 4 := by decide
example : sat_add 2 7 = 9 := by decide
example : add_checked 2 7 = some 9 := by decide
example : sat_add 2 9223372036854775807 = 9223372036854775809 := by decide
example : add_checked 2 9223372036854775807 = some 9223372036854775809 := by decide
example : sat_add 2 9223372036854775808 = 9223372036854775810 := by decide
example : add_checked 2 9223372036854775808 = some 9223372036854775810 := by decide
example : sat_add 2 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 2 18446744073709551614 = none := by decide
example : sat_add 2 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 2 18446744073709551615 = none := by decide
example : sat_add 7 0 = 7 := by decide
example : add_checked 7 0 = some 7 := by decide
example : sat_add 7 1 = 8 := by decide
example : add_checked 7 1 = some 8 := by decide
example : sat_add 7 2 = 9 := by decide
example : add_checked 7 2 = some 9 := by decide
example : sat_add 7 7 = 14 := by decide
example : add_checked 7 7 = some 14 := by decide
example : sat_add 7 9223372036854775807 = 9223372036854775814 := by decide
example : add_checked 7 9223372036854775807 = some 9223372036854775814 := by decide
example : sat_add 7 9223372036854775808 = 9223372036854775815 := by decide
example : add_checked 7 9223372036854775808 = some 9223372036854775815 := by decide
example : sat_add 7 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 7 18446744073709551614 = none := by decide
example : sat_add 7 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 7 18446744073709551615 = none := by decide
example : sat_add 9223372036854775807 0 = 9223372036854775807 := by decide
example : add_checked 9223372036854775807 0 = some 9223372036854775807 := by decide
example : sat_add 9223372036854775807 1 = 9223372036854775808 := by decide
example : add_checked 9223372036854775807 1 = some 9223372036854775808 := by decide
example : sat_add 9223372036854775807 2 = 9223372036854775809 := by decide
example : add_checked 9223372036854775807 2 = some 9223372036854775809 := by decide
example : sat_add 9223372036854775807 7 = 9223372036854775814 := by decide
example : add_checked 9223372036854775807 7 = some 9223372036854775814 := by decide
example : sat_add 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide
example : add_checked 9223372036854775807 9223372036854775807 = some 18446744073709551614 := by decide
example : sat_add 9223372036854775807 9223372036854775808 = 18446744073709551615 := by decide
example : add_checked 9223372036854775807 9223372036854775808 = some 18446744073709551615 := by decide
example : sat_add 9223372036854775807 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 9223372036854775807 18446744073709551614 = none := by decide
example : sat_add 9223372036854775807 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 9223372036854775807 18446744073709551615 = none := by decide
example : sat_add 9223372036854775808 0 = 9223372036854775808 := by decide
example : add_checked 9223372036854775808 0 = some 9223372036854775808 := by decide
example : sat_add 9223372036854775808 1 = 9223372036854775809 := by decide
example : add_checked 9223372036854775808 1 = some 9223372036854775809 := by decide
example : sat_add 9223372036854775808 2 = 9223372036854775810 := by decide
example : add_checked 9223372036854775808 2 = some 9223372036854775810 := by decide
example : sat_add 9223372036854775808 7 = 9223372036854775815 := by decide
example : add_checked 9223372036854775808 7 = some 9223372036854775815 := by decide
example : sat_add 9223372036854775808 9223372036854775807 = 18446744073709551615 := by decide
example : add_checked 9223372036854775808 9223372036854775807 = some 18446744073709551615 := by decide
example : sat_add 9223372036854775808 9223372036854775808 = 18446744073709551615 := by decide
example : add_checked 9223372036854775808 9223372036854775808 = none := by decide
example : sat_add 9223372036854775808 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 9223372036854775808 18446744073709551614 = none := by decide
example : sat_add 9223372036854775808 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 9223372036854775808 18446744073709551615 = none := by decide
example : sat_add 18446744073709551614 0 = 18446744073709551614 := by decide
example : add_checked 18446744073709551614 0 = some 18446744073709551614 := by decide
example : sat_add 18446744073709551614 1 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 1 = some 18446744073709551615 := by decide
example : sat_add 18446744073709551614 2 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 2 = none := by decide
example : sat_add 18446744073709551614 7 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 7 = none := by decide
example : sat_add 18446744073709551614 9223372036854775807 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 9223372036854775807 = none := by decide
example : sat_add 18446744073709551614 9223372036854775808 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 9223372036854775808 = none := by decide
example : sat_add 18446744073709551614 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 18446744073709551614 = none := by decide
example : sat_add 18446744073709551614 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 18446744073709551614 18446744073709551615 = none := by decide
example : sat_add 18446744073709551615 0 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 0 = some 18446744073709551615 := by decide
example : sat_add 18446744073709551615 1 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 1 = none := by decide
example : sat_add 18446744073709551615 2 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 2 = none := by decide
example : sat_add 18446744073709551615 7 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 7 = none := by decide
example : sat_add 18446744073709551615 9223372036854775807 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 9223372036854775807 = none := by decide
example : sat_add 18446744073709551615 9223372036854775808 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 9223372036854775808 = none := by decide
example : sat_add 18446744073709551615 18446744073709551614 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 18446744073709551614 = none := by decide
example : sat_add 18446744073709551615 18446744073709551615 = 18446744073709551615 := by decide
example : add_checked 18446744073709551615 18446744073709551615 = none := by decide
example : policy_validate_limits 0 0 0 false = 1 := by decide
example : policy_validate_limits 0 0 0 true = 1 := by decide
example : policy_validate_limits 0 0 1 false = 1 := by decide
example : policy_validate_limits 0 0 1 true = 1 := by decide
example : policy_validate_limits 0 0 18446744073709551615 false = 1 := by decide
example : policy_validate_limits 0 0 18446744073709551615 true = 1 := by decide
example : policy_validate_limits 0 1 0 false = 1 := by decide
example : policy_validate_limits 0 1 0 true = 1 := by decide
example : policy_validate_limits 0 1 1 false = 1 := by decide
example : policy_validate_limits 0 1 1 true = 1 := by decide
example : policy_validate_limits 0 1 18446744073709551615 false = 1 := by decide
example : policy_validate_limits 0 1 18446744073709551615 true = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 0 false = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 0 true = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 1 false = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 1 true = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 18446744073709551615 false = 1 := by decide
example : policy_validate_limits 0 18446744073709551615 18446744073709551615 true = 1 := by decide
example : policy_validate_limits 1 0 0 false = 2 := by decide
example : policy_validate_limits 1 0 0 true = 2 := by decide
example : policy_validate_limits 1 0 1 false = 2 := by decide
example : policy_validate_limits 1 0 1 true = 2 := by decide
example : policy_validate_limits 1 0 18446744073709551615 false = 2 := by decide
example : policy_validate_limits 1 0 18446744073709551615 true = 2 := by decide
example : policy_validate_limits 1 1 0 false = 3 := by decide
example : policy_validate_limits 1 1 0 true = 3 := by decide
example : policy_validate_limits 1 1 1 false = 0 := by decide
example : policy_validate_limits 1 1 1 true = 4 := by decide
example : policy_validate_limits 1 1 18446744073709551615 false = 0 := by decide
example : policy_validate_limits 1 1 18446744073709551615 true = 4 := by decide
example : policy_validate_limits 1 18446744073709551615 0 false = 3 := by decide
example : policy_validate_limits 1 18446744073709551615 0 true = 3 := by decide
example : policy_validate_limits 1 18446744073709551615 1 false = 0 := by decide
example : policy_validate_limits 1 18446744073709551615 1 true = 4 := by decide
example : policy_validate_limits 1 18446744073709551615 18446744073709551615 false = 0 := by decide
example : policy_validate_limits 1 18446744073709551615 18446744073709551615 true = 4 := by decide
example : policy_validate_limits 18446744073709551615 0 0 false = 2 := by decide
example : policy_validate_limits 18446744073709551615 0 0 true = 2 := by decide
example : policy_validate_limits 18446744073709551615 0 1 false = 2 := by decide
example : policy_validate_limits 18446744073709551615 0 1 true = 2 := by decide
example : policy_validate_limits 18446744073709551615 0 18446744073709551615 false = 2 := by decide
example : policy_validate_limits 18446744073709551615 0 18446744073709551615 true = 2 := by decide
example : policy_validate_limits 18446744073709551615 1 0 false = 3 := by decide
example : policy_validate_limits 18446744073709551615 1 0 true = 3 := by decide
example : policy_validate_limits 18446744073709551615 1 1 false = 0 := by decide
example : policy_validate_limits 18446744073709551615 1 1 true = 4 := by decide
example : policy_validate_limits 18446744073709551615 1 18446744073709551615 false = 0 := by decide
example : policy_validate_limits 18446744073709551615 1 18446744073709551615 true = 4 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 0 false = 3 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 0 true = 3 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 1 false = 0 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 1 true = 4 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 18446744073709551615 false = 0 := by decide
example : policy_validate_limits 18446744073709551615 18446744073709551615 18446744073709551615 true = 4 := by decide
example : policy_growth 10 4 3 10 = (false,18446744073709551615) := by decide
example : policy_growth 5 0 5 10 = (true,10) := by decide
example : policy_growth 5 0 5 9 = (false,10) := by decide
example : policy_growth 10 3 5 12 = (true,12) := by decide
#print axioms sub_exact
#print axioms sum_wrap
#print axioms sum_overflow
#print axioms sum_exact
#print axioms sum_guard
#print axioms growth_route
#print axioms replacement_sum
#print axioms growth_exact
#print axioms growth_valid_diagnostic
#print axioms growth_invalid_diagnostic
#print axioms growth_accept
#print axioms growth_accepted_bounds
#print axioms growth_over_cap_diagnostic
#print axioms span_accept
#print axioms span_end
#print axioms span_bounds
#print axioms limits_route
#print axioms limits_ok
#print axioms limits_fuel_priority
#print axioms limits_memory_priority
#print axioms limits_instance_priority
#print axioms limits_backstop_priority
end Vesper.DdcGuestBudgetPolicyProof
