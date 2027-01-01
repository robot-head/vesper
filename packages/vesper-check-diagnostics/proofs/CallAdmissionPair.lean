import Full
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 300000

def PackedCommonPrefix (path : Array UInt64) (prior next : ContractLoan) : Prop :=
  ∀ i : UInt64, i < prior.count → i < next.count →
    path[(prior.first+i).toNat]? = path[(next.first+i).toNat]?

def PackedAllowed (path : Array UInt64) (prior next : ContractLoan) : Prop :=
  prior.slot = next.slot → PackedCommonPrefix path prior next →
    prior.writes = false ∧ next.writes = false

theorem same_competes (prior next : ContractLoan)
    (hs : prior.slot = next.slot) (hw : prior.writes = true ∨ next.writes = true) :
    update_competes prior.slot next.slot prior.writes next.writes = true := by
  cases hp : prior.writes <;> cases hn : next.writes <;> simp [update_competes,hs,hp,hn] at *
#print axioms same_competes

theorem equal_prefix_step (word : UInt64) :
    update_shared_prefix true word word = true := by simp [update_shared_prefix]
#print axioms equal_prefix_step

theorem actual_equal_pair_step (f : Nat) (path : Array UInt64)
    (prior next : ContractLoan) (i word : UInt64)
    (hprior : i < prior.count) (hnext : i ≠ next.count)
    (hl : path[(prior.first+i).toNat]? = some word)
    (hr : path[(next.first+i).toNat]? = some word) :
    «$block_separate_loans_1$fuel» (m := Option) (f+11) prior.count i true next path prior =
      «$block_separate_loans_1$fuel» (m := Option) f prior.count (i+1) true next path prior := by
  have hl' : path[(prior.first.toNat+i.toNat)%18446744073709551616]? = some word := by simpa using hl
  have hr' : path[(next.first.toNat+i.toNat)%18446744073709551616]? = some word := by simpa using hr
  simp [«$block_separate_loans_1$fuel», «$block_separate_loans_2$fuel»,
    «$block_separate_loans_5$fuel», «$block_separate_loans_6$fuel»,
    «$block_separate_loans_8$fuel», «$block_separate_loans_9$fuel»,
    «$block_separate_loans_12$fuel», «$block_separate_loans_11$fuel»,
    «$block_separate_loans_16$fuel», «$block_separate_loans_15$fuel»,
    «$block_separate_loans_19$fuel», hprior,hnext,hl',hr',equal_prefix_step]
#print axioms actual_equal_pair_step

theorem actual_prefix_refused (path : Array UInt64) (prior next : ContractLoan)
    (h : PackedCommonPrefix path prior next) :
    ∀ fuel : Nat, ∀ i : UInt64, i ≤ next.count →
      «$block_separate_loans_1$fuel» (m := Option) fuel prior.count i true next path prior ≠ some true := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i hle
    by_cases hprior : i < prior.count
    · by_cases hnext : i = next.count
      · subst i
        rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨z⟩⟩⟩⟩⟩⟩
        all_goals simp [«$block_separate_loans_1$fuel»,hprior,«$block_separate_loans_2$fuel»,
          «$block_separate_loans_5$fuel»,«$block_separate_loans_6$fuel»]
      · have hnlt : i < next.count := UInt64.lt_of_le_of_ne hle hnext
        have he := h i hprior hnlt
        cases hread : path[(prior.first+i).toNat]? with
        | none =>
          have hread' : path[(prior.first.toNat+i.toNat)%18446744073709551616]? = Option.none := by simpa using hread
          rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨z⟩⟩⟩⟩⟩⟩⟩
          all_goals simp [«$block_separate_loans_1$fuel»,hprior,«$block_separate_loans_2$fuel»,
            «$block_separate_loans_5$fuel»,«$block_separate_loans_6$fuel»,«$block_separate_loans_8$fuel»,
            «$block_separate_loans_9$fuel»,hnext,hread']
        | some word =>
          have hright : path[(next.first+i).toNat]? = some word := he.symm.trans hread
          have hl' : path[(prior.first.toNat+i.toNat)%18446744073709551616]? = some word := by simpa using hread
          have hr' : path[(next.first.toNat+i.toNat)%18446744073709551616]? = some word := by simpa using hright
          rcases fuel with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨z⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals try simp [«$block_separate_loans_1$fuel»,hprior,«$block_separate_loans_2$fuel»,
            «$block_separate_loans_5$fuel»,«$block_separate_loans_6$fuel»,«$block_separate_loans_8$fuel»,
            «$block_separate_loans_9$fuel»,«$block_separate_loans_12$fuel»,«$block_separate_loans_11$fuel»,
            «$block_separate_loans_16$fuel»,«$block_separate_loans_15$fuel»,«$block_separate_loans_19$fuel»,
            hnext,hl',hr',equal_prefix_step]
          have hi' : (i+1).toNat ≤ next.count.toNat := by
            have hn : i.toNat < next.count.toNat := UInt64.lt_iff_toNat_lt.mp hnlt
            have hmax := next.count.toNat_lt
            simp
            omega
          exact ih z (by omega) (i+1) (UInt64.le_iff_toNat_le.mpr hi')
    · rcases fuel with _ | ⟨_ | ⟨z⟩⟩
      all_goals simp [«$block_separate_loans_1$fuel»,hprior]
#print axioms actual_prefix_refused

theorem actual_separation_allowed (fuel : Nat) (path : Array UInt64) (prior next : ContractLoan)
    (ha : «separate_loans$fuel» (m := Option) fuel path prior next = some true) :
    PackedAllowed path prior next := by
  intro hs hp
  by_cases hw : prior.writes = false ∧ next.writes = false
  · exact hw
  · have hc : prior.writes = true ∨ next.writes = true := by
      cases h₁ : prior.writes <;> cases h₂ : next.writes <;> simp_all
    have hcomp := same_competes prior next hs hc
    rcases fuel with _ | ⟨_ | f⟩
    all_goals try simp [«separate_loans$fuel»,hcomp] at ha
    exact False.elim (actual_prefix_refused path prior next hp f 0 (by simp) ha)
#print axioms actual_separation_allowed
end Vesper
