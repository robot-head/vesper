import RealFreshGuard
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem fresh_rejected_large (fuel : Nat) (ctx : Context) (kind width : UInt64)
    (bad : ¬ FreshAllowed ctx kind width) :
    «fresh$fuel» (m:=Option) (fuel+16) ctx kind width = some (Option.none,ctx) := by
  by_cases hk : kind=0
  · by_cases hw : width=1
    · by_cases hb : ctx.g.inputs < ctx.next+1
      · simp [«fresh$fuel»,hk,hw,hb]
      · by_cases hn : ctx.next+1 < ctx.next
        · simp [«fresh$fuel»,hk,hw,hb,hn]
        · have h0 : FreshAllowed ctx kind width := by
            simp [FreshAllowed,freshWires,hk,hw,UInt64.not_lt.mp hb,UInt64.not_lt.mp hn]
          exact False.elim (bad h0)
    · simp [«fresh$fuel»,hk,hw]
  · by_cases hz : width=0
    · simp [«fresh$fuel»,hk,hz]
    · by_cases hl : (128:UInt64)<width
      · simp [«fresh$fuel»,hk,hz,hl]
      · by_cases hb : ctx.g.inputs < ctx.next+width
        · simp [«fresh$fuel»,hk,hz,hl,hb]
        · by_cases hn : ctx.next+width<ctx.next
          · simp [«fresh$fuel»,hk,hz,hl,hb,hn]
          · have h0 : FreshAllowed ctx kind width := by
              simp [FreshAllowed,freshWires,hk,hz,UInt64.not_lt.mp hl,UInt64.not_lt.mp hb,UInt64.not_lt.mp hn]
            exact False.elim (bad h0)

theorem fresh_small_no_value (fuel : Nat) (ctx : Context) (kind width : UInt64)
    (t : Term) (q : Context) (small : fuel<16) :
    «fresh$fuel» (m:=Option) fuel ctx kind width ≠ some (some t,q) := by
  intro h
  have he : fuel=0 ∨ fuel=1 ∨ fuel=2 ∨ fuel=3 ∨ fuel=4 ∨ fuel=5 ∨ fuel=6 ∨ fuel=7 ∨ fuel=8 ∨ fuel=9 ∨ fuel=10 ∨ fuel=11 ∨ fuel=12 ∨ fuel=13 ∨ fuel=14 ∨ fuel=15 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [«fresh$fuel»] at h
  all_goals repeat' split at h
  all_goals simp at h

-- An actual successful result implies all source guard tests accepted,
-- and derives exact kind, width and indexed raw modular wire schedule.
theorem fresh_success (fuel : Nat) (ctx : Context) (kind width : UInt64)
    (t : Term) (q : Context)
    (h : «fresh$fuel» (m:=Option) fuel ctx kind width=some (some t,q)) :
    FreshAllowed ctx kind width ∧ t.kind=kind ∧ FreshBits ctx (freshWires kind width) t.bits ∧
      q={ctx with next:=ctx.next+freshWires kind width} ∧ t.defined=truth q := by
  have hf : 16≤fuel := by
    by_cases hs : fuel<16
    · exact False.elim (fresh_small_no_value fuel ctx kind width t q hs h)
    · omega
  let n := fuel-16
  have he : fuel=n+16 := by dsimp [n]; omega
  rw [he] at h
  have ha : FreshAllowed ctx kind width := by
    by_cases hh : FreshAllowed ctx kind width
    · exact hh
    · rw [fresh_rejected_large n ctx kind width hh] at h
      simp at h
  exact ⟨ha,fresh_accepted_success n ctx kind width t q ha h⟩

theorem fresh_unsigned_success (fuel : Nat) (ctx : Context) (width : UInt64)
    (t : Term) (q : Context) (h : «fresh$fuel» (m:=Option) fuel ctx 1 width=some (some t,q)) :
    0<width.toNat ∧ width.toNat≤128 ∧ t.kind=1 ∧ t.bits.size=width.toNat ∧
      (∀ j : Nat, j<width.toNat → t.bits[j]?=some (input_bit (ctx.next+j.toUInt64))) ∧
      q={ctx with next:=ctx.next+width} := by
  have h0 := fresh_success fuel ctx 1 width t q h
  have allowed : width≠0 ∧ width≤128 ∧ ctx.next+width≤ctx.g.inputs ∧ ctx.next≤ctx.next+width := by
    simpa [FreshAllowed,freshWires] using h0.1
  have hpositive : 0<width.toNat := by
    have hn : width.toNat≠0 := fun hz => allowed.1 (UInt64.toNat_inj.mp hz)
    omega
  have hb : width.toNat≤128 := UInt64.le_iff_toNat_le.mp allowed.2.1
  have hbits : FreshBits ctx width t.bits := by simpa [freshWires] using h0.2.2.1
  exact ⟨hpositive,hb,h0.2.1,hbits.1,hbits.2,by simpa [freshWires] using h0.2.2.2.1⟩
end Vesper
#print axioms Vesper.fresh_rejected_large
#print axioms Vesper.fresh_small_no_value
#print axioms Vesper.fresh_success
#print axioms Vesper.fresh_unsigned_success
