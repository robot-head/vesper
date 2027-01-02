import CommonHooksSplit
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
def FreshBits (ctx : Context) (i : UInt64) (bits : Array UInt64) : Prop :=
  bits.size=i.toNat ∧ ∀ j : Nat, j<i.toNat → bits[j]?=some (input_bit (ctx.next+j.toUInt64))

theorem fresh_bits_zero (ctx : Context) : FreshBits ctx 0 #[] := by
  constructor
  · rfl
  · intro j h
    simp at h

theorem fresh_bits_push (ctx : Context) (i bound : UInt64) (bits : Array UInt64)
    (guard : i<bound) (h : FreshBits ctx i bits) :
    (i+1).toNat=i.toNat+1 ∧ FreshBits ctx (i+1) (bits.push (input_bit (ctx.next+i))) := by
  have hi : i.toNat<bound.toNat := UInt64.lt_iff_toNat_lt.mp guard
  have hb : bound.toNat<2^64 := UInt64.toNat_lt bound
  have hs : i.toNat+1<2^64 := by omega
  have hn : (i+1).toNat=i.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hs]
  refine ⟨hn,?_,?_⟩
  · simp [h.1,hn]
  · intro j hj
    rw [hn] at hj
    by_cases jeq : j=i.toNat
    · subst j
      rw [←h.1,Array.getElem?_push_size,h.1]
      have ht : i.toNat.toUInt64=i := by
        apply UInt64.toNat_inj.mp
        simp
      rw [ht]
    · have hjlt : j<i.toNat := by omega
      rw [Array.getElem?_push]
      simp only [h.1,jeq,ite_false]
      exact h.2 j hjlt

theorem fresh_loop_step (fuel : Nat) (i bound : UInt64) (bits : Array UInt64)
    (wires : UInt64) (ctx : Context) (kind : UInt64) (guard : i<bound) :
    «$block_fresh_23$fuel» (m:=Option) (fuel+3) i bound bits wires ctx kind =
      «$block_fresh_23$fuel» (m:=Option) fuel (i+1) bound (bits.push (input_bit (ctx.next+i))) wires ctx kind := by
  rw [«$block_fresh_23$fuel»]
  simp only [guard,decide_true,ite_true]
  rfl

theorem fresh_loop_terminal (fuel : Nat) (i bound : UInt64) (bits : Array UInt64)
    (wires : UInt64) (ctx : Context) (kind : UInt64) (guard : ¬i<bound) :
    «$block_fresh_23$fuel» (m:=Option) (fuel+2) i bound bits wires ctx kind =
      some (some (make kind bits (truth {ctx with next:=ctx.next+wires})),{ctx with next:=ctx.next+wires}) := by
  rw [«$block_fresh_23$fuel»]
  simp only [guard,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem fresh_loop_success (fuel : Nat) (ctx : Context) (kind wires : UInt64)
    (i bound : UInt64) (bits : Array UInt64) (t : Term) (q : Context)
    (hi : i≤bound) (hb : FreshBits ctx i bits)
    (h : «$block_fresh_23$fuel» (m:=Option) fuel i bound bits wires ctx kind=some (some t,q)) :
    t.kind=kind ∧ FreshBits ctx bound t.bits ∧
    q={ctx with next:=ctx.next+wires} ∧ t.defined=truth q := by
  induction fuel using Nat.strongRecOn generalizing i bits t q with
  | ind fuel ih =>
    by_cases lt : i<bound
    · have hf : 3≤fuel := by
        by_cases hh : 3≤fuel
        · exact hh
        · have he : fuel=0 ∨ fuel=1 ∨ fuel=2 := by omega
          rcases he with rfl|rfl|rfl
          all_goals simp [«$block_fresh_23$fuel»,«$block_fresh_24$fuel»,«$block_fresh_26$fuel»,lt] at h
      let n := fuel-3
      have he : fuel=n+3 := by dsimp [n]; omega
      rw [he,fresh_loop_step n i bound bits wires ctx kind lt] at h
      have hs := fresh_bits_push ctx i bound bits lt hb
      have hi' : i+1≤bound := UInt64.le_iff_toNat_le.mpr (by rw [hs.1]; have hl := UInt64.lt_iff_toNat_lt.mp lt; omega)
      exact ih n (by dsimp [n]; omega) (i+1) (bits.push (input_bit (ctx.next+i))) t q hi' hs.2 h
    · have heq : i=bound := by
        apply UInt64.toNat_inj.mp
        have h1 := UInt64.le_iff_toNat_le.mp hi
        have h2 : ¬i.toNat<bound.toNat := fun hx => lt (UInt64.lt_iff_toNat_lt.mpr hx)
        omega
      subst i
      have hf : 2≤fuel := by
        by_cases hh : 2≤fuel
        · exact hh
        · have he : fuel=0 ∨ fuel=1 := by omega
          rcases he with rfl|rfl
          all_goals simp [«$block_fresh_23$fuel»,«$block_fresh_25$fuel»] at h
      let n := fuel-2
      have he : fuel=n+2 := by dsimp [n]; omega
      rw [he,fresh_loop_terminal n bound bound bits wires ctx kind (by exact lt)] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨ht,hq⟩ := h
      cases ht
      cases hq
      exact ⟨rfl,hb,rfl,rfl⟩
end Vesper
#print axioms Vesper.fresh_bits_zero
#print axioms Vesper.fresh_bits_push
#print axioms Vesper.fresh_loop_step
#print axioms Vesper.fresh_loop_terminal
#print axioms Vesper.fresh_loop_success
