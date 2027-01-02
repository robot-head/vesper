import ProjectedAt
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def resolvedCallee (ck : Ck) (callee : Ex) : UInt32 :=
  let entry := u32_at ck.fn_by_name (w callee.x)
  if entry == 0 then 4294967295 else entry - 1

theorem resolved_callee_replay (ck : Ck) (callee : Ex) :
    callee_fn ck callee = resolvedCallee ck callee := by
  simp [callee_fn,«$block_callee_fn_0»,fn_index,«$block_fn_index_0»,«$block_fn_index_1»,
    «$block_fn_index_2»,«$block_fn_index_3»,resolvedCallee]
  split <;> rfl

def selectedFormal (ck : Ck) (sig : FnSig) (index : UInt64) : ParamSig :=
  «Ck::param» ck (UInt64.ofInt (Int.ofNat sig.param_start.toNat) + index)

def formalProjection (proj : Projections) (formal : ParamSig) : UInt64 :=
  let pi := projectedAtModel proj formal.start formal.end 0 proj.params.size
  if pi == absent || path_count proj pi != UInt64.ofInt (Int.ofNat formal.projections.toNat)
  then absent else pi

def argumentProjectionModel (ck : Ck) (proj : Projections) (call : UInt32) (i : UInt64) : UInt64 :=
  let ex := «Ck::ex» ck call
  let callee := «Ck::ex» ck ex.x
  if callee.kind != 5 || ex_site ck ex.x != absent then absent
  else
    let f := resolvedCallee ck callee
    if f == 4294967295 then absent
    else
      let sig := «Ck::fsig» ck f
      if sig.effect != 4294967295 || sig.param_count != ex.n ||
          decide (i ≥ UInt64.ofInt (Int.ofNat sig.param_count.toNat)) then absent
      else
        let p := selectedFormal ck sig i
        let arg := actual_arg ck ex i
        if p.projections == 0 || (arg.explicit && arg.pass != p.pass)
        then absent
        else formalProjection proj p

theorem formal_projection_lookup (proj : Projections) (formal : ParamSig) (ck : Ck)
    (fuel : Nat) (fit : proj.params.size < 2^64)
    (enough : 9*proj.params.size+10 ≤ fuel) :
    «$block_argument_projection_30$fuel» (m := Option) fuel formal ck proj =
      some (formalProjection proj formal) := by
  let tail := fuel-6
  have fe : fuel = tail+6 := by dsimp [tail]; omega
  rw [fe,«$block_argument_projection_30$fuel»]
  have found := projected_at_replay proj formal.start formal.end (tail+5) fit (by dsimp [tail]; omega)
  simp only [found]
  let pi := projectedAtModel proj formal.start formal.end 0 proj.params.size
  change (if pi == (18446744073709551615 : UInt64) then _ else _) = _
  by_cases hp : pi = absent
  · simp only [hp,absent,beq_self_eq_true,ite_true]
    rw [«$block_argument_projection_32$fuel»,«$block_argument_projection_34$fuel»,«$block_argument_projection_35$fuel»]
    simp [formalProjection,show projectedAtModel proj formal.start formal.end 0 proj.params.size = absent from hp,absent]
  · have hp' : pi ≠ (18446744073709551615 : UInt64) := hp
    simp only [show (pi == (18446744073709551615 : UInt64)) = false from beq_eq_false_iff_ne.mpr hp',Bool.false_eq_true,ite_false]
    rw [«$block_argument_projection_33$fuel»]
    change «$block_argument_projection_34$fuel» (m := Option) (tail+4) pi ck
       (path_count proj pi != UInt64.ofInt (Int.ofNat formal.projections.toNat)) = _
    by_cases hc : path_count proj pi = UInt64.ofInt (Int.ofNat formal.projections.toNat)
    · simp only [hc,bne_self_eq_false]
      rw [«$block_argument_projection_34$fuel»,«$block_argument_projection_36$fuel»,«$block_argument_projection_37$fuel»]
      simp [formalProjection,pi,hp',hc,absent]
    · simp only [bne_iff_ne.mpr hc]
      rw [«$block_argument_projection_34$fuel»,«$block_argument_projection_35$fuel»]
      have hc' : path_count proj (projectedAtModel proj formal.start formal.end 0 proj.params.size) ≠ UInt64.ofInt (Int.ofNat formal.projections.toNat) := hc
      simp [formalProjection,pi,hp',absent]
      intro hcount
      exact False.elim (hc' hcount)

theorem argument_projection_replay (ck : Ck) (proj : Projections) (call : UInt32) (i : UInt64)
    (fuel : Nat) (fit : proj.params.size < 2^64)
    (enough : 9*proj.params.size+40 ≤ fuel) :
    «argument_projection$fuel» (m := Option) fuel ck proj call i =
    some (argumentProjectionModel ck proj call i) := by
  let tail := fuel-40
  have fe : fuel = tail+40 := by dsimp [tail]; omega
  let ex := «Ck::ex» ck call
  let callee := «Ck::ex» ck ex.x
  let f := resolvedCallee ck callee
  let sig := «Ck::fsig» ck f
  let formal := selectedFormal ck sig i
  let arg := actual_arg ck ex i
  rw [fe,«argument_projection$fuel»,«$block_argument_projection_0$fuel»]
  change (if callee.kind != 5 then _ else _) = _
  by_cases hk : callee.kind = 5
  · simp only [hk,bne_self_eq_false]
    rw [«$block_argument_projection_2$fuel»]
    by_cases hs : ex_site ck ex.x = absent
    · have hs' : ex_site ck ex.x = (18446744073709551615 : UInt64) := hs
      change «$block_argument_projection_3$fuel» (m := Option) (tail+37) ex callee ck i proj
        (ex_site ck ex.x != (18446744073709551615 : UInt64)) = _
      simp only [hs',bne_self_eq_false]
      rw [«$block_argument_projection_3$fuel»,«$block_argument_projection_5$fuel»,«$block_argument_projection_6$fuel»]
      change (if callee_fn ck callee == 4294967295 then _ else _) = _
      rw [resolved_callee_replay]
      change (if f == 4294967295 then _ else _) = _
      by_cases hf : f = 4294967295
      · simp only [hf,beq_self_eq_true,ite_true]
        rw [«$block_argument_projection_8$fuel»]
        simp [argumentProjectionModel,ex,callee,f,hk,hs,hf,absent]
      · simp only [show (f == 4294967295) = false from beq_eq_false_iff_ne.mpr hf,Bool.false_eq_true,ite_false]
        rw [«$block_argument_projection_9$fuel»,«$block_argument_projection_10$fuel»]
        change (if sig.effect != 4294967295 then _ else _) = _
        by_cases he : sig.effect = 4294967295
        · simp only [he,bne_self_eq_false]
          rw [«$block_argument_projection_13$fuel»]
          change «$block_argument_projection_14$fuel» (m := Option) (tail+31) ex sig ck i proj (sig.param_count != ex.n) = _
          by_cases hn : sig.param_count = ex.n
          · simp only [hn,bne_self_eq_false]
            rw [«$block_argument_projection_14$fuel»,«$block_argument_projection_16$fuel»]
            change «$block_argument_projection_17$fuel» (m := Option) (tail+29) ex sig ck i proj
              (decide (i ≥ UInt64.ofInt (Int.ofNat sig.param_count.toNat))) = _
            by_cases hi : i ≥ UInt64.ofInt (Int.ofNat sig.param_count.toNat)
            · have hi' : i ≥ UInt64.ofInt (Int.ofNat ex.n.toNat) := by simpa only [hn] using hi
              simp only [hi,decide_true]
              rw [«$block_argument_projection_17$fuel»,«$block_argument_projection_18$fuel»]
              simp [argumentProjectionModel,ex,callee,f,sig,hk,hs,hf,he,hn,absent]
              intro hlt _ _
              change i < UInt64.ofInt (Int.ofNat ex.n.toNat) at hlt
              have hn1 := UInt64.le_iff_toNat_le.mp hi'
              have hn2 := UInt64.lt_iff_toNat_lt.mp hlt
              omega
            · have hi' : ¬i ≥ UInt64.ofInt (Int.ofNat ex.n.toNat) := by simpa only [hn] using hi
              simp only [hi,decide_false]
              rw [«$block_argument_projection_17$fuel»,«$block_argument_projection_19$fuel»,«$block_argument_projection_20$fuel»]
              change (if formal.projections == 0 then _ else _) = _
              by_cases hp : formal.projections = 0
              · simp only [hp,beq_self_eq_true,ite_true]
                rw [«$block_argument_projection_22$fuel»,«$block_argument_projection_24$fuel»,«$block_argument_projection_28$fuel»]
                simp [argumentProjectionModel,ex,callee,f,sig,formal,hk,hs,hf,he,hn,hp,absent]
              · simp only [show (formal.projections == 0) = false from beq_eq_false_iff_ne.mpr hp,Bool.false_eq_true,ite_false]
                rw [«$block_argument_projection_23$fuel»]
                change (if arg.explicit then _ else _) = _
                cases ha : arg.explicit
                · simp only [Bool.false_eq_true,ite_false]
                  rw [«$block_argument_projection_26$fuel»,«$block_argument_projection_27$fuel»,«$block_argument_projection_24$fuel»,«$block_argument_projection_29$fuel»]
                  change «$block_argument_projection_30$fuel» (m := Option) (tail+21) formal ck proj = _
                  rw [formal_projection_lookup proj formal ck _ fit (by dsimp [tail]; omega)]
                  simp [argumentProjectionModel,ex,callee,f,sig,formal,arg,hk,hs,hf,he,hn,hp,ha,absent]
                  intro hge
                  exact False.elim (hi' hge)
                · simp only [ite_true]
                  rw [«$block_argument_projection_25$fuel»,«$block_argument_projection_27$fuel»]
                  change «$block_argument_projection_24$fuel» (m := Option) (tail+23) formal ck proj (arg.pass != formal.pass) = _
                  by_cases hpass : arg.pass = formal.pass
                  · simp only [hpass,bne_self_eq_false]
                    rw [«$block_argument_projection_24$fuel»,«$block_argument_projection_29$fuel»]
                    change «$block_argument_projection_30$fuel» (m := Option) (tail+21) formal ck proj = _
                    rw [formal_projection_lookup proj formal ck _ fit (by dsimp [tail]; omega)]
                    simp [argumentProjectionModel,ex,callee,f,sig,formal,arg,hk,hs,hf,he,hn,hp,ha,hpass,absent]
                    intro hge
                    exact False.elim (hi' hge)
                  · simp only [bne_iff_ne.mpr hpass]
                    rw [«$block_argument_projection_24$fuel»,«$block_argument_projection_28$fuel»]
                    simp [argumentProjectionModel,ex,callee,f,sig,formal,arg,hk,hs,hf,he,hn,hp,ha,hpass,absent]
          · simp only [bne_iff_ne.mpr hn]
            rw [«$block_argument_projection_14$fuel»,«$block_argument_projection_15$fuel»,«$block_argument_projection_17$fuel»,«$block_argument_projection_18$fuel»]
            simp [argumentProjectionModel,ex,callee,f,sig,hk,hs,hf,he,hn,absent]
        · simp only [bne_iff_ne.mpr he]
          rw [«$block_argument_projection_12$fuel»,«$block_argument_projection_14$fuel»,«$block_argument_projection_15$fuel»,«$block_argument_projection_17$fuel»,«$block_argument_projection_18$fuel»]
          simp [argumentProjectionModel,ex,callee,f,sig,hk,hs,hf,he,absent]
    · have hs' : ex_site ck ex.x ≠ (18446744073709551615 : UInt64) := hs
      change «$block_argument_projection_3$fuel» (m := Option) (tail+37) ex callee ck i proj
        (ex_site ck ex.x != (18446744073709551615 : UInt64)) = _
      simp only [bne_iff_ne.mpr hs']
      rw [«$block_argument_projection_3$fuel»,«$block_argument_projection_4$fuel»]
      simp [argumentProjectionModel,ex,callee,hk,hs',absent]
  · simp only [bne_iff_ne.mpr hk]
    rw [«$block_argument_projection_1$fuel»,«$block_argument_projection_3$fuel»,«$block_argument_projection_4$fuel»]
    simp [argumentProjectionModel,ex,callee,hk,absent]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.resolved_callee_replay
#print axioms Vesper.CanonicalProjection.formal_projection_lookup
#print axioms Vesper.CanonicalProjection.argument_projection_replay
