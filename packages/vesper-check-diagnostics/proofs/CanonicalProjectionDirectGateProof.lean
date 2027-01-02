import FieldRoot
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

def noDirect : DirectRow := (noRoot,noRoot,0)

def directGuard (ck : Ck) (ex : Ex) (arg : Arg) (found : UInt32) (pass : UInt8) : Bool :=
  let callee := «Ck::ex» ck ex.x
  (((((found != noRoot || !arg.explicit) || arg.pass != pass) ||
      fieldRootModel ck arg.expr == noRoot) || callee.kind != 5) || callee.y != 0) ||
      ex_site ck ex.x != absent

def directSigBad (ck : Ck) (ex : Ex) (i : UInt64) (pass : UInt8) : Bool :=
  let f := resolvedCallee ck («Ck::ex» ck ex.x)
  let sig := «Ck::fsig» ck f
  f == noRoot || sig.effect != noRoot || sig.param_count != ex.n ||
    (selectedFormal ck sig i).pass != pass

def directCallIndex (id : UInt64) : UInt32 := UInt32.ofInt (Int.ofNat id.toNat)

theorem direct_guard_replay (ck : Ck) (ex : Ex) (arg : Arg) (found : UInt32)
    (oi ob ai ab id i start stop : UInt64) (pass : UInt8) (tail : Nat)
    (fit : ck.exs.size < 2^64) (enough : 13*ck.exs.size+4 ≤ tail) :
    «$block_direct_argument_22$fuel» (m := Option) (tail+12) oi ob ai ab found id ex i arg ck stop pass start =
    «$block_direct_argument_41$fuel» (m := Option) tail oi ob ai ab id ex i arg («Ck::ex» ck ex.x) ck stop pass start
      (directGuard ck ex arg found pass) := by
  let callee := «Ck::ex» ck ex.x
  let b1 := found != noRoot || !arg.explicit
  let b2 := b1 || arg.pass != pass
  let b3 := b2 || fieldRootModel ck arg.expr == noRoot
  let b4 := b3 || callee.kind != 5
  let b5 := b4 || callee.y != 0
  rw [«$block_direct_argument_22$fuel»]
  have h1 : (if found != noRoot then
      «$block_direct_argument_24$fuel» (m := Option) (tail+11) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_25$fuel» (m := Option) (tail+11) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_26$fuel» (m := Option) (tail+10) oi ob ai ab id ex i arg callee ck stop pass start b1 := by
    by_cases h : found = noRoot
    · simp only [h,bne_self_eq_false]
      rw [«$block_direct_argument_25$fuel»]
      simp [b1,h]
    · simp only [bne_iff_ne.mpr h,ite_true]
      rw [«$block_direct_argument_24$fuel»]
      have hb : b1 = true := by simp [b1,bne_iff_ne.mpr h]
      rw [hb]
  change (if found != noRoot then _ else _) = _
  rw [h1,«$block_direct_argument_26$fuel»]
  have h2 : (if b1 then
      «$block_direct_argument_27$fuel» (m := Option) (tail+9) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_28$fuel» (m := Option) (tail+9) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_29$fuel» (m := Option) (tail+8) oi ob ai ab id ex i arg callee ck stop pass start b2 := by
    cases hb : b1
    · simp only [Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_28$fuel»]
      simp [b2,hb]
    · simp only [ite_true]
      rw [«$block_direct_argument_27$fuel»]
      simp [b2,hb]
  rw [h2,«$block_direct_argument_29$fuel»]
  have h3 : (if b2 then
      «$block_direct_argument_30$fuel» (m := Option) (tail+7) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_31$fuel» (m := Option) (tail+7) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_32$fuel» (m := Option) (tail+6) oi ob ai ab id ex i arg callee ck stop pass start b3 := by
    cases hb : b2
    · simp only [Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_31$fuel»]
      have hr := field_root_replay ck arg.expr (tail+6) fit (by omega)
      simp only [hr]
      change «$block_direct_argument_32$fuel» (m := Option) (tail+6) oi ob ai ab id ex i arg callee ck stop pass start
        (fieldRootModel ck arg.expr == noRoot) = _
      simp [b3,hb]
    · simp only [ite_true]
      rw [«$block_direct_argument_30$fuel»]
      simp [b3,hb]
  rw [h3,«$block_direct_argument_32$fuel»]
  have h4 : (if b3 then
      «$block_direct_argument_33$fuel» (m := Option) (tail+5) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_34$fuel» (m := Option) (tail+5) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_35$fuel» (m := Option) (tail+4) oi ob ai ab id ex i arg callee ck stop pass start b4 := by
    cases hb : b3
    · simp only [Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_34$fuel»]
      simp [b4,hb]
    · simp only [ite_true]
      rw [«$block_direct_argument_33$fuel»]
      simp [b4,hb]
  rw [h4,«$block_direct_argument_35$fuel»]
  have h5 : (if b4 then
      «$block_direct_argument_36$fuel» (m := Option) (tail+3) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_37$fuel» (m := Option) (tail+3) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_38$fuel» (m := Option) (tail+2) oi ob ai ab id ex i arg callee ck stop pass start b5 := by
    cases hb : b4
    · simp only [Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_37$fuel»]
      simp [b5,hb]
    · simp only [ite_true]
      rw [«$block_direct_argument_36$fuel»]
      simp [b5,hb]
  rw [h5,«$block_direct_argument_38$fuel»]
  have h6 : (if b5 then
      «$block_direct_argument_39$fuel» (m := Option) (tail+1) oi ob ai ab id ex i arg callee ck stop pass start
      else «$block_direct_argument_40$fuel» (m := Option) (tail+1) oi ob ai ab id ex i arg callee ck stop pass start) =
    «$block_direct_argument_41$fuel» (m := Option) tail oi ob ai ab id ex i arg callee ck stop pass start
      (b5 || ex_site ck ex.x != absent) := by
    cases hb : b5
    · simp only [Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_40$fuel»]
      rfl
    · simp only [ite_true]
      rw [«$block_direct_argument_39$fuel»]
      rfl
  rw [h6]
  rfl

theorem direct_sig_replay (ck : Ck) (ex : Ex) (arg : Arg)
    (oi ob ai ab id i start stop : UInt64) (pass : UInt8) (tail : Nat)
    (bad : Bool) :
    «$block_direct_argument_41$fuel» (m := Option) (tail+11) oi ob ai ab id ex i arg («Ck::ex» ck ex.x) ck stop pass start bad =
    if bad || directSigBad ck ex i pass then some noDirect
    else «$block_direct_argument_60$fuel» (m := Option) tail oi ob ai ab arg.expr id ex
      (directCallIndex id) i ck stop pass start := by
  let callee := «Ck::ex» ck ex.x
  let f := resolvedCallee ck callee
  let sig := «Ck::fsig» ck f
  cases bad
  · rw [«$block_direct_argument_41$fuel»,«$block_direct_argument_43$fuel»,«$block_direct_argument_44$fuel»]
    change (if fn_index ck callee.x == noRoot then _ else _) = _
    have hf : fn_index ck callee.x = f := by
      change callee_fn ck callee = resolvedCallee ck callee
      exact resolved_callee_replay ck callee
    rw [hf]
    by_cases h : f = noRoot
    · simp only [h,beq_self_eq_true,ite_true]
      rw [«$block_direct_argument_46$fuel»]
      simp [directSigBad,f,callee,h,noDirect,noRoot]
    · simp only [show (f == noRoot) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
      rw [«$block_direct_argument_47$fuel»,«$block_direct_argument_48$fuel»]
      change (if sig.effect != noRoot then _ else _) = _
      have hs : (if sig.effect != noRoot then
          «$block_direct_argument_50$fuel» (m := Option) (tail+6) oi ob ai ab sig id ex i arg ck stop pass start
        else «$block_direct_argument_51$fuel» (m := Option) (tail+6) oi ob ai ab sig id ex i arg ck stop pass start) =
        «$block_direct_argument_52$fuel» (m := Option) (tail+5) oi ob ai ab sig id ex i arg ck stop pass start
         (sig.effect != noRoot || sig.param_count != ex.n) := by
        by_cases he : sig.effect = noRoot
        · simp only [he,bne_self_eq_false,Bool.false_eq_true,ite_false,Bool.false_or]
          rw [«$block_direct_argument_51$fuel»]
        · simp only [bne_iff_ne.mpr he,ite_true,Bool.true_or]
          rw [«$block_direct_argument_50$fuel»]
      rw [hs,«$block_direct_argument_52$fuel»]
      let b := sig.effect != noRoot || sig.param_count != ex.n
      have hp : (if b then
          «$block_direct_argument_53$fuel» (m := Option) (tail+4) oi ob ai ab id ex i arg ck stop pass start
        else «$block_direct_argument_54$fuel» (m := Option) (tail+4) oi ob ai ab sig id ex i arg ck stop pass start) =
        «$block_direct_argument_55$fuel» (m := Option) (tail+3) oi ob ai ab id ex i arg ck stop pass start
          (b || (selectedFormal ck sig i).pass != pass) := by
        cases hb : b
        · simp only [Bool.false_eq_true,ite_false,Bool.false_or]
          rw [«$block_direct_argument_54$fuel»]
          rfl
        · simp only [ite_true,Bool.true_or]
          rw [«$block_direct_argument_53$fuel»]
      rw [hp,«$block_direct_argument_55$fuel»]
      have model : directSigBad ck ex i pass = (b || (selectedFormal ck sig i).pass != pass) := by
        change (((f == noRoot || sig.effect != noRoot) || sig.param_count != ex.n) || (selectedFormal ck sig i).pass != pass) = _
        simp only [show (f == noRoot) = false from beq_eq_false_iff_ne.mpr h,Bool.false_or]
        rfl
      rw [model]
      cases hb : (b || (selectedFormal ck sig i).pass != pass)
      · rw [«$block_direct_argument_57$fuel»,«$block_direct_argument_58$fuel»]
        simp [directCallIndex]
      · rw [«$block_direct_argument_56$fuel»]
        simp [noDirect,noRoot]
  · rw [«$block_direct_argument_41$fuel»,«$block_direct_argument_42$fuel»]
    rfl

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.direct_guard_replay
#print axioms Vesper.CanonicalProjection.direct_sig_replay
