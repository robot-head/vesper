import EqCommonArenaWord
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

-- Exact one-bit CERT_BIT_AND rewrite order in original checker.
def andRewrite (z x y : UInt64) : Option UInt64 :=
  if x=y then some x
  else if x=z ∨ y=z then some z
  else if x=c_negate z then some y
  else if y=c_negate z then some x
  else if x=c_negate y then some z
  else Option.none

def oneBitAndLoop (z x y inputs : UInt64) (fuel : Nat) :=
  «$block_rewrite_bitwise_9$fuel» (m:=Option) fuel 0 1 z #[] #[x] #[y] inputs 0

def andRewriteBool (z x y : UInt64) : Option UInt64 :=
  if x==y then some x
  else if x==z then some z
  else if y==z then some z
  else if x==c_negate z then some y
  else if y==c_negate z then some x
  else if x==c_negate y then some z
  else Option.none

theorem and_rewrite_bool_eq (z x y : UInt64) :
    andRewriteBool z x y=andRewrite z x y := by
  unfold andRewriteBool andRewrite
  simp only [beq_iff_eq]
  by_cases a:x=y <;> by_cases b:x=z <;> by_cases c:y=z <;> simp only [a,b,c,ite_true,ite_false,true_or,false_or]

#print axioms and_rewrite_bool_eq

theorem actual_and_rewrite_loop (z x y inputs : UInt64) (n : Nat) :
    oneBitAndLoop z x y inputs (n+60)=some ((andRewrite z x y).map (fun v=>#[v])) := by
  rw [←and_rewrite_bool_eq]
  cases same:(x==y) <;> cases zx:(x==z) <;> cases zy:(y==z) <;>
  cases ox:(x==c_negate z) <;> cases oy:(y==c_negate z) <;> cases opp:(x==c_negate y) <;>
  simp [oneBitAndLoop,andRewriteBool,«at»,«$block_at_0»,«Option::unwrap_or»,same,zx,zy,ox,oy,opp,
    «$block_rewrite_bitwise_9$fuel», «$block_rewrite_bitwise_10$fuel», «$block_rewrite_bitwise_12$fuel»,
    «$block_rewrite_bitwise_13$fuel», «$block_rewrite_bitwise_14$fuel», «$block_rewrite_bitwise_15$fuel»,
    «$block_rewrite_bitwise_16$fuel», «$block_rewrite_bitwise_17$fuel», «$block_rewrite_bitwise_18$fuel»,
    «$block_rewrite_bitwise_19$fuel», «$block_rewrite_bitwise_20$fuel», «$block_rewrite_bitwise_21$fuel»,
    «$block_rewrite_bitwise_22$fuel», «$block_rewrite_bitwise_23$fuel», «$block_rewrite_bitwise_24$fuel»,
    «$block_rewrite_bitwise_25$fuel», «$block_rewrite_bitwise_26$fuel», «$block_rewrite_bitwise_27$fuel»,
    «$block_rewrite_bitwise_28$fuel», «$block_rewrite_bitwise_29$fuel», «$block_rewrite_bitwise_30$fuel»,
    «$block_rewrite_bitwise_31$fuel», «$block_rewrite_bitwise_32$fuel», «$block_rewrite_bitwise_33$fuel»,
    «$block_rewrite_bitwise_34$fuel», «$block_rewrite_bitwise_35$fuel», «$block_rewrite_bitwise_36$fuel»,
    «$block_rewrite_bitwise_37$fuel», «$block_rewrite_bitwise_38$fuel», «$block_rewrite_bitwise_39$fuel»,
    «$block_rewrite_bitwise_41$fuel», «$block_rewrite_bitwise_42$fuel», «$block_rewrite_bitwise_43$fuel»,
    «$block_rewrite_bitwise_44$fuel», «$block_rewrite_bitwise_46$fuel», «$block_rewrite_bitwise_47$fuel»,
    «$block_rewrite_bitwise_48$fuel», «$block_rewrite_bitwise_49$fuel», «$block_rewrite_bitwise_50$fuel»,
    «$block_rewrite_bitwise_51$fuel», «$block_rewrite_bitwise_52$fuel», «$block_rewrite_bitwise_53$fuel»,
    «$block_rewrite_bitwise_54$fuel», «$block_rewrite_bitwise_55$fuel», «$block_rewrite_bitwise_56$fuel»,
    «$block_rewrite_bitwise_57$fuel», «$block_rewrite_bitwise_58$fuel», «$block_rewrite_bitwise_59$fuel»,
    «$block_rewrite_bitwise_60$fuel», «$block_rewrite_bitwise_61$fuel», «$block_rewrite_bitwise_63$fuel»,
    «$block_rewrite_bitwise_65$fuel», «$block_rewrite_bitwise_67$fuel», «$block_rewrite_bitwise_68$fuel»,
    «$block_rewrite_bitwise_69$fuel», «$block_rewrite_bitwise_70$fuel», «$block_rewrite_bitwise_71$fuel»,
    «$block_rewrite_bitwise_72$fuel», «$block_rewrite_bitwise_73$fuel», «$block_rewrite_bitwise_74$fuel»,
    «$block_rewrite_bitwise_76$fuel», «$block_rewrite_bitwise_79$fuel»]
#print axioms actual_and_rewrite_loop

theorem actual_and_rewrite_selected {g : Builder} {z x y : UInt64}
    (n : Nat)
    (valid : «valid_words$fuel» (m:=Option) (n+64) g.inputs g.left g.right #[x] #[y] #[x]=some true)
    (zeroRead : false_wire g.inputs g.left g.right=some z) :
    «rewrite_bitwise$fuel» (m:=Option) (n+66) g.inputs g.left g.right #[x] #[y] 0=
      some ((andRewrite z x y).map (fun v=>#[v])) := by
  simp only [«rewrite_bitwise$fuel»,«$block_rewrite_bitwise_0$fuel»,valid,Bind.bind,Option.bind,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_rewrite_bitwise_2$fuel»,
    «$block_rewrite_bitwise_3$fuel»,zeroRead,«$block_rewrite_bitwise_6$fuel»,
    «$block_rewrite_bitwise_5$fuel»]
  exact actual_and_rewrite_loop z x y g.inputs n
#print axioms actual_and_rewrite_selected

-- The graph model interprets the actual contradiction gate as false,
-- plus real literal polarity. No assumed numeric scalar equality.
theorem show_c_negate_xor (w : UInt64) : c_negate w=w ^^^ 1 := by rfl

#print axioms show_c_negate_xor

theorem and_rewrite_semantics {g : Builder} {valuation : WireTruth}
    {z x y out : UInt64} (valid : GateValuation g valuation)
    (zLegal : z≥2) (yLegal : y≥2) (zFalse : valuation z=false)
    (read : andRewrite z x y=some out) :
    valuation out=(valuation x && valuation y) := by
  unfold andRewrite at read
  by_cases same:x=y
  · simp only [same,ite_true,Option.some.injEq] at read
    subst out
    rw [same]
    cases h:valuation y <;> simp [h]
  · simp only [same,ite_false] at read
    by_cases zero:x=z ∨ y=z
    · simp only [zero,ite_true,Option.some.injEq] at read
      subst out
      rcases zero with l|r
      · simp [l,zFalse]
      · simp [r,zFalse]
    · simp only [zero,ite_false] at read
      by_cases one:x=c_negate z
      · simp only [one,ite_true,Option.some.injEq] at read
        subst out
        rw [one,show_c_negate_xor,valid.polarity z zLegal,zFalse]
        simp
      · simp only [one,ite_false] at read
        by_cases other:y=c_negate z
        · simp only [other,ite_true,Option.some.injEq] at read
          subst out
          rw [other,show_c_negate_xor,valid.polarity z zLegal,zFalse]
          simp
        · simp only [other,ite_false] at read
          by_cases opp:x=c_negate y
          · simp only [opp,ite_true,Option.some.injEq] at read
            subst out
            rw [opp,show_c_negate_xor,valid.polarity y yLegal,zFalse]
            cases h:valuation y <;> simp [h]
          · simp [opp] at read
#print axioms and_rewrite_semantics

-- Real successful AND output can be either a checked explicit AND
-- graph row/idempotence or a source-verified rewrite. The latter
-- matters when actual reach/assumed is a known truth/falsity literal.
inductive AndMeaningRead (g : Builder) (valuation : WireTruth) (x y out : UInt64) : Prop
  | checked (witness : AndRead g x y out)
  | rewritten (z : UInt64) (zLegal : z≥2) (yLegal : y≥2)
      (falseRead : false_wire g.inputs g.left g.right=some z)
      (zFalse : valuation z=false)
      (rewrite : andRewrite z x y=some out)

theorem actual_and_meaning {g : Builder} {valuation : WireTruth}
    {x y out : UInt64} (valid : GateValuation g valuation)
    (read : AndMeaningRead g valuation x y out) :
    valuation out=(valuation x && valuation y) := by
  cases read with
  | checked witness=>exact and_read_meaning valid witness
  | rewritten z zl yl zero zf rewrite=>exact and_rewrite_semantics valid zl yl zf rewrite
#print axioms actual_and_meaning

end Vesper.EqActual
