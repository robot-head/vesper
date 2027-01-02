import EqActualAndRewrite
import EqAnd
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 20000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

-- Exact actual normal-emitted singleton certificate AND path.
-- The accepted checked gate comes from the source's real scan,
-- not a model AND substituted for the emitted checker.
theorem actual_onebit_checked_and {g : Builder} {x y w : UInt64}
    (n : Nat)
    (valid : «valid_words$fuel» (m:=Option) (n+14) g.inputs g.left g.right #[x] #[y] #[w]=some true)
    (gateRead : «and_gate$fuel» (m:=Option) (n+9) g.inputs g.left g.right x y=some w)
    (known : w≠0) :
    «check_bitwise$fuel» (m:=Option) (n+22) g.inputs g.left g.right #[x] #[y] #[w] 0=some true := by
  simp [«check_bitwise$fuel»,valid,«$block_check_bitwise_15$fuel»,«$block_check_bitwise_16$fuel»,
    «$block_check_bitwise_18$fuel»,«$block_check_bitwise_20$fuel»,«$block_check_bitwise_25$fuel»,
    «$block_check_bitwise_26$fuel»,«$block_check_bitwise_28$fuel»,«$block_check_bitwise_29$fuel»,
    «$block_check_bitwise_31$fuel»,gateRead,known,«at»,«$block_at_0»,«Option::unwrap_or»]
#print axioms actual_onebit_checked_and

theorem actual_build_word_rewrite {g : Builder} {x y w : UInt64}
    (n : Nat)
    (read : «rewrite_bitwise$fuel» (m:=Option) (n+1) g.inputs g.left g.right #[x] #[y] 0=some (some #[w])) :
    «build_word$fuel» (m:=Option) (n+5) g #[x] #[y] Operator.WordAnd=some (some #[w],g) := by
  simp [«build_word$fuel»,read]
#print axioms actual_build_word_rewrite

theorem actual_build_word_checked {g q : Builder} {x y w : UInt64}
    (n : Nat)
    (miss : «rewrite_bitwise$fuel» (m:=Option) (n+6) g.inputs g.left g.right #[x] #[y] 0=some Option.none)
    (built : «bitwise$fuel» (m:=Option) (n+4) g #[x] #[y] 0=some (some #[w],q))
    (checked : «check_bitwise$fuel» (m:=Option) (n+2) q.inputs q.left q.right #[x] #[y] #[w] 0=some true) :
    «build_word$fuel» (m:=Option) (n+10) g #[x] #[y] Operator.WordAnd=some (some #[w],q) := by
  simp [«build_word$fuel»,miss,built,checked]
#print axioms actual_build_word_checked

theorem actual_conjunction_word {g q : Builder} {x y w : UInt64}
    (n : Nat)
    (read : «build_word$fuel» (m:=Option) (n+4) g #[x] #[y] Operator.WordAnd=some (some #[w],q)) :
    «conjunction$fuel» (m:=Option) (n+7) g x y=some (some w,q) := by
  simp [«conjunction$fuel»,«combine$fuel»,unit_clause,«$block_unit_clause_0»,read]
#print axioms actual_conjunction_word

-- A genuine source conjunction can return a shortcut witness from
-- the unchanged graph or a checked explicit gate row in the
-- updated graph. These witnesses are actual original calls, while
-- legal final gate valuation and row-prefix preservation are
-- independent semantic/source premises.
inductive ActualConjunction (g : Builder) (x y : UInt64) : UInt64→Builder→Nat→Prop
  | rewrite {z w : UInt64} {n : Nat}
      (valid : «valid_words$fuel» (m:=Option) (n+64) g.inputs g.left g.right #[x] #[y] #[x]=some true)
      (zeroRead : false_wire g.inputs g.left g.right=some z)
      (read : andRewrite z x y=some w) :
      ActualConjunction g x y w g (n+73)
  | fallback {q : Builder} {w : UInt64} {n : Nat}
      (miss : «rewrite_bitwise$fuel» (m:=Option) (n+10) g.inputs g.left g.right #[x] #[y] 0=some Option.none)
      (built : «bitwise$fuel» (m:=Option) (n+8) g #[x] #[y] 0=some (some #[w],q))
      (accepted : «check_bitwise$fuel» (m:=Option) (n+6) q.inputs q.left q.right #[x] #[y] #[w] 0=some true)
      (read : AndRead q x y w) :
      ActualConjunction g x y w q (n+17)

theorem actual_conjunction_replay {g q : Builder} {x y w : UInt64} {fuel : Nat}
    (trace : ActualConjunction g x y w q fuel) :
    «conjunction$fuel» (m:=Option) fuel g x y=some (some w,q) := by
  cases trace with
  | @rewrite z w n valid zeroRead read =>
    have r:=actual_and_rewrite_selected n valid zeroRead
    rw [read] at r
    have b:=actual_build_word_rewrite (n+65) (by simpa using r)
    exact actual_conjunction_word (n+66) b
  | @fallback q w n miss built accepted read =>
    have b:=actual_build_word_checked (n+4) miss built accepted
    exact actual_conjunction_word (n+10) b
#print axioms actual_conjunction_replay

end Vesper.EqActual
