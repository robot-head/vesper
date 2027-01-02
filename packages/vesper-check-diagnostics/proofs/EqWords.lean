import EqDiff
import EqWordMeaning
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem actual_words_equal_low {g q : Builder} {a b : Array UInt64} {out : Option UInt64}
    (n : Nat) (width : a.size.toUInt64≤64)
    (predRead : «predicate$fuel» (m:=Option) n g a b false=some (out,q)) :
    «words_equal$fuel» (m:=Option) (n+3) g a b=some (out,q) := by
  simp [«words_equal$fuel»,width,predRead]
#print axioms actual_words_equal_low

theorem actual_words_equal_high {g g1 g2 g3 : Builder} {a b la lb ha hb : Array UInt64}
    {low high : UInt64} {out : Option UInt64} (n : Nat) (width : ¬a.size.toUInt64≤64)
    (laRead : «low_limb$fuel» (m:=Option) (n+4) a=some la)
    (lbRead : «low_limb$fuel» (m:=Option) (n+4) b=some lb)
    (haRead : «high_limb$fuel» (m:=Option) (n+4) a=some ha)
    (hbRead : «high_limb$fuel» (m:=Option) (n+4) b=some hb)
    (lowRead : «predicate$fuel» (m:=Option) (n+4) g la lb false=some (some low,g1))
    (highRead : «predicate$fuel» (m:=Option) (n+2) g1 ha hb false=some (some high,g2))
    (combined : «conjunction$fuel» (m:=Option) n g2 low high=some (out,g3)) :
    «words_equal$fuel» (m:=Option) (n+8) g a b=some (out,g3) := by
  simp [«words_equal$fuel»,width,laRead,lbRead,haRead,hbRead,lowRead,highRead,combined]
#print axioms actual_words_equal_high

theorem actual_both_source {ctx : Context} {g : Builder} {a b : UInt64} {out : Option UInt64}
    (n : Nat) (combined : «conjunction$fuel» (m:=Option) n ctx.g a b=some (out,g)) :
    «both$fuel» (m:=Option) (n+1) ctx a b=some (out,{ctx with g:=g}) := by
  simp [«both$fuel»,combined]
#print axioms actual_both_source

theorem actual_holds_source {ctx : Context} {t : Term} {g : Builder} {bit : UInt64} {out : Option UInt64}
    (n : Nat) (kind : t.kind=0) (bitRead : t.bits[0]?=some bit)
    (combined : «conjunction$fuel» (m:=Option) n ctx.g t.defined bit=some (out,g)) :
    «holds$fuel» (m:=Option) (n+7) ctx t=some (out,{ctx with g:=g}) := by
  simp [«holds$fuel»,kind,bitRead,actual_both_source n combined]
#print axioms actual_holds_source

theorem actual_holds_wrong_kind (ctx : Context) (t : Term) (n : Nat) (kind : t.kind≠0) :
    «holds$fuel» (m:=Option) (n+3) ctx t=some (Option.none,ctx) := by
  simp [«holds$fuel»,kind]
#print axioms actual_holds_wrong_kind


theorem actual_binary_eq_defined {ctx ctx1 : Context} {g : Builder} {a b : Term} {defined wire : UInt64}
    (signed : Bool) (n : Nat)
    (bothRead : «both$fuel» (m:=Option) (n+7) ctx a.defined b.defined=some (some defined,ctx1))
    (wordsRead : «words_equal$fuel» (m:=Option) (n+4) ctx1.g a.bits b.bits=some (some wire,g)) :
    «$block_binary_26$fuel» (m:=Option) (n+8) signed a b ctx Op.TermEq=
      some (some (from_literal {ctx with g:=g} wire defined),{ctx with g:=g}) := by
  simp [bothRead,wordsRead]
#print axioms actual_binary_eq_defined

end Vesper.EqActual
