import CalleeBlockCuts
namespace Vesper.CalleeActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- The actual inferred let after its evaluated value: fit is the real
-- nonliteral identity, concrete is its real scalar traversal, and
-- the actual inferred PRED_NONE branch skips all solver callbacks.
-- This is an exact original path through emitted blocks120..157.
theorem actual_inferred_let_tail {c n i pat stmt value fr p q}
    (nonliteral : value.kind≠3)
    (concreteRead : «concrete$fuel» (m:=Option) (n+22) p value=some true)
    (disownRead : «disown$fuel» (m:=Option) (n+2) p pat.a=some ((),q)) :
    «$block_block_value_120$fuel» (m:=Option) (n+24) i c.bound pat true c.saved unknown_shape
      stmt value c.a c.depth c.e c.entry fr p c.want=
      loop c n (i+1) {fr with locals:=fr.locals.push ⟨pat.a,value⟩}
        {p with owned:=q.owned.push ⟨pat.a,fr.locals.size.toUInt64⟩} := by
  simp only [«$block_block_value_120$fuel»,fit_scalar_identity (n+20) p value unknown_shape nonliteral]
  change «$block_block_value_121$fuel» (m:=Option) (n+23) i c.bound pat true c.saved unknown_shape
      stmt value c.a c.depth c.e c.entry fr p c.want=_
  simp only [«$block_block_value_121$fuel»,concreteRead]
  change «$block_block_value_123$fuel» (m:=Option) (n+22) i c.bound pat true c.saved unknown_shape
      stmt value c.a c.depth c.e c.entry fr p c.want=_
  simp only [«$block_block_value_123$fuel»,«$block_block_value_126$fuel»,«$block_block_value_127$fuel»,
    «$block_block_value_124$fuel»,«$block_block_value_129$fuel»,«$block_block_value_130$fuel»,
    «$block_block_value_132$fuel»,«$block_block_value_134$fuel»,«$block_block_value_136$fuel»,
    «$block_block_value_139$fuel»,«$block_block_value_140$fuel»,«$block_block_value_137$fuel»,
    «$block_block_value_142$fuel»,«$block_block_value_143$fuel»,«$block_block_value_146$fuel»,
    «$block_block_value_147$fuel»,«$block_block_value_153$fuel»,«$block_block_value_154$fuel»,
    «$block_block_value_156$fuel»,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
    beq_iff_eq,show (0:UInt64)≠2 by decide,show (0:UInt64)≠1 by decide]
  exact actual_let_append disownRead
#print axioms actual_inferred_let_tail

-- Actual source PAT_BIND/inferred type recognition, not fabricated
-- binding values. Evaluate actual expression at its true fuel first.
theorem actual_inferred_let_statement {c n i stmt pat fr p value q out disowned}
    (letStmt : stmt.kind=1) (patRead : pat_at c.a stmt.pat=pat) (bind : pat.kind=2)
    (inferred : (type_at c.a stmt.ty).kind=5)
    (evaluated : «evaluate$fuel» (m:=Option) (n+27) c.a p fr c.entry stmt.value unknown_shape c.depth=
      some (value,q,out))
    (accepted : q.declined=false) (nonliteral : value.kind≠3)
    (concreteRead : «concrete$fuel» (m:=Option) (n+22) q value=some true)
    (disownRead : «disown$fuel» (m:=Option) (n+2) q pat.a=some ((),disowned)) :
    dispatch c (n+51) i stmt fr p=
      loop c n (i+1) {out with locals:=out.locals.push ⟨pat.a,value⟩}
        {q with owned:=disowned.owned.push ⟨pat.a,out.locals.size.toUInt64⟩} := by
  simp only [dispatch,«$block_block_value_38$fuel»,letStmt,bne_iff_ne,not_true,ite_false,
    «$block_block_value_52$fuel»,«$block_block_value_53$fuel»,patRead,bind,beq_iff_eq,
    show (2:UInt8)≠4 by decide,«$block_block_value_60$fuel»,«$block_block_value_61$fuel»,
    show (2:UInt8)≠1 by decide,«$block_block_value_68$fuel»,«$block_block_value_69$fuel»,
    «$block_block_value_71$fuel»,«$block_block_value_72$fuel»,«$block_block_value_79$fuel»,
    «$block_block_value_80$fuel»,inferred,«$block_block_value_83$fuel»,«$block_block_value_84$fuel»,
    «$block_block_value_86$fuel»,«$block_block_value_87$fuel»,«$block_block_value_99$fuel»,
    «$block_block_value_101$fuel»,«$block_block_value_103$fuel»,«$block_block_value_104$fuel»,
    «$block_block_value_106$fuel»,«$block_block_value_107$fuel»,«$block_block_value_110$fuel»,
    «$block_block_value_111$fuel»,«$block_block_value_113$fuel»,Bool.not_true,Bool.false_eq_true,
    not_false_eq_true,ite_true,ite_false,evaluated]
  change «$block_block_value_114$fuel» (m:=Option) (n+27) i c.bound pat true c.saved unknown_shape stmt
      c.a c.depth c.e c.entry out q c.want value=_
  simp only [«$block_block_value_114$fuel»,accepted,Bool.false_eq_true,ite_false,«$block_block_value_116$fuel»,
    «$block_block_value_117$fuel»]
  change «$block_block_value_120$fuel» (m:=Option) (n+24) i c.bound pat true c.saved unknown_shape
      stmt value c.a c.depth c.e c.entry out q c.want=_
  simpa only [accepted] using (actual_inferred_let_tail (c:=c) (i:=i) (fr:=out) (stmt:=stmt) nonliteral concreteRead disownRead)
#print axioms actual_inferred_let_statement

-- In a fresh actual callee entry, verify_pass initializes the OwnedLocal
-- table empty. Actual name evaluation and scalar fit do not change it.
-- This specializes the source disown/append to that real entry path.
theorem actual_fresh_let_name {c n i stmt pat fr p value q out}
    (letStmt : stmt.kind=1) (patRead : pat_at c.a stmt.pat=pat) (bind : pat.kind=2)
    (inferred : (type_at c.a stmt.ty).kind=5)
    (evaluated : «evaluate$fuel» (m:=Option) (n+29) c.a p fr c.entry stmt.value unknown_shape c.depth=
      some (value,q,out))
    (accepted : q.declined=false) (nonliteral : value.kind≠3)
    (concreteRead : «concrete$fuel» (m:=Option) (n+24) q value=some true)
    (freshOwned : q.owned=#[]) :
    dispatch c (n+53) i stmt fr p=
      loop c (n+2) (i+1) {out with locals:=out.locals.push ⟨pat.a,value⟩}
        {q with owned:=#[⟨pat.a,out.locals.size.toUInt64⟩]} := by
  have disown:=actual_empty_disown (n:=n) (name:=pat.a) freshOwned
  have h:=actual_inferred_let_statement (n:=n+2) (c:=c) (i:=i) letStmt patRead bind inferred evaluated accepted nonliteral concreteRead disown
  simpa [freshOwned] using h
#print axioms actual_fresh_let_name
end Vesper.CalleeActual
