import FieldScanTrace
namespace Vesper
set_option maxRecDepth 32000

def emittedFieldClass (c r : UInt64) (declared : UInt32) : FieldDecl :=
  if r=0 then .FieldPlain else if c=1 then .FieldDeclared declared else .FieldAmbiguous

-- Actual terminal path 3→17 or 3→18→19→21/22→23, with enough
-- fuel for the longest branch. Zero refinements are checked first.
theorem field_scan_terminal (fuel : Nat) (c r : UInt64) (declared : UInt32) (a : Ast) :
    «$block_field_decl_3$fuel» (m:=Option) (fuel+5) c r declared a =
      some (emittedFieldClass c r declared) := by
  rw [«$block_field_decl_3$fuel»]
  by_cases hz : r=0
  · simp only [hz,beq_self_eq_true,ite_true,emittedFieldClass]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr hz,Bool.false_eq_true,ite_false,emittedFieldClass,hz]
    rw [«$block_field_decl_18$fuel»,«$block_field_decl_19$fuel»]
    by_cases hc : c=1
    · simp only [hc,beq_self_eq_true,ite_true]
      rfl
    · simp only [beq_eq_false_iff_ne.mpr hc,Bool.false_eq_true,ite_false,hc]
      rfl

theorem field_scan_entry (fuel : Nat) (a : Ast) (label : UInt32) :
    «field_decl$fuel» (m:=Option) (fuel+2) a label =
      «$block_field_decl_1$fuel» (m:=Option) fuel 0 («FieldRows::len» a.fields) 0 0 «none» a label := rfl

theorem field_decl_admitted_trace (fuel tail : Nat) (a : Ast) (label : UInt32)
    (fc fr : UInt64) (fd : UInt32)
    (trace : FieldScanTrace a label («FieldRows::len» a.fields) fuel 0 0 0 «none» (tail+5) fc fr fd) :
    «field_decl$fuel» (m:=Option) (fuel+2) a label = some (emittedFieldClass fc fr fd) := by
  rw [field_scan_entry,field_scan_trace trace,field_scan_terminal]

end Vesper
#print axioms Vesper.field_scan_terminal
#print axioms Vesper.field_scan_entry
#print axioms Vesper.field_decl_admitted_trace
