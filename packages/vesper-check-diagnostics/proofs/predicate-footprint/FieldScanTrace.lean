import FieldScanCuts
namespace Vesper
set_option maxRecDepth 32000

-- This finite schedule records exact original cutpoints and read-only query
-- outcomes. The remaining terminal block is evaluated, not posited equal to a
-- guessed field classification. In particular the optional query fuel is
-- the same residual fuel the generated source actually supplies.
inductive FieldScanTrace (a : Ast) (label : UInt32) (bound : UInt64) :
    Nat → UInt64 → UInt64 → UInt64 → UInt32 → Nat → UInt64 → UInt64 → UInt32 → Prop
| done {fuel i c r d} : ¬ i < bound →
    FieldScanTrace a label bound (fuel+1) i c r d fuel c r d
| missing {fuel i c r d tail fc fr fd} :
    i < bound → «FieldRows::at» a.fields i=Option.none →
    FieldScanTrace a label bound fuel (i+1) c r d tail fc fr fd →
    FieldScanTrace a label bound (fuel+5) i c r d tail fc fr fd
| other {fuel i c r d tail fc fr fd} (f : FieldNode) :
    i < bound → «FieldRows::at» a.fields i=some f → f.name≠label →
    FieldScanTrace a label bound fuel (i+1) c r d tail fc fr fd →
    FieldScanTrace a label bound (fuel+7) i c r d tail fc fr fd
| refined {fuel i c r d tail fc fr fd} (f : FieldNode) :
    i < bound → «FieldRows::at» a.fields i=some f → f.name=label → refined_type a f.ty=true →
    FieldScanTrace a label bound fuel (i+1) (c+1) (r+1) f.ty tail fc fr fd →
    FieldScanTrace a label bound (fuel+11) i c r d tail fc fr fd
| option {fuel i c r d tail fc fr fd} (f : FieldNode) (result : Bool) :
    i < bound → «FieldRows::at» a.fields i=some f → f.name=label → refined_type a f.ty=false →
    «refined_option$fuel» (m:=Option) (fuel+6) a f.ty=some result →
    FieldScanTrace a label bound fuel (i+1) (c+1) (if result then r+1 else r) f.ty tail fc fr fd →
    FieldScanTrace a label bound (fuel+11) i c r d tail fc fr fd

theorem field_scan_trace {a label bound fuel i c r d tail fc fr fd}
    (trace : FieldScanTrace a label bound fuel i c r d tail fc fr fd) :
    «$block_field_decl_1$fuel» (m:=Option) fuel i bound c r d a label =
      «$block_field_decl_3$fuel» (m:=Option) tail fc fr fd a := by
  induction trace with
  | done hi => exact field_scan_terminal_dispatch _ _ _ _ _ _ _ _ hi
  | missing hi hr next ih => rw [field_scan_missing _ _ _ _ _ _ _ _ hi hr, ih]
  | other f hi hr hn next ih => rw [field_scan_other_name _ _ _ _ _ _ _ _ f hi hr hn, ih]
  | refined f hi hr hn ht next ih => rw [field_scan_refined_name _ _ _ _ _ _ _ _ f hi hr hn ht, ih]
  | option f result hi hr hn ht ho next ih =>
      rw [field_scan_option_name _ _ _ _ _ _ _ _ f hi hr hn ht result ho, ih]

end Vesper
#print axioms Vesper.field_scan_trace
