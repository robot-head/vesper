import DeclarationC10Data
import DeclarationCuts
open Vesper DeclarationC10Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DeclarationC10Replay
theorem site14_exact : «direct_site$fuel» (m:=Option) 998 decl14=some (some site14) := by rfl
#print axioms site14_exact
theorem selected14_first : «project_metadata$fuel» (m:=Option) 996 decl14.core 0 site14.pm0 site14.pm1=some (some view14_0) := by rfl
#print axioms selected14_first
theorem selected14_second : «project_metadata$fuel» (m:=Option) 994 decl14.core 1 site14.pm1 site14.pm0=some (some view14_1) := by rfl
#print axioms selected14_second
theorem selected14_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl14=some (some selected14) := by
  exact DeclarationCuts.actual_selected_metadata decl14 site14 view14_0 view14_1 992 site14_exact selected14_first selected14_second
#print axioms selected14_exact
theorem unit14_exact :
    let t:=type_at decl14.core selected14.site.target.f.result
    selected14.site.target.f.result=12 ∧ t=⟨2,0,0,0,0⟩ ∧ list_len decl14.core t.a=0 ∧
      unit_type decl14.core selected14.site.target.f.result=true ∧ unit_type decl14.core selected14.site.pm0.ty=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms unit14_exact
end DeclarationC10Replay
