import DeclarationData
import DeclarationCuts
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DeclarationReplay
theorem site2_exact : «direct_site$fuel» (m:=Option) 998 decl2=some (some site2) := by rfl
#print axioms site2_exact
theorem selected2_first : «project_metadata$fuel» (m:=Option) 996 decl2.core 0 site2.pm0 site2.pm1=some (some view2_0) := by rfl
#print axioms selected2_first
theorem selected2_second : «project_metadata$fuel» (m:=Option) 994 decl2.core 1 site2.pm1 site2.pm0=some (some view2_1) := by rfl
#print axioms selected2_second
theorem selected2_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl2=some (some selected2) := by
  exact DeclarationCuts.actual_selected_metadata decl2 site2 view2_0 view2_1 992 site2_exact selected2_first selected2_second
#print axioms selected2_exact
end DeclarationReplay
