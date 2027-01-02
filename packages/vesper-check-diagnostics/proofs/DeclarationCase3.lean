import DeclarationData
import DeclarationCuts
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DeclarationReplay
theorem site3_exact : «direct_site$fuel» (m:=Option) 998 decl3=some (some site3) := by rfl
#print axioms site3_exact
theorem selected3_first : «project_metadata$fuel» (m:=Option) 996 decl3.core 0 site3.pm0 site3.pm1=some (some view3_0) := by rfl
#print axioms selected3_first
theorem selected3_second : «project_metadata$fuel» (m:=Option) 994 decl3.core 1 site3.pm1 site3.pm0=some (some view3_1) := by rfl
#print axioms selected3_second
theorem selected3_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl3=some (some selected3) := by
  exact DeclarationCuts.actual_selected_metadata decl3 site3 view3_0 view3_1 992 site3_exact selected3_first selected3_second
#print axioms selected3_exact
end DeclarationReplay
