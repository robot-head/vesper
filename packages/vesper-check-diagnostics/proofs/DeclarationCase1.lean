import DeclarationData
import DeclarationCuts
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DeclarationReplay
theorem site1_exact : «direct_site$fuel» (m:=Option) 998 decl1=some (some site1) := by rfl
#print axioms site1_exact
theorem selected1_first : «project_metadata$fuel» (m:=Option) 996 decl1.core 0 site1.pm0 site1.pm1=some (some view1_0) := by rfl
#print axioms selected1_first
theorem selected1_second : «project_metadata$fuel» (m:=Option) 994 decl1.core 1 site1.pm1 site1.pm0=some (some view1_1) := by rfl
#print axioms selected1_second
theorem selected1_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl1=some (some selected1) := by
  exact DeclarationCuts.actual_selected_metadata decl1 site1 view1_0 view1_1 992 site1_exact selected1_first selected1_second
#print axioms selected1_exact
end DeclarationReplay
