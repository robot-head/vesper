import DeclarationData
import DeclarationCuts
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DeclarationReplay
theorem site0_exact : «direct_site$fuel» (m:=Option) 998 decl0=some (some site0) := by rfl
#print axioms site0_exact
theorem selected0_first : «project_metadata$fuel» (m:=Option) 996 decl0.core 0 site0.pm0 site0.pm1=some (some view0_0) := by rfl
#print axioms selected0_first
theorem selected0_second : «project_metadata$fuel» (m:=Option) 994 decl0.core 1 site0.pm1 site0.pm0=some (some view0_1) := by rfl
#print axioms selected0_second
theorem selected0_exact : «direct_post_metadata$fuel» (m:=Option) 1000 decl0=some (some selected0) := by
  exact DeclarationCuts.actual_selected_metadata decl0 site0 view0_0 view0_1 992 site0_exact selected0_first selected0_second
#print axioms selected0_exact
end DeclarationReplay
