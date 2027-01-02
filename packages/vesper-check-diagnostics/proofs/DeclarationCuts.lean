import Declaration
open Vesper
namespace DeclarationCuts
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem actual_selected_metadata
    (a : DeclAst) (site : DirectSite) (v0 v1 : MetadataViews) (n : Nat)
    (siteRead : «direct_site$fuel» (m:=Option) (n+6) a=some (some site))
    (first : «project_metadata$fuel» (m:=Option) (n+4) a.core 0 site.pm0 site.pm1=some (some v0))
    (second : «project_metadata$fuel» (m:=Option) (n+2) a.core 1 site.pm1 site.pm0=some (some v1)) :
    «direct_post_metadata$fuel» (m:=Option) (n+8) a=some (some ⟨site,v0,v1⟩) := by
  simp only [«direct_post_metadata$fuel»,«$block_direct_post_metadata_0$fuel»,siteRead,Bind.bind,Option.bind,
    «$block_direct_post_metadata_2$fuel»,«$block_direct_post_metadata_1$fuel»,first,
    «$block_direct_post_metadata_6$fuel»,«$block_direct_post_metadata_5$fuel»,second,
    «$block_direct_post_metadata_10$fuel»,«$block_direct_post_metadata_9$fuel»]
  rfl
#print axioms actual_selected_metadata
end DeclarationCuts
