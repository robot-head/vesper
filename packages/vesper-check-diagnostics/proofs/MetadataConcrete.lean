import MetadataData
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MetadataReplay
theorem case0_0 : «project_metadata$fuel» (m:=Option) 400 ast0 0 pm0_0 pm0_1 = some (some view0_0) := by rfl
#print axioms case0_0
theorem case0_1 : «project_metadata$fuel» (m:=Option) 400 ast0 1 pm0_1 pm0_0 = some (some view0_1) := by rfl
#print axioms case0_1
theorem case1_0 : «project_metadata$fuel» (m:=Option) 400 ast1 0 pm1_0 pm1_1 = some (some view1_0) := by rfl
#print axioms case1_0
theorem case1_1 : «project_metadata$fuel» (m:=Option) 400 ast1 1 pm1_1 pm1_0 = some (some view1_1) := by rfl
#print axioms case1_1
theorem case2_0 : «project_metadata$fuel» (m:=Option) 400 ast2 0 pm2_0 pm2_1 = some (some view2_0) := by rfl
#print axioms case2_0
theorem case2_1 : «project_metadata$fuel» (m:=Option) 400 ast2 1 pm2_1 pm2_0 = some (some view2_1) := by rfl
#print axioms case2_1
theorem case3_0 : «project_metadata$fuel» (m:=Option) 400 ast3 0 pm3_0 pm3_1 = some (some view3_0) := by rfl
#print axioms case3_0
theorem case3_1 : «project_metadata$fuel» (m:=Option) 400 ast3 1 pm3_1 pm3_0 = some (some view3_1) := by rfl
#print axioms case3_1
end MetadataReplay
