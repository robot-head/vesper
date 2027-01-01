import NaryReplay
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def naryFuel : Nat := 6000
theorem nary_control_0 : «nary_source_case$fuel» (m:=Option) naryFuel 0 4096=some true := by decide +kernel
#print axioms nary_control_0
theorem nary_control_1 : «nary_source_case$fuel» (m:=Option) naryFuel 1 4096=some true := by decide +kernel
#print axioms nary_control_1
theorem nary_control_2 : «nary_source_case$fuel» (m:=Option) naryFuel 2 4096=some true := by decide +kernel
#print axioms nary_control_2
theorem nary_control_3 : «nary_source_case$fuel» (m:=Option) naryFuel 3 4096=some true := by decide +kernel
#print axioms nary_control_3
theorem nary_control_4 : «nary_source_case$fuel» (m:=Option) naryFuel 7 4096=some true := by decide +kernel
#print axioms nary_control_4
theorem nary_control_5 : «nary_source_case$fuel» (m:=Option) naryFuel 16 4096=some true := by decide +kernel
#print axioms nary_control_5
theorem nary_control_6 : «nary_source_case$fuel» (m:=Option) naryFuel 3 16=some true := by decide +kernel
#print axioms nary_control_6
theorem nary_neighbor_control : nary_neighbor_read=true := by decide +kernel
#print axioms nary_neighbor_control
end Vesper
