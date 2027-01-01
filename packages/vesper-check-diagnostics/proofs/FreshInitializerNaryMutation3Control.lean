import NaryMutation3
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def naryFuel : Nat := 6000
theorem nary_mutation_3_refused : «nary_source_case$fuel» (m:=Option) naryFuel 0 4096=some false := by decide +kernel
#print axioms nary_mutation_3_refused
end Vesper
