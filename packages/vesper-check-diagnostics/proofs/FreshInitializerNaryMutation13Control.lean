import NaryMutation13
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def naryFuel : Nat := 6000
theorem nary_mutation_13_refused : «nary_source_case$fuel» (m:=Option) naryFuel 3 16=some false := by decide +kernel
#print axioms nary_mutation_13_refused
end Vesper
