import NaryMutation12
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private def naryFuel : Nat := 6000
theorem nary_mutation_12_refused : nary_neighbor_read=false := by decide +kernel
#print axioms nary_mutation_12_refused
end Vesper
