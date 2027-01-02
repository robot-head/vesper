import ObservedOrdinaryMetadata22
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
theorem observed_option22_query :
    «option_payload$fuel» (m:=Option) 128 sourceAst22 (normalizedTy sourceAst22 1)=some 0 := rfl
theorem observed_option22_not_ordinary : ¬OrdinaryDomain sourceAst22 1 0 := by
  intro h
  cases h with
  | unsigned metadata hs =>
    have he:=metadata.1 128 0 observed_option22_query
    contradiction
  | product metadata hl hk sub =>
    have he:=metadata.1 128 0 observed_option22_query
    contradiction
theorem observed_bool22_not_ordinary : ¬OrdinaryDomain sourceAst22 2 0 := by
  intro h
  have hs : (type_shape sourceAst22 (normalizedTy sourceAst22 2)).kind=0 := rfl
  cases h with
  | unsigned metadata hu =>
    rw [hu] at hs
    simp [shape] at hs
  | product metadata hl hk sub =>
    rw [hk] at hs
    contradiction
theorem observed_signed22_not_ordinary : ¬OrdinaryDomain sourceAst22 3 0 := by
  intro h
  have hs : (type_shape sourceAst22 (normalizedTy sourceAst22 3)).kind=2 := rfl
  cases h with
  | unsigned metadata hu =>
    rw [hu] at hs
    simp [shape] at hs
  | product metadata hl hk sub =>
    rw [hk] at hs
    contradiction
end Vesper
#print axioms Vesper.observed_option22_query
#print axioms Vesper.observed_option22_not_ordinary
#print axioms Vesper.observed_bool22_not_ordinary
#print axioms Vesper.observed_signed22_not_ordinary
