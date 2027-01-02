import WritebackInverseFieldsInvariant
namespace Vesper
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

-- Make Option divergence and constructors explicit at a type-generic
-- boundary. This avoids elaborator reduction of any callback or source
-- state merely to infer the type of an impossible branch.
theorem option_none_some_false {α : Type} {a : α} (h : (Option.none : Option α)=some a) : False := by
  cases h
#print axioms option_none_some_false

theorem writeback_diverge_none :
    (VesperDiverge.diverge : Option (Val×Prover×Frame))=Option.none := rfl
#print axioms writeback_diverge_none

theorem writeback_pure_some (v : Val) (p : Prover) (fr : Frame) :
    (pure (v,p,fr) : Option (Val×Prover×Frame))=some (v,p,fr) := rfl
#print axioms writeback_pure_some

end Vesper
