import Full
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 200000

theorem call_version_exact (v w : Val) :
    update_same_version v.kind v.width v.at w.kind w.width w.at = true ↔ v = w := by
  cases v
  cases w
  simp [update_same_version]
  split <;> simp_all
  split <;> simp_all
#print axioms call_version_exact

theorem stale_call_rejected (fuel : Nat) (i bound : UInt64) (loans : Array ContractLoan)
    (writes : Bool) (steps : Array Step) (slot first : UInt64) (current saved : Val)
    (a : Ast) (args : Array ArgNode) (fr : Frame) (moved : Array Bool)
    (old : Array Local) (p : Prover)
    (h : saved ≠ current) :
    «$block_call_places_34$fuel» (m := Option) (fuel+2) i bound loans writes steps slot current first a args fr moved old p saved = some (false,p) := by
  have hversion : update_same_version saved.kind saved.width saved.at current.kind current.width current.at = false := by
    cases he : update_same_version saved.kind saved.width saved.at current.kind current.width current.at
    · rfl
    · exact False.elim (h ((call_version_exact saved current).mp he))
  simp [«$block_call_places_34$fuel», hversion]
#print axioms stale_call_rejected

theorem accepted_call_snapshot (fuel : Nat) (i bound : UInt64) (loans : Array ContractLoan)
    (writes : Bool) (steps : Array Step) (slot first : UInt64) (current saved : Val)
    (a : Ast) (args : Array ArgNode) (fr : Frame) (moved : Array Bool)
    (old : Array Local) (p after : Prover)
    (h : «$block_call_places_34$fuel» (m := Option) (fuel+2) i bound loans writes steps slot current first a args fr moved old p saved = some (true,after)) :
    saved = current := by
  classical
  by_cases hn : saved = current
  · exact hn
  · rw [stale_call_rejected fuel i bound loans writes steps slot first current saved a args fr moved old p hn] at h
    cases h
#print axioms accepted_call_snapshot
end Vesper
