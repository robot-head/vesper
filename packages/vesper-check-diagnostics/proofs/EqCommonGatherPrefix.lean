import EqTerm
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

-- The actual emitted term reader is linked to one final physical wire
-- arena. Preserve exact UInt64 visit order, and don't infer valuations
-- from descriptor IDs. A source-level arena kept can later transport
-- old-entry terms to the final caller pool.
def visit (i : UInt64) (n : Nat) : List UInt64 :=
  match n with
  | 0=>[]
  | k+1=>i::visit (i+1) k

def arenaRead (p : Prover) (v : Val) (i : UInt64) : Option UInt64 :=
  p.wires[(v.at+i).toNat]?

def collect (p : Prover) (v : Val) (indices : List UInt64) : Option (List UInt64) :=
  match indices with
  | []=>some []
  | i::tail=>do
    let w ← arenaRead p v i
    let ws ← collect p v tail
    pure (w::ws)

theorem actual_gather_collect (p : Prover) (v : Val) (i : UInt64) (k : Nat)
    (acc : Array UInt64) :
    gather p v i k acc=(collect p v (visit i k)).map (fun ws=>acc++ws.toArray) := by
  induction k generalizing acc i with
  | zero => simp [gather,collect,visit]
  | succ k ih =>
    simp only [gather,visit,collect,arenaRead]
    cases h:p.wires[(v.at+i).toNat]? with
    | none => simp
    | some w =>
      simp only [ih]
      cases collect p v (visit (i+1) k) with
      | none => rfl
      | some ws =>
        simp only [Option.map_some]
        congr 1
        apply Array.toList_inj.mp
        simp [Array.toList_append]
#print axioms actual_gather_collect

-- No wrap premise on offset addition is necessary for this transport:
-- the actual source index arithmetic is shared on both ends.
def WirePrefix (p q : Prover) : Prop :=
  ∀ (k : Nat) (w : UInt64), p.wires[k]?=some w→q.wires[k]?=some w

theorem collect_prefix {p q : Prover} {v : Val} {is : List UInt64}
    {ws : List UInt64} (kept : WirePrefix p q)
    (read : collect p v is=some ws) : collect q v is=some ws := by
  induction is generalizing ws with
  | nil => simpa [collect] using read
  | cons i tail ih =>
    unfold collect at read ⊢
    cases h:arenaRead p v i with
    | none => simp [h] at read
    | some w =>
      have qRead:arenaRead q v i=some w:=kept _ _ h
      rw [h] at read
      rw [qRead]
      cases t:collect p v tail with
      | none => simp [t] at read
      | some rest =>
        have qTail:=ih t
        simpa [qTail,t] using read
#print axioms collect_prefix

theorem actual_gather_prefix {p q : Prover} {v : Val} {i : UInt64}
    {k : Nat} {acc out : Array UInt64} (kept : WirePrefix p q)
    (read : gather p v i k acc=some out) : gather q v i k acc=some out := by
  rw [actual_gather_collect] at read ⊢
  cases h:collect p v (visit i k) with
  | none => simp [h] at read
  | some ws =>
    rw [collect_prefix kept h]
    simpa [h] using read
#print axioms actual_gather_prefix

end Vesper.EqActual
