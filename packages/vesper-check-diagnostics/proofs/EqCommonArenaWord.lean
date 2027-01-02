import EqCommonGatherPrefix
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

theorem visit_length (i : UInt64) (k : Nat) : (visit i k).length=k := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=> simp [visit,ih,Nat.add_comm]
#print axioms visit_length

-- Real source UInt64 loop advances by one. No index wrap under this
-- finite interval (source scalar width at most 128).
theorem visit_read {i : UInt64} {k j : Nat}
    (h : j<k) (bound : i.toNat+k<2^64) :
    (visit i k)[j]?=some ((i.toNat+j).toUInt64) := by
  induction k generalizing i j with
  | zero=>omega
  | succ k ih =>
    cases j with
    | zero =>
      simp [visit,show i.toNat.toUInt64=i by simp]
    | succ j =>
      have step : (i+1).toNat=i.toNat+1:=by
        rw [UInt64.toNat_add]
        change (i.toNat+1)%2^64=i.toNat+1
        exact Nat.mod_eq_of_lt (by omega)
      have smaller : j<k:=by omega
      have next : (i+1).toNat+k<2^64:=by rw [step]; omega
      have recur:=ih (i:=i+1) (j:=j) smaller next
      simp only [visit,List.getElem?_cons_succ]
      rw [recur,step]
      congr 2
      omega
#print axioms visit_read

theorem collect_length {p : Prover} {v : Val} {indices : List UInt64} {ws : List UInt64}
    (h : collect p v indices=some ws) : ws.length=indices.length := by
  induction indices generalizing ws with
  | nil=>simp [collect] at h; subst ws; rfl
  | cons i rest ih=>
    unfold collect at h
    cases q:arenaRead p v i with
    | none=>simp [q] at h
    | some wire=>
      cases r:collect p v rest with
      | none=>simp [q,r] at h
      | some tail=>
        have eq:wire::tail=ws:=by simpa [q,r] using h
        subst ws
        simp [ih r]
#print axioms collect_length

theorem collect_read {p : Prover} {v : Val} {indices : List UInt64} {ws : List UInt64}
    {j : Nat} {i : UInt64}
    (h : collect p v indices=some ws) (read : indices[j]?=some i) :
    ws[j]?=arenaRead p v i := by
  induction indices generalizing ws j with
  | nil=> simp at read
  | cons head rest ih=>
    unfold collect at h
    cases q:arenaRead p v head with
    | none=>simp [q] at h
    | some wire=>
      cases r:collect p v rest with
      | none=>simp [q,r] at h
      | some tail=>
        have eq:wire::tail=ws:=by simpa [q,r] using h
        subst ws
        cases j with
        | zero=>
          have key:head=i:=by simpa using read
          subst i
          simp [q]
        | succ j=>
          exact ih (ws:=tail) (j:=j) r (by simpa using read)
#print axioms collect_read

-- Every actual gathered word refers to the real final arena entry.
theorem actual_gather_bits {p : Prover} {v : Val} {bits : Array UInt64}
    (read : gather p v 0 v.width.toNat #[]=some bits) :
    bits.size=v.width.toNat ∧ ∀ j<v.width.toNat,
      bits[j]?=p.wires[(v.at+j.toUInt64).toNat]? := by
  rw [actual_gather_collect] at read
  cases q:collect p v (visit 0 v.width.toNat) with
  | none=>simp [q] at read
  | some ws=>
    have eq:ws.toArray=bits:=by simpa [q] using read
    subst bits
    have len:=collect_length q
    refine ⟨by simpa [visit_length] using len,?_⟩
    intro j inside
    have index: (visit 0 v.width.toNat)[j]?=some j.toUInt64:=by
      simpa using visit_read (i:=0) inside (by simpa using v.width.toNat_lt)
    simpa [arenaRead] using collect_read q index
#print axioms actual_gather_bits

-- One final caller wire arena and one valuation determine all old
-- and renewed words, including the values used by the typed model.
def arenaWireAt (p : Prover) (valuation : WireTruth) : UInt64→UInt64→Bool :=
  fun offset bit=>valuation (p.wires[(offset+bit).toNat]?.getD 0)

def arenaWord (p : Prover) (valuation : WireTruth) (v : Val) : Nat :=
  (List.range v.width.toNat).foldl
    (fun n j=>n+if arenaWireAt p valuation v.at j.toUInt64 then 2^j else 0) 0

theorem actual_gather_word {p : Prover} {valuation : WireTruth} {v : Val} {bits : Array UInt64}
    (read : gather p v 0 v.width.toNat #[]=some bits) :
    wordValue valuation bits=arenaWord p valuation v := by
  obtain ⟨width,rows⟩:=actual_gather_bits read
  unfold wordValue arenaWord
  rw [width]
  exact fold_bits_congr _ _ _ (fun j hj=>by rw [rows j (List.mem_range.mp hj)]; rfl) _
#print axioms actual_gather_word

theorem actual_source_word_is_arena {p : Prover} {valuation : WireTruth} {v : Val}
    {bits : Array UInt64} (read : gather p v 0 v.width.toNat #[]=some bits) :
    sourceWord valuation p v=some (arenaWord p valuation v) := by
  unfold sourceWord
  rw [read]
  change some (wordValue valuation bits)=some (arenaWord p valuation v)
  exact congrArg some (actual_gather_word read)
#print axioms actual_source_word_is_arena

end Vesper.EqActual
