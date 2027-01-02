import OrdinaryDescriptorSound
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000

def OrdinaryRowsIndex (bound i j : UInt64) (ks : List Val) : Prop :=
  i≤bound → j≤bound ∧ i.toNat+ks.length=j.toNat

theorem ordinary_rows_index_done {bound i : UInt64} : OrdinaryRowsIndex bound i i [] := by
  intro hi
  exact ⟨hi,by simp⟩

theorem ordinary_rows_index_next {bound i j : UInt64} {ks : List Val} {item : Val}
    (hi : i<bound) (ih : OrdinaryRowsIndex bound (i+1) j ks) :
    OrdinaryRowsIndex bound i j (item::ks) := by
  intro _
  have hlt := UInt64.lt_iff_toNat_lt.mp hi
  have hmax := UInt64.toNat_lt bound
  have hadd : i.toNat+1<2^64 := by omega
  have hsucc : (i+1).toNat=i.toNat+1 := by simp [UInt64.toNat_add,Nat.mod_eq_of_lt hadd]
  have hs : i+1≤bound := UInt64.le_iff_toNat_le.mpr (by rw [hsucc]; omega)
  obtain ⟨hj,hlen⟩ := ih hs
  exact ⟨hj,by rw [hsucc] at hlen; simp; omega⟩

theorem ordinary_rows_index {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {i : UInt64} {p : Prover} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (run : OrdinaryRowsRun a ty depth bound mark fuel i p tail j final fields ks) :
    OrdinaryRowsIndex bound i j ks :=
  OrdinaryRowsRun.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ => True)
    (motive_2:=fun _ _ bound _ _ i _ _ j _ _ ks _ => OrdinaryRowsIndex bound i j ks)
    (fun _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    ordinary_rows_index_done
    (fun hi _ _ _ _ ih => ordinary_rows_index_next hi ih)
    run

theorem ordinary_rows_complete_count {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {p : Prover} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (run : OrdinaryRowsRun a ty depth bound mark fuel 0 p tail j final fields ks)
    (done : ¬j<bound) : ks.length=bound.toNat := by
  have h0 : (0:UInt64)≤bound := UInt64.le_iff_toNat_le.mpr (by simp)
  obtain ⟨hj,hlen⟩ := ordinary_rows_index run h0
  have hj' : j=bound := by
    apply UInt64.toNat_inj.mp
    have h1 := UInt64.le_iff_toNat_le.mp hj
    have h2 : ¬j.toNat<bound.toNat := fun h => done (UInt64.lt_iff_toNat_lt.mpr h)
    omega
  simpa [hj'] using hlen
end Vesper
#print axioms Vesper.ordinary_rows_index_done
#print axioms Vesper.ordinary_rows_index_next
#print axioms Vesper.ordinary_rows_index
#print axioms Vesper.ordinary_rows_complete_count
