import OrdinaryDescriptorIndex
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 200000

def RowsOrigin (a : Ast) (ty : UInt32) (depth i : UInt64)
    (fields : List (UInt32 × OrdinaryDescriptorSchema)) (ks : List Val) : Prop :=
  ∀ n (hf : n<fields.length) (hk : n<ks.length),
    (fields[n]'hf).1=element_label a ty (i+n.toUInt64) ∧
    ∃ fuel p q, OrdinaryRun a (element_type a ty (i+n.toUInt64)) (depth+1)
      fuel p (fields[n]'hf).2 (ks[n]'hk) q

theorem rows_origin_done (a : Ast) (ty : UInt32) (depth i : UInt64) :
    RowsOrigin a ty depth i [] [] := by
  intro n hf
  simp at hf

theorem rows_origin_next {a : Ast} {ty : UInt32} {depth i : UInt64} {fuel : Nat}
    {p q : Prover} {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    {schema : OrdinaryDescriptorSchema} {item : Val}
    (child : OrdinaryRun a (element_type a ty i) (depth+1) fuel p schema item q)
    (ih : RowsOrigin a ty depth (i+1) fields ks) :
    RowsOrigin a ty depth i ((element_label a ty i,schema)::fields) (item::ks) := by
  intro n hf hk
  cases n with
  | zero => exact ⟨by simp,⟨fuel,p,q,by simpa using child⟩⟩
  | succ n =>
    have hf0 : n<fields.length := by simpa using hf
    have hk0 : n<ks.length := by simpa using hk
    have h := ih n hf0 hk0
    have he : i+1+n.toUInt64=i+(n+1).toUInt64 := by
      change i+1+UInt64.ofNat n=i+UInt64.ofNat (n+1)
      rw [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm (1:UInt64) (UInt64.ofNat n)]
      rfl
    simpa [he] using h

theorem ordinary_rows_origin {a : Ast} {ty : UInt32} {depth bound mark : UInt64}
    {fuel : Nat} {i : UInt64} {p : Prover} {tail : Nat} {j : UInt64} {final : Prover}
    {fields : List (UInt32 × OrdinaryDescriptorSchema)} {ks : List Val}
    (run : OrdinaryRowsRun a ty depth bound mark fuel i p tail j final fields ks) :
    RowsOrigin a ty depth i fields ks :=
  OrdinaryRowsRun.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ => True)
    (motive_2:=fun ty depth _ _ _ i _ _ _ _ fields ks _ => RowsOrigin a ty depth i fields ks)
    (fun _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (rows_origin_done a _ _ _)
    (fun _ _ child _ _ ih => rows_origin_next child ih)
    run
end Vesper
#print axioms Vesper.rows_origin_done
#print axioms Vesper.rows_origin_next
#print axioms Vesper.ordinary_rows_origin
