import OrdinaryInversePublish
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

-- Metadata exclusion at all *returned* query values. Low fuel may
-- diverge; this does not assert successful metadata at arbitrary fuel.
def OrdinaryQueries (a : Ast) (ty : UInt32) (depth : UInt64) : Prop :=
  (∀ f x, «option_payload$fuel» (m:=Option) f a ty=some x → x=none) ∧
  enum_of_type_at a ty depth=Option.none ∧ sequence_element a ty=none ∧
  (∀ f x, «result_type$fuel» (m:=Option) f a ty=some x → x=false)

theorem ordinary_option_prefix_inverse (fuel : Nat) (a : Ast) (written : UInt32)
    (depth : UInt64) (p q : Prover) (v : Val)
    (metadata : OrdinaryQueries a (normalizedTy a written) depth)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q)) :
    ∃ f, fuel=f+2 ∧
      «option_payload$fuel» (m:=Option) f a (normalizedTy a written)=some none ∧
      «$block_fresh_typed_2$fuel» (m:=Option) f (type_shape a (normalizedTy a written))
        (normalizedTy a written) a depth p=some (v,q) := by
  cases fuel with
  | zero => simp [«fresh_typed$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      let ty := normalizedTy a written
      cases hr : «option_payload$fuel» (m:=Option) f a ty with
      | none => have hz : base a (resolve a written)=ty := rfl; simp [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,hz,hr] at h
      | some x =>
        have he : x=none := metadata.1 f x hr
        rw [he] at hr
        exact ⟨f,rfl,hr,by simpa [«fresh_typed$fuel»,«$block_fresh_typed_0$fuel»,show base a (resolve a written)=ty from rfl,hr] using h⟩

theorem ordinary_before_result_inverse (fuel : Nat) (a : Ast) (ty : UInt32)
    (s : Shape) (depth : UInt64) (p q : Prover) (v : Val)
    (metadata : OrdinaryQueries a ty depth)
    (h : «$block_fresh_typed_2$fuel» (m:=Option) fuel s ty a depth p=some (v,q)) :
    ∃ f, fuel=f+5 ∧ «$block_fresh_typed_25$fuel» (m:=Option) f s ty a depth p=some (v,q) := by
  by_cases hf : 5≤fuel
  · obtain ⟨f,rfl⟩ : ∃ f, fuel=f+5 := ⟨fuel-5,by omega⟩
    exact ⟨f,rfl,by simpa [«$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,metadata.2.1,
      «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,metadata.2.2.1,«$block_fresh_typed_24$fuel»] using h⟩
  · have hh : fuel=0 ∨ fuel=1 ∨ fuel=2 ∨ fuel=3 ∨ fuel=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;>
      simp [«$block_fresh_typed_2$fuel»,«$block_fresh_typed_3$fuel»,metadata.2.1,
        «$block_fresh_typed_21$fuel»,«$block_fresh_typed_19$fuel»,metadata.2.2.1,«$block_fresh_typed_24$fuel»,VesperDiverge.diverge] at h

theorem ordinary_result_prefix_inverse (fuel : Nat) (a : Ast) (ty : UInt32)
    (s : Shape) (depth : UInt64) (p q : Prover) (v : Val)
    (metadata : OrdinaryQueries a ty depth)
    (h : «$block_fresh_typed_25$fuel» (m:=Option) fuel s ty a depth p=some (v,q)) :
    ∃ f, fuel=f+1 ∧ «result_type$fuel» (m:=Option) f a ty=some false ∧
      «$block_fresh_typed_32$fuel» (m:=Option) f s ty a depth p=some (v,q) := by
  cases fuel with
  | zero => simp [«$block_fresh_typed_25$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases hr : «result_type$fuel» (m:=Option) f a ty with
    | none => simp [«$block_fresh_typed_25$fuel»,hr] at h
    | some x =>
      have he := metadata.2.2.2 f x hr
      rw [he] at hr
      exact ⟨f,rfl,hr,by simpa [«$block_fresh_typed_25$fuel»,hr] using h⟩

theorem ordinary_prefix_inverse (fuel : Nat) (a : Ast) (written : UInt32)
    (depth : UInt64) (p q : Prover) (v : Val)
    (metadata : OrdinaryQueries a (normalizedTy a written) depth)
    (h : «fresh_typed$fuel» (m:=Option) fuel a p written depth=some (v,q)) :
    ∃ f, fuel=f+8 ∧
      «option_payload$fuel» (m:=Option) (f+6) a (normalizedTy a written)=some none ∧
      «result_type$fuel» (m:=Option) f a (normalizedTy a written)=some false ∧
      «$block_fresh_typed_32$fuel» (m:=Option) f (type_shape a (normalizedTy a written))
        (normalizedTy a written) a depth p=some (v,q) := by
  obtain ⟨f,e1,hop,h2⟩:=ordinary_option_prefix_inverse fuel a written depth p q v metadata h
  obtain ⟨g,e2,h25⟩:=ordinary_before_result_inverse f a (normalizedTy a written) _ depth p q v metadata h2
  obtain ⟨k,e3,hres,h32⟩:=ordinary_result_prefix_inverse g a (normalizedTy a written) _ depth p q v metadata h25
  exact ⟨k,by omega,by simpa [e2,e3] using hop,hres,h32⟩
end Vesper
#print axioms Vesper.ordinary_option_prefix_inverse
#print axioms Vesper.ordinary_before_result_inverse
#print axioms Vesper.ordinary_result_prefix_inverse
#print axioms Vesper.ordinary_prefix_inverse
