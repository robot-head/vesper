import OrdinaryGrowthComplete
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

-- Read-only syntactic shape restriction for ordinary zero-argument named
-- types or nonnamed types. It does not supply the returned query result.
def PlainArguments (a : Ast) (ty : UInt32) : Prop :=
  let node:=type_at a (normalizedTy a ty)
  node.kind≠1 ∨ list_len a node.b=0

theorem option_none_tail (f : Nat) (node : TypeNode) (a : Ast) (b : Bool) (x : UInt32)
    (harg : b=true → list_len a node.b=0)
    (h : «$block_option_payload_3$fuel» (m:=Option) f node a b=some x) : x=none := by
  cases b with
  | false =>
    by_cases hf : 5≤f
    · obtain ⟨k,rfl⟩ : ∃ k,f=k+5 := ⟨f-5,by omega⟩
      simpa [«$block_option_payload_3$fuel»] using h.symm
    · have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [VesperDiverge.diverge] at h
  | true =>
    have ha:=harg rfl
    by_cases hf : 5≤f
    · obtain ⟨k,rfl⟩ : ∃ k,f=k+5 := ⟨f-5,by omega⟩
      simpa [ha,option_args,show (0:UInt64) ≠ UInt64.ofInt 2 by decide] using h.symm
    · have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [ha,option_args,show (0:UInt64) ≠ UInt64.ofInt 2 by decide,VesperDiverge.diverge] at h

theorem result_none_tail (f : Nat) (node : TypeNode) (a : Ast) (i : UInt64) (b : Bool) (x : UInt32)
    (harg : b=true → list_len a node.b=0)
    (h : «$block_result_arg_3$fuel» (m:=Option) f node a i b=some x) : x=none := by
  cases b with
  | false =>
    by_cases hf : 5≤f
    · obtain ⟨k,rfl⟩ : ∃ k,f=k+5 := ⟨f-5,by omega⟩
      simpa using h.symm
    · have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [VesperDiverge.diverge] at h
  | true =>
    have ha:=harg rfl
    by_cases hf : 5≤f
    · obtain ⟨k,rfl⟩ : ∃ k,f=k+5 := ⟨f-5,by omega⟩
      simpa [ha] using h.symm
    · have hh : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [ha,VesperDiverge.diverge] at h

theorem plain_option_payload (f : Nat) (a : Ast) (ty : UInt32) (x : UInt32)
    (plain : PlainArguments a ty)
    (h : «option_payload$fuel» (m:=Option) f a ty=some x) : x=none := by
  let node:=type_at a (normalizedTy a ty)
  have he : type_at a (base a (resolve a ty))=node := rfl
  cases f with
  | zero => simp [«option_payload$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«option_payload$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      cases f with
      | zero => simp [«option_payload$fuel»,he,VesperDiverge.diverge] at h
      | succ f =>
        by_cases namedNode : node.kind=1
        · have hz : list_len a node.b=0 := plain.resolve_left (fun h=>h namedNode)
          cases hr : «named$fuel» (m:=Option) f a node.a "Option" with
          | none => simp [«option_payload$fuel»,he,namedNode,hr] at h
          | some b =>
            have h3 : «$block_option_payload_3$fuel» (m:=Option) f node a b=some x := by simpa [«option_payload$fuel»,he,namedNode,hr] using h
            exact option_none_tail f node a b x (fun _=>hz) h3
        · have h3 : «$block_option_payload_3$fuel» (m:=Option) f node a false=some x := by
            simpa [«option_payload$fuel»,he,namedNode] using h
          exact option_none_tail f node a false x (by simp) h3

theorem plain_result_arg (f : Nat) (a : Ast) (ty : UInt32) (i : UInt64) (x : UInt32)
    (plain : PlainArguments a ty)
    (h : «result_arg$fuel» (m:=Option) f a ty i=some x) : x=none := by
  let node:=type_at a (normalizedTy a ty)
  have he : type_at a (base a (resolve a ty))=node := rfl
  cases f with
  | zero => simp [«result_arg$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«result_arg$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      cases f with
      | zero => simp [«result_arg$fuel»,he,VesperDiverge.diverge] at h
      | succ f =>
        by_cases namedNode : node.kind=1
        · have hz : list_len a node.b=0 := plain.resolve_left (fun h=>h namedNode)
          cases hr : «named$fuel» (m:=Option) f a node.a "Result" with
          | none => simp [«result_arg$fuel»,he,namedNode,hr] at h
          | some b =>
            have h3 : «$block_result_arg_3$fuel» (m:=Option) f node a i b=some x := by simpa [«result_arg$fuel»,he,namedNode,hr] using h
            exact result_none_tail f node a i b x (fun _=>hz) h3
        · have h3 : «$block_result_arg_3$fuel» (m:=Option) f node a i false=some x := by
            simpa [«result_arg$fuel»,he,namedNode] using h
          exact result_none_tail f node a i false x (by simp) h3

theorem plain_result_type (f : Nat) (a : Ast) (ty : UInt32) (x : Bool)
    (plain : PlainArguments a ty)
    (h : «result_type$fuel» (m:=Option) f a ty=some x) : x=false := by
  cases f with
  | zero => simp [«result_type$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    cases f with
    | zero => simp [«result_type$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      cases hr : «result_arg$fuel» (m:=Option) f a ty 0 with
      | none => simp [«result_type$fuel»,hr] at h
      | some v =>
        rw [plain_result_arg f a ty 0 v plain hr] at hr
        simpa [«result_type$fuel»,hr] using h.symm

theorem ordinary_queries_from_plain (a : Ast) (ty : UInt32) (depth : UInt64)
    (plain : PlainArguments a ty)
    (henum : enum_of_type_at a ty depth=Option.none)
    (hseq : sequence_element a ty=none) :
    OrdinaryQueries a ty depth :=
  ⟨fun f x h=>plain_option_payload f a ty x plain h,henum,hseq,
    fun f x h=>plain_result_type f a ty x plain h⟩
end Vesper
#print axioms Vesper.option_none_tail
#print axioms Vesper.result_none_tail
#print axioms Vesper.plain_option_payload
#print axioms Vesper.plain_result_arg
#print axioms Vesper.plain_result_type
#print axioms Vesper.ordinary_queries_from_plain
