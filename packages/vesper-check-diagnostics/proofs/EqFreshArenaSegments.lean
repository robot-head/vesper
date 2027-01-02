import EqFreshArenaRead
namespace Vesper.FreshArenaActual
open Vesper
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

structure ScalarAllocGuard (p : Prover) (s : Shape) : Prop where
  kind : s.kind=1 ∨ s.kind=2
  widthNZ : s.width≠0
  widthBound : ¬s.width>128
  capacity : ¬p.ctx.next+s.width>p.ctx.g.inputs
  noWrap : ¬p.ctx.next+s.width<p.ctx.next

theorem scalar_fresh_arena_state {p q : Prover} {s : Shape} {v : Val} {n : Nat}
    (guard : ScalarAllocGuard p s)
    (run : «fresh_val$fuel» (m:=Option) (n+3*s.width.toNat+24) p s=some (v,q)) :
    v.kind=s.kind ∧ v.width=s.width ∧
    v.at=p.wires.size.toUInt64 ∧
    q.wires=p.wires++buildBits p.ctx 0 s.width.toNat #[] ∧
    q.ctx={p.ctx with next:=p.ctx.next+s.width} := by
  rw [actual_scalar_fresh_val n guard.kind guard.widthNZ guard.widthBound guard.capacity guard.noWrap] at run
  have eq:=Option.some.inj run
  have hv:=congrArg Prod.fst eq
  have hq:=congrArg Prod.snd eq
  simp only [Prod.fst,Prod.snd] at hv hq
  subst v
  subst q
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms scalar_fresh_arena_state

theorem scalar_fresh_arena_growth {p q : Prover} {s : Shape} {v : Val} {n : Nat}
    (guard : ScalarAllocGuard p s)
    (run : «fresh_val$fuel» (m:=Option) (n+3*s.width.toNat+24) p s=some (v,q)) :
    q.wires.size=p.wires.size+s.width.toNat ∧
    ∀ j<p.wires.size,q.wires[j]?=p.wires[j]? := by
  obtain ⟨_,_,_,arena,_⟩:=scalar_fresh_arena_state guard run
  refine ⟨?_,?_⟩
  · rw [arena,Array.size_append,build_bits_size]; simp
  · intro j before
    simp [arena,Array.getElem?_append,before]
#print axioms scalar_fresh_arena_growth

theorem scalar_fresh_own_bit {p q : Prover} {s : Shape} {v : Val} {n j : Nat}
    (guard : ScalarAllocGuard p s)
    (run : «fresh_val$fuel» (m:=Option) (n+3*s.width.toNat+24) p s=some (v,q))
    (inside : j<s.width.toNat) :
    q.wires[p.wires.size+j]?=some (input_bit (p.ctx.next+j.toUInt64)) := by
  obtain ⟨_,_,_,arena,_⟩:=scalar_fresh_arena_state guard run
  rw [arena,Array.getElem?_append]
  simp only [show ¬p.wires.size+j<p.wires.size by omega,ite_false,
    Nat.add_sub_cancel_left]
  have read:=build_bits_new p.ctx 0 s.width.toNat #[] inside (by simpa using s.width.toNat_lt)
  simpa using read
#print axioms scalar_fresh_own_bit

-- Two actual consecutive fresh segments never overlap in arena
-- addresses (nonwrapped source descriptor offsets). This does not
-- assert that equal symbolic fixture IDs in another emitter denote
-- these addresses. Old prefix and both selected words remain visible.
theorem actual_two_fresh_nonoverlap {p q r : Prover} {a b : Shape} {x y : Val} {n m : Nat}
    (first : ScalarAllocGuard p a) (second : ScalarAllocGuard q b)
    (run0 : «fresh_val$fuel» (m:=Option) (n+3*a.width.toNat+24) p a=some (x,q))
    (run1 : «fresh_val$fuel» (m:=Option) (m+3*b.width.toNat+24) q b=some (y,r))
    (limit : p.wires.size+a.width.toNat+b.width.toNat<2^64) :
    x.at.toNat=p.wires.size ∧ y.at.toNat=x.at.toNat+x.width.toNat ∧
    r.wires.size=y.at.toNat+y.width.toNat ∧
    (∀ j<a.width.toNat,r.wires[x.at.toNat+j]?=some (input_bit (p.ctx.next+j.toUInt64))) ∧
    (∀ j<b.width.toNat,r.wires[y.at.toNat+j]?=some (input_bit (q.ctx.next+j.toUInt64))) := by
  obtain ⟨_,xwidth,xat,_,_⟩:=scalar_fresh_arena_state first run0
  obtain ⟨_,ywidth,yat,_,_⟩:=scalar_fresh_arena_state second run1
  obtain ⟨qsize,qprefix⟩:=scalar_fresh_arena_growth first run0
  obtain ⟨rsize,rprefix⟩:=scalar_fresh_arena_growth second run1
  have xnat:x.at.toNat=p.wires.size:=by
    rw [xat]
    change p.wires.size%2^64=p.wires.size
    exact Nat.mod_eq_of_lt (by omega)
  have ynat:y.at.toNat=q.wires.size:=by
    rw [yat]
    change q.wires.size%2^64=q.wires.size
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨xnat,by rw [xnat,ynat,xwidth]; exact qsize,by rw [ynat,ywidth]; exact rsize,?_,?_⟩
  · intro j inside
    rw [xnat,rprefix _ (by omega)]
    exact scalar_fresh_own_bit first run0 inside
  · intro j inside
    rw [ynat]
    exact scalar_fresh_own_bit second run1 inside
#print axioms actual_two_fresh_nonoverlap

end Vesper.FreshArenaActual
