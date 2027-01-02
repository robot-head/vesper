import SinkRefusal
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

-- Composed actual selected owning branch, with actual latest lexical
-- occurrence derived from source lexical order, not a supplied find result.
theorem selected_linear_latest_move (slack : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0) (hk : ex.kind=5)
    (hExprFit : ck.exs.size<2^64) (hExpr : e.toNat<ck.exs.size) (hok : st.ok=true)
    (fit : st.binds.size<2^64) (present : i.toNat<st.binds.size)
    (origin : st.binds[i.toNat]?=some b) (name : b.name=ex.x)
    (later : ∀ k : UInt64, i<k → k.toNat<st.binds.size → (bound_at st k).name≠ex.x)
    (parts : b.parts=0) (lin : b.lin=1) (owned : b.owned=true) (live : b.consumed=false)
    (noFrames : st.frame_ids=#[])
    (noEarlier : earlier_in_call ck e ex.x b.start b.end st.scope st.scope_end=false) :
    «selected_name_argument$fuel» (m:=Option) (slack+5*(st.binds.size-i.toNat-1)+56) ck st e false 0 2 =
      some ((),ck,{st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b ex)}) := by
  let n:=slack+5*(st.binds.size-i.toNat-1)
  have hindex : i≠18446744073709551615 := by
    intro h
    rw [h] at present
    change 18446744073709551615<st.binds.size at present
    omega
  have hbound:=bound_at_present st i b origin
  have hit : (bound_at st i).name=ex.x := by rw [hbound,name]
  have hfind:=find_latest_actual (slack+31) st ex.x i fit present hit later
  have hF : «find$fuel» (m:=Option) (n+36) st ex.x=some i := by
    rw [show n+36=slack+31+5+5*(st.binds.size-i.toNat-1) by dsimp [n];omega]
    exact hfind
  rw [show slack+5*(st.binds.size-i.toNat-1)+56=n+40+16 by dsimp [n],
    selected_sink_route (n+40) ck st e false 0 2 hok hExprFit hExpr (by rw [hex,hk]) rfl]
  exact own_linear_selected_move n ck st e ex i b hex hy hF hindex hbound parts lin owned live noFrames noEarlier

-- A second use of the same current occurrence still sees the consumed
-- marker, and its actual original diagnostic uses the first move's span.
theorem consumed_bound_identity (b : Bound) (ex : Ex) :
    (consumedBound b ex).name=b.name ∧ (consumedBound b ex).ty=b.ty ∧
    (consumedBound b ex).owned=b.owned ∧ (consumedBound b ex).consumed=true ∧
    (consumedBound b ex).moved_start=ex.start ∧ (consumedBound b ex).moved_end=ex.end :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selected_linear_second_use (slack : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (first second : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=second) (hy : second.y=0) (same : second.x=b.name)
    (fit : st.binds.size<2^64) (present : i.toNat<st.binds.size)
    (later : ∀ k : UInt64, i<k → k.toNat<st.binds.size → (bound_at st k).name≠b.name)
    (parts : b.parts=0) (lin : b.lin=1)
    (noFrames : st.frame_ids=#[]) (branches : st.branches=0)
    (exactMove : first.start≠18446744073709551615) (notRootSpan : b.start≠st.scope) :
    let q:={st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b first)}
    «use_name$fuel» (m:=Option) (slack+5*(st.binds.size-i.toNat-1)+40) ck q e true =
      some ((),ck,{q with unwinds:=q.unwinds.push (movedFinding (consumedBound b first) second)}) := by
  dsimp
  let q:={st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b first)}
  let n:=slack+5*(st.binds.size-i.toNat-1)
  change «use_name$fuel» (m:=Option) (n+40) ck q e true=_
  obtain ⟨hsize,hrow,hother,_,_⟩:=consume_same_occurrence st i b first present
  have hindex : i≠18446744073709551615 := by
    intro h;rw [h] at present;change 18446744073709551615<st.binds.size at present;omega
  have hfit : q.binds.size<2^64 := by rw [show q.binds.size=st.binds.size from hsize];exact fit
  have hp : i.toNat<q.binds.size := by rw [show q.binds.size=st.binds.size from hsize];exact present
  have hb:=bound_at_present q i (consumedBound b first) hrow
  have hit : (bound_at q i).name=second.x := by rw [hb,same];rfl
  have hlat : ∀ k : UInt64, i<k → k.toNat<q.binds.size → (bound_at q k).name≠second.x := by
    intro k hk hks
    have hj : k.toNat≠i.toNat := by
      intro h;have h':=UInt64.lt_iff_toNat_lt.mp hk;omega
    have hother' : q.binds[k.toNat]?=st.binds[k.toNat]? := hother k.toNat hj
    have he : bound_at q k=bound_at st k := by
      simp only [bound_at,«$block_bound_at_0»,Id.run,Pure.pure,hother']
    have hlt : k.toNat<st.binds.size := by rw [←hsize];exact hks
    rw [he,same]
    exact later k hk hlt
  have hfind:=find_latest_actual (slack+31) q second.x i hfit hp hit hlat
  have hF : «find$fuel» (m:=Option) (n+36) q second.x=some i := by
    rw [show n+36=slack+31+5+5*(q.binds.size-i.toNat-1) by dsimp [n];rw [show q.binds.size=st.binds.size from hsize];omega]
    exact hfind
  exact use_linear_already_moved n ck q e second i (consumedBound b first) hex hy hF hindex hb parts lin rfl noFrames branches exactMove notRootSpan

end Vesper
#print axioms Vesper.selected_linear_latest_move
#print axioms Vesper.consumed_bound_identity
#print axioms Vesper.selected_linear_second_use
