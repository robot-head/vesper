import SinkFind
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

theorem selected_sink_route (n : Nat) (ck : Ck) (st : Proof) (e : UInt32)
    (explicit : Bool) (spelled formal : UInt8)
    (hok : st.ok=true) (fit : ck.exs.size<2^64) (he : e.toNat<ck.exs.size) (hk : («Ck::ex» ck e).kind=5)
    (hp : (if explicit then spelled else formal)=2) :
    «selected_name_argument$fuel» (m:=Option) (n+16) ck st e explicit spelled formal =
      «use_name$fuel» (m:=Option) n ck st e true := by
  have hn : (UInt64.ofInt (Int.ofNat e.toNat)).toNat=e.toNat := by
    have h : e.toNat<2^64 := by have h:=UInt32.toNat_lt e;omega
    unfold UInt64.ofInt
    change (((Int.ofNat e.toNat) % (2^64)).toNat) % 2^64=e.toNat
    have hm : (Int.ofNat e.toNat) % (2^64) = Int.ofNat e.toNat := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)
    rw [hm]
    simp [Nat.mod_eq_of_lt h]
  have hbound : ¬ UInt64.ofInt (Int.ofNat e.toNat) ≥ ck.exs.size.toUInt64 := by
    intro bad
    have hbad:=UInt64.le_iff_toNat_le.mp bad
    rw [hn] at hbad
    have hsz : ck.exs.size.toUInt64.toNat=ck.exs.size := by simp [Nat.mod_eq_of_lt fit]
    rw [hsz] at hbad
    omega
  cases explicit <;> simp at hp
  all_goals simp only [«selected_name_argument$fuel»,«$block_selected_name_argument_0$fuel»,«$block_selected_name_argument_2$fuel»,«$block_selected_name_argument_3$fuel»,«$block_selected_name_argument_6$fuel»,«$block_selected_name_argument_7$fuel»,«$block_selected_name_argument_10$fuel»,«$block_selected_name_argument_11$fuel»,«$block_selected_name_argument_13$fuel»,«$block_selected_name_argument_14$fuel»,«$block_selected_name_argument_15$fuel»,«$block_selected_name_argument_16$fuel»,«$block_selected_name_argument_18$fuel»,«$block_selected_name_argument_19$fuel»,«$block_selected_name_argument_21$fuel»,«$block_selected_name_argument_23$fuel»,«$block_selected_name_argument_24$fuel»,hok,hn,he,hk,hp,hbound,
    Bool.not_true,Bool.false_eq_true,ite_false,ite_true,bne_self_eq_false,beq_self_eq_true,decide_false,decide_true]
  all_goals simp
  all_goals cases h : «use_name$fuel» (m:=Option) n ck st e true <;> simp [h]

theorem own_linear_earlier_refused (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=1) (owned : b.owned=true) (live : b.consumed=false)
    (noFrames : st.frame_ids=#[])
    (earlier : earlier_in_call ck e ex.x b.start b.end st.scope st.scope_end=true) :
    «use_name$fuel» (m:=Option) (n+40) ck st e true=some ((),ck,{st with ok:=false}) := by
  have hn := move_note_no_frames (n+22) ck st i e noFrames
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_17$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_38$fuel»,«$block_use_name_40$fuel»,«$block_use_name_42$fuel»,«$block_use_name_43$fuel»,«$block_use_name_62$fuel»,«$block_use_name_63$fuel»,«$block_use_name_79$fuel»,«$block_use_name_80$fuel»,«$block_use_name_83$fuel»,«$block_use_name_84$fuel»,«$block_use_name_86$fuel»,«$block_use_name_87$fuel»,«$block_use_name_89$fuel»,«$block_use_name_90$fuel»,«$block_use_name_92$fuel»,«$block_use_name_93$fuel»,«$block_use_name_96$fuel»,«$block_use_name_97$fuel»,«$block_use_name_98$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,owned,live,hn,earlier,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem borrow_linear_live (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=1) (live : b.consumed=false) :
    «use_name$fuel» (m:=Option) (n+40) ck st e false=some ((),ck,st) := by
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_17$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_39$fuel»,«$block_use_name_40$fuel»,«$block_use_name_42$fuel»,«$block_use_name_43$fuel»,«$block_use_name_62$fuel»,«$block_use_name_63$fuel»,«$block_use_name_78$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,live,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  rfl

def movedFinding (b : Bound) (ex : Ex) : FailUnwind :=
  ⟨1,4294967295,ex.start,ex.end,b.name,b.start,b.end,b.moved_start,b.moved_end⟩

theorem use_linear_already_moved (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=1) (moved : b.consumed=true)
    (noFrames : st.frame_ids=#[]) (branches : st.branches=0)
    (exactMove : b.moved_start≠18446744073709551615) (notRootSpan : b.start≠st.scope) :
    «use_name$fuel» (m:=Option) (n+40) ck st e true=
      some ((),ck,{st with unwinds:=st.unwinds.push (movedFinding b ex)}) := by
  have hn := move_note_no_frames (n+22) ck st i e noFrames
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_17$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_38$fuel»,«$block_use_name_40$fuel»,«$block_use_name_42$fuel»,«$block_use_name_43$fuel»,«$block_use_name_61$fuel»,«$block_use_name_65$fuel»,«$block_use_name_66$fuel»,«$block_use_name_68$fuel»,«$block_use_name_69$fuel»,«$block_use_name_71$fuel»,«$block_use_name_72$fuel»,«$block_use_name_74$fuel»,«$block_use_name_75$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,moved,hn,branches,
    beq_eq_false_iff_ne.mpr exactMove,beq_eq_false_iff_ne.mpr notRootSpan,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,movedFinding]
  rfl

def borrowedFinding (b : Bound) (ex : Ex) : FailUnwind :=
  ⟨7,4294967295,ex.start,ex.end,b.name,b.start,b.end,ex.start,ex.end⟩

theorem borrowed_linear_refusal (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=1) (owned : b.owned=false) (live : b.consumed=false)
    (noFrames : st.frame_ids=#[]) (loop : st.loop_floor=18446744073709551615) (branches : st.branches=0)
    (borrowed : «borrowed_parameter$fuel» (m:=Option) (n+13) ck b=some true) :
    «use_name$fuel» (m:=Option) (n+40) ck st e true=
      some ((),ck,{st with unwinds:=st.unwinds.push (borrowedFinding b ex),binds:=st.binds.setIfInBounds i.toNat {b with consumed:=true,moved_start:=18446744073709551615}}) := by
  have hn := move_note_no_frames (n+22) ck st i e noFrames
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_17$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_38$fuel»,«$block_use_name_40$fuel»,«$block_use_name_42$fuel»,«$block_use_name_43$fuel»,«$block_use_name_62$fuel»,«$block_use_name_63$fuel»,«$block_use_name_79$fuel»,«$block_use_name_80$fuel»,«$block_use_name_82$fuel»,«$block_use_name_84$fuel»,«$block_use_name_85$fuel»,«$block_use_name_87$fuel»,«$block_use_name_88$fuel»,«$block_use_name_90$fuel»,«$block_use_name_91$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,owned,live,hn,loop,branches,borrowed,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,borrowedFinding,bound_set_exact]
  rfl

-- The diagnostic walk's selected affine drop-handle case has the
-- same exact consumption mutation, with its actual different mode guard.
theorem own_affine_selected_move (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=0) (drop : b.drop=1) (owned : b.owned=true) (live : b.consumed=false)
    (noFrames : st.frame_ids=#[])
    (noEarlier : earlier_in_call ck e ex.x b.start b.end st.scope st.scope_end=false) :
    «use_name$fuel» (m:=Option) (n+40) ck st e true=
      some ((),ck,{st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b ex)}) := by
  have hn := move_note_no_frames (n+22) ck st i e noFrames
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_16$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_38$fuel»,«$block_use_name_40$fuel»,«$block_use_name_41$fuel»,«$block_use_name_44$fuel»,«$block_use_name_46$fuel»,«$block_use_name_47$fuel»,«$block_use_name_49$fuel»,«$block_use_name_50$fuel»,«$block_use_name_52$fuel»,«$block_use_name_53$fuel»,«$block_use_name_57$fuel»,«$block_use_name_58$fuel»,«$block_use_name_55$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,drop,owned,live,hn,noEarlier,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,bound_set_exact,consumedBound]
  rfl

end Vesper
#print axioms Vesper.selected_sink_route
#print axioms Vesper.own_linear_earlier_refused
#print axioms Vesper.borrow_linear_live
#print axioms Vesper.use_linear_already_moved
#print axioms Vesper.borrowed_linear_refusal
#print axioms Vesper.own_affine_selected_move
