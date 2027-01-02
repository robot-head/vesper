import Sink
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

def consumedBound (b : Bound) (ex : Ex) : Bound :=
  {b with consumed:=true,moved_start:=ex.start,moved_end:=ex.end}

theorem move_note_no_frames (n : Nat) (ck : Ck) (st : Proof) (i : UInt64) (e : UInt32)
    (h : st.frame_ids=#[]) :
    «note_move$fuel» (m:=Option) (n+3) ck st i e=some ((),st) := by
  simp [«note_move$fuel»,«$block_note_move_0$fuel»,h]

theorem bound_set_exact (st : Proof) (i : UInt64) (b : Bound) :
    set_bound st i b=((),{st with binds:=st.binds.setIfInBounds i.toNat b}) := rfl

theorem own_linear_selected_move (n : Nat) (ck : Ck) (st : Proof)
    (e : UInt32) (ex : Ex) (i : UInt64) (b : Bound)
    (hex : «Ck::ex» ck e=ex) (hy : ex.y=0)
    (hfind : «find$fuel» (m:=Option) (n+36) st ex.x=some i)
    (hindex : i≠18446744073709551615)
    (hbound : bound_at st i=b) (parts : b.parts=0)
    (lin : b.lin=1) (owned : b.owned=true) (live : b.consumed=false)
    (noFrames : st.frame_ids=#[])
    (noEarlier : earlier_in_call ck e ex.x b.start b.end st.scope st.scope_end=false) :
    «use_name$fuel» (m:=Option) (n+40) ck st e true=
      some ((),ck,{st with binds:=st.binds.setIfInBounds i.toNat (consumedBound b ex)}) := by
  have hn := move_note_no_frames (n+22) ck st i e noFrames
  simp only [«use_name$fuel»,«$block_use_name_0$fuel»,«$block_use_name_2$fuel»,«$block_use_name_3$fuel»,«$block_use_name_6$fuel»,«$block_use_name_7$fuel»,«$block_use_name_10$fuel»,«$block_use_name_11$fuel»,«$block_use_name_14$fuel»,«$block_use_name_17$fuel»,«$block_use_name_18$fuel»,«$block_use_name_15$fuel»,«$block_use_name_20$fuel»,«$block_use_name_21$fuel»,«$block_use_name_38$fuel»,«$block_use_name_40$fuel»,«$block_use_name_42$fuel»,«$block_use_name_43$fuel»,«$block_use_name_62$fuel»,«$block_use_name_63$fuel»,«$block_use_name_79$fuel»,«$block_use_name_80$fuel»,«$block_use_name_83$fuel»,«$block_use_name_84$fuel»,«$block_use_name_86$fuel»,«$block_use_name_87$fuel»,«$block_use_name_89$fuel»,«$block_use_name_90$fuel»,«$block_use_name_92$fuel»,«$block_use_name_93$fuel»,«$block_use_name_96$fuel»,«$block_use_name_97$fuel»,«$block_use_name_99$fuel»,«$block_use_name_100$fuel»,hex,hy,hfind,hindex,hbound,parts,lin,owned,live,hn,noEarlier,
    Bind.bind,Option.bind,Pure.pure,bne_self_eq_false,beq_self_eq_true,beq_eq_false_iff_ne.mpr hindex,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,bound_set_exact,consumedBound]
  rfl

end Vesper
#print axioms Vesper.move_note_no_frames
#print axioms Vesper.bound_set_exact
#print axioms Vesper.own_linear_selected_move
