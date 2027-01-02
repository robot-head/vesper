import ArenaRead
namespace Vesper
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
theorem option_pack_exact (p : Prover) (tag item : Val)
    (hb : p.pending_kids.size=p.pending_labels.size)
    (hn : p.pending_kids.size+2<2^64) (hp : p.kids.size≤65536) :
    option_pack p tag item =
      (⟨7,2,p.kids.size.toUInt64⟩,publishRows p #[tag,item] #[4294967290,none]) := by
  have h := publish_many_exact p #[tag,item] #[4294967290,none] (by simp) (by simp) (by simp) hb (by simpa using hn) hp
  have eq : {p with pending_kids:=Array.push (Array.push p.pending_kids tag) item,pending_labels:=Array.push (Array.push p.pending_labels 4294967290) none} = appendRows p #[tag,item] #[4294967290,none] := by
    simp only [appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  unfold option_pack
  simp only [«$block_option_pack_0»,Id.run,pure]
  rw [eq,h]
  rfl
theorem result_pack_exact (p : Prover) (tag ok err : Val)
    (hb : p.pending_kids.size=p.pending_labels.size)
    (hn : p.pending_kids.size+3<2^64) (hp : p.kids.size≤65536) :
    result_pack p tag ok err =
      (⟨7,3,p.kids.size.toUInt64⟩,publishRows p #[tag,ok,err] #[none,none,none]) := by
  have h := publish_many_exact p #[tag,ok,err] #[none,none,none] (by simp) (by simp) (by simp) hb (by simpa using hn) hp
  have eq : {p with pending_kids:=Array.push (Array.push (Array.push p.pending_kids tag) ok) err,pending_labels:=Array.push (Array.push (Array.push p.pending_labels none) none) none} = appendRows p #[tag,ok,err] #[none,none,none] := by
    simp only [appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  unfold result_pack
  simp only [«$block_result_pack_0»,Id.run,pure]
  rw [eq,h]
  rfl
theorem sequence_terminal_exact (fuel : Nat) (p : Prover) (marker elements : Val) (element : UInt32)
    (hb : p.pending_kids.size=p.pending_labels.size)
    (hn : p.pending_kids.size+2<2^64) (hp : p.kids.size≤65536) :
    «$block_sequence_value_6$fuel» (m:=Option) (fuel+1) elements p.pending_kids.size.toUInt64 marker element p =
      some (⟨7,2,p.kids.size.toUInt64⟩,publishRows p #[marker,elements] #[4294967291,element]) := by
  have h := publish_many_exact p #[marker,elements] #[4294967291,element] (by simp) (by simp) (by simp) hb (by simpa using hn) hp
  have eq : {p with pending_kids:=Array.push (Array.push p.pending_kids marker) elements,pending_labels:=Array.push (Array.push p.pending_labels 4294967291) element} = appendRows p #[marker,elements] #[4294967291,element] := by
    simp only [appendRows,Array.push_eq_append,Array.append_assoc]
    rfl
  simp only [«$block_sequence_value_6$fuel»,pure]
  rw [eq,h]
  rfl
end Vesper
#print axioms Vesper.option_pack_exact
#print axioms Vesper.result_pack_exact
#print axioms Vesper.sequence_terminal_exact
