import LeaseAckExtract
open Vesper
namespace LeaseAckProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem slot_write (l : LeaseCore) (i tag pn index generation : UInt64) :
    «LeaseCore::set_slot» l i tag pn index generation =
      ((), { l with s_space := l.s_space.setIfInBounds i.toNat tag,
                    s_pn := l.s_pn.setIfInBounds i.toNat pn,
                    s_index := l.s_index.setIfInBounds i.toNat index,
                    s_generation := l.s_generation.setIfInBounds i.toNat generation }) := by rfl

theorem release_state (w : WheelCore) (i : UInt64) :
    «WheelCore::release» w i =
      ((), { w with
        e := (((w.e.setIfInBounds (ix i 3).toNat («at» w.e (ix i 3)+1)).setIfInBounds (ix i 6).toNat no_link).setIfInBounds (ix i 4).toNat no_link).setIfInBounds (ix i 5).toNat w.free_head,
        free_head := i, len := w.len-1 }) := by rfl

theorem foreign_handle (w : WheelCore) (i g : UInt64) (h : i ≥ w.capacity) :
    «WheelCore::check» w i g = some HandleError.Foreign := by
  simp [«WheelCore::check», h]

theorem unlinked_handle (w : WheelCore) (i g : UInt64)
    (h : ¬i ≥ w.capacity) (link : «link_of» («at» w.e (ix i 6)) = none) :
    «WheelCore::check» w i g = some HandleError.Stale := by
  simp [«WheelCore::check», h, link, «Option::is_some»]

theorem live_handle (w : WheelCore) (i g list : UInt64)
    (h : ¬i ≥ w.capacity) (link : «link_of» («at» w.e (ix i 6)) = some list)
    (hg : «at» w.e (ix i 3) = g) :
    «WheelCore::check» w i g = none := by
  simp [«WheelCore::check», h, link, hg, «Option::is_some»]

theorem stale_generation (w : WheelCore) (i g list : UInt64)
    (h : ¬i ≥ w.capacity) (link : «link_of» («at» w.e (ix i 6)) = some list)
    (hg : «at» w.e (ix i 3) ≠ g) :
    «WheelCore::check» w i g = some HandleError.Stale := by
  simp [«WheelCore::check», h, link, hg, «Option::is_some»]

theorem remove_begin (n : Nat) (l : LeaseCore) (hole : UInt64) :
    «$block_LeaseCore::remove_at_0$fuel» (m := Option) (n+1) hole l =
      «$block_LeaseCore::remove_at_1$fuel» (m := Option) n hole hole
        («at» l.s_index hole,«at» l.s_generation hole) {l with s_space := l.s_space.setIfInBounds hole.toNat 0} := by rfl

theorem shift_slot (n : Nat) (l : LeaseCore) (hole j tag pn : UInt64)
    (removed : UInt64 × UInt64) :
    «$block_LeaseCore::remove_at_16$fuel» (m := Option) (n+1) hole j tag pn removed l =
      «$block_LeaseCore::remove_at_18$fuel» (m := Option) n j j removed
        {l with s_space := (l.s_space.setIfInBounds hole.toNat tag).setIfInBounds j.toNat 0,
                s_pn := l.s_pn.setIfInBounds hole.toNat pn,
                s_index := l.s_index.setIfInBounds hole.toNat («at» l.s_index j),
                s_generation := l.s_generation.setIfInBounds hole.toNat («at» l.s_generation j)} := by rfl

theorem keep_slot (n : Nat) (l : LeaseCore) (hole j : UInt64)
    (removed : UInt64 × UInt64) :
    «$block_LeaseCore::remove_at_17$fuel» (m := Option) (n+2) hole j removed l =
      «$block_LeaseCore::remove_at_1$fuel» (m := Option) n hole j removed l := by rfl

theorem ack_absent (n : Nat) (l : LeaseCore) (space : PacketNumberSpace) (pn : UInt64)
    (hf : «LeaseCore::find$fuel» (m := Option) (n+1) l (space_tag space) pn = some none) :
    «$block_LeaseCore::on_ack_0$fuel» (m := Option) (n+2) pn l space =
      some (Except.error LeaseError.NotOutstanding,l) := by
  simp only [«$block_LeaseCore::on_ack_0$fuel», hf, option_bind_some, «$block_LeaseCore::on_ack_3$fuel»]
  rfl

theorem ack_stale (n : Nat) (l after : LeaseCore) (slot index gen : UInt64) (err : HandleError)
    (hr : «LeaseCore::remove_at$fuel» (m := Option) (n+2) l slot = some ((index,gen),after))
    (hc : «WheelCore::check» after.wheel index gen = some err) :
    «$block_LeaseCore::on_ack_1$fuel» (m := Option) (n+3) l slot =
      some (Except.error LeaseError.NotOutstanding,after) := by
  simp only [«$block_LeaseCore::on_ack_1$fuel», hr, option_bind_some, hc,
    «$block_LeaseCore::on_ack_6$fuel», «$block_LeaseCore::on_ack_5$fuel»]
  rfl

theorem ack_live (n : Nat) (l after : LeaseCore) (slot index gen : UInt64)
    (hr : «LeaseCore::remove_at$fuel» (m := Option) (n+2) l slot = some ((index,gen),after))
    (hc : «WheelCore::check» after.wheel index gen = none) :
    «$block_LeaseCore::on_ack_1$fuel» (m := Option) (n+3) l slot =
      «$block_LeaseCore::on_ack_7$fuel» (m := Option) (n+2) index after := by
  simp only [«$block_LeaseCore::on_ack_1$fuel», hr, option_bind_some, hc]

theorem nonwrapped_arc (n : Nat) (l : LeaseCore) (hole j tag pn home : UInt64)
    (removed : UInt64 × UInt64) :
    «$block_LeaseCore::remove_at_7$fuel» (m := Option) (n+3) hole j tag pn home removed l =
      «$block_LeaseCore::remove_at_9$fuel» (m := Option) n hole j tag pn removed l
        (decide (hole < home ∧ home ≤ j)) := by
  by_cases h : hole < home <;>
    simp only [«$block_LeaseCore::remove_at_7$fuel», «$block_LeaseCore::remove_at_10$fuel»,
      «$block_LeaseCore::remove_at_11$fuel», «$block_LeaseCore::remove_at_12$fuel»,
      h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, true_and, false_and]

theorem wrapped_arc (n : Nat) (l : LeaseCore) (hole j tag pn home : UInt64)
    (removed : UInt64 × UInt64) :
    «$block_LeaseCore::remove_at_8$fuel» (m := Option) (n+3) hole j tag pn home removed l =
      «$block_LeaseCore::remove_at_9$fuel» (m := Option) n hole j tag pn removed l
        (decide (hole < home ∨ home ≤ j)) := by
  by_cases h : hole < home <;>
    simp only [«$block_LeaseCore::remove_at_8$fuel», «$block_LeaseCore::remove_at_13$fuel»,
      «$block_LeaseCore::remove_at_14$fuel», «$block_LeaseCore::remove_at_15$fuel»,
      h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, true_or, false_or]

theorem ack_release (n : Nat) (l : LeaseCore) (index : UInt64) :
    «$block_LeaseCore::on_ack_7$fuel» (m := Option) (n+2) index l =
      some (Except.ok index, {l with wheel := («WheelCore::release» («WheelCore::unlink» l.wheel index).2 index).2}) := by
  rw [release_state]
  rfl
#print axioms slot_write
#print axioms release_state
#print axioms foreign_handle
#print axioms unlinked_handle
#print axioms live_handle
#print axioms stale_generation
#print axioms remove_begin
#print axioms shift_slot
#print axioms keep_slot
#print axioms ack_absent
#print axioms ack_stale
#print axioms ack_live
#print axioms nonwrapped_arc
#print axioms wrapped_arc
#print axioms ack_release
end LeaseAckProof
