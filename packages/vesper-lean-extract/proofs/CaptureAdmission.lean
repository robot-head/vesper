import TableExtract
open Vesper
namespace CaptureAdmission
set_option linter.unusedSimpArgs false

def clearRows (a : Ast) (cs : Array ReapCapture) (c : ReapCapture) (place : UInt32) (i : UInt64) : Nat → Bool
  | 0 => true
  | n+1 => match cs[i.toNat]? with
      | Option.none => clearRows a cs c place (i+1) n
      | some prior =>
        if reap_conflict c prior Vesper.none (reap_places a place prior.place) then false
        else clearRows a cs c place (i+1) n

theorem loop_exact (a : Ast) (cs : Array ReapCapture) (c : ReapCapture) (place : UInt32)
    (i bound : UInt64) (n extra : Nat) (h : i.toNat + n = bound.toNat) (hb : bound.toNat ≤ cs.size) :
    «$block_capture_place_8$fuel» (m := Option) (extra+2+7*n) i bound c a cs place =
      some (if clearRows a cs c place i n then (true,cs.push c) else (false,cs)) := by
  induction n generalizing i with
  | zero =>
    have hge : ¬ i < bound := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    simp [clearRows, «$block_capture_place_8$fuel», hge]
  | succ n ih =>
    have hlt : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hnext : (i+1).toNat + n = bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [show (1 : UInt64).toNat = 1 by rfl]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2^64)]
      omega
    rw [show extra+2+7*(n+1) = (extra+2+7*n)+7 by omega]
    simp [«$block_capture_place_8$fuel», hlt, «$block_capture_place_9$fuel», clearRows]
    split
    · rename_i prior hget
      cases hc : reap_conflict c prior Vesper.none (reap_places a place prior.place)
      · simp [hc, hget, «$block_capture_place_12$fuel», «$block_capture_place_15$fuel»,
          «$block_capture_place_16$fuel», «$block_capture_place_11$fuel», «$block_capture_place_18$fuel»]
        exact ih (i+1) hnext
      · simp [hc, hget, «$block_capture_place_12$fuel»]
    · rename_i hget
      have hi : i.toNat < cs.size := by omega
      simp [Array.getElem?_eq_getElem hi] at hget

def current (q : ParamNode) (owner place : UInt32) : ReapCapture :=
  ⟨q.name, owner, place, q.pass != 0⟩

theorem entry_exact (a : Ast) (cs : Array ReapCapture) (before : UInt64)
    (q : ParamNode) (place owner : UInt32) (extra : Nat)
    (hb : before.toNat ≤ cs.size)
    (hn : place = Vesper.none → owner = q.name)
    (hr : place ≠ Vesper.none → «root$fuel» (m := Option) (extra + 5 + 7*before.toNat) a place = some owner) :
    «capture_place$fuel» (m := Option) (extra+8+7*before.toNat) a cs before q place =
      some (if owner = Vesper.none then (false,cs)
            else if clearRows a cs (current q owner place) place 0 before.toNat
              then (true, cs.push (current q owner place)) else (false,cs)) := by
  rw [show extra+8+7*before.toNat = (extra+2+7*before.toNat)+6 by omega]
  by_cases hp : place = Vesper.none
  · have ho := hn hp
    by_cases hm : owner = Vesper.none
    · simp [«capture_place$fuel», hp, ← ho, hm]
    · simp [«capture_place$fuel», hp, ← ho, hm, current]
      simpa [current, ← ho] using loop_exact a cs (current q owner Vesper.none) Vesper.none 0 before before.toNat extra (by simp) hb
  · have hroot := hr hp
    by_cases hm : owner = Vesper.none
    · simp [«capture_place$fuel», hp, show extra + 2 + 7 * before.toNat + 3 = extra+5+7*before.toNat by omega, hroot, hm]
    · simp [«capture_place$fuel», hp, show extra + 2 + 7 * before.toNat + 3 = extra+5+7*before.toNat by omega, hroot, hm, current]
      exact loop_exact a cs (current q owner place) place 0 before before.toNat extra (by simp) hb

theorem clearRows_iff (a : Ast) (cs : Array ReapCapture) (c : ReapCapture) (place : UInt32)
    (i : UInt64) (n : Nat) (hb : i.toNat + n < 2^64) :
    clearRows a cs c place i n = true ↔
      ∀ j < n, ∀ prior, cs[i.toNat+j]? = some prior →
        reap_conflict c prior Vesper.none (reap_places a place prior.place) = false := by
  induction n generalizing i with
  | zero => simp [clearRows]
  | succ n ih =>
    have hnext : (i+1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      simp only [show (1 : UInt64).toNat = 1 by rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hs := ih (i+1) (by omega)
    cases hrow : cs[i.toNat]? with
    | none =>
      simp [clearRows, hrow, hs, hnext]
      constructor
      · intro h j hj p hp
        cases j with
        | zero => simp [hrow] at hp
        | succ j =>
          exact h j (by omega) p (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
      · intro h j hj p hp
        exact h (j+1) (by omega) p (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    | some row =>
      simp [clearRows, hrow, hs, hnext]
      constructor
      · intro h j hj p hp
        cases j with
        | zero =>
          simp [hrow] at hp
          simpa [← hp] using h.1
        | succ j =>
          exact h.2 j (by omega) p (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
      · intro h
        refine ⟨h 0 (by omega) row (by simpa using hrow), ?_⟩
        intro j hj p hp
        exact h (j+1) (by omega) p (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)

end CaptureAdmission
#print axioms CaptureAdmission.clearRows_iff
#print axioms CaptureAdmission.loop_exact
#print axioms CaptureAdmission.entry_exact

