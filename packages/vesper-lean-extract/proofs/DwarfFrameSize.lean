import FrameSizeExtract
open Vesper
namespace FrameSize
set_option linter.unusedSimpArgs false

def low (v : UInt64) : UInt8 := UInt8.ofInt (Int.ofNat (v &&& 127).toNat)
theorem low_nat (v : UInt64) : (low v).toNat = v.toNat % 128 := by
  have h : (v &&& 127).toNat = v.toNat % 128 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7
  simp [low, UInt8.ofInt, h]
  omega

theorem cont_nat (v : UInt64) : (low v ||| 128).toNat = v.toNat % 128 + 128 := by
  rw [UInt8.toNat_or, low_nat]
  exact Nat.or_two_pow_eq_add_of_lt (n := 7) (Nat.mod_lt _ (by decide))

theorem shr_nat (v : UInt64) : (wrapping_shr_u64 v 7).toNat = v.toNat / 128 := by
  simp [wrapping_shr_u64, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hm : ((144115188075855872 : UInt64) - 1).toNat = 2^57-1 := by decide
  rw [hm]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^57 ∣ 2^64)]
  rw [Nat.shiftLeft_eq]
  simp
  have h := v.toNat_lt
  omega

def digits : Nat → UInt64 → Array UInt8
  | 0, _ => #[]
  | n+1, v => if wrapping_shr_u64 v 7 = 0 then #[low v]
    else #[low v ||| 128] ++ digits n (wrapping_shr_u64 v 7)

theorem emit_loop (n extra : Nat) (v : UInt64) (buf : Array UInt8)
    (h : v.toNat < 128^(n+1)) :
    «$block_push_uleb_1$fuel» (m := Option) (extra+2+3*n) v buf =
        some ((),buf ++ digits (n+1) v) := by
  induction n generalizing v buf with
  | zero =>
    have hz : wrapping_shr_u64 v 7 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [shr_nat]
      simp at h
      simp [Nat.div_eq_of_lt h]
    rw [«$block_push_uleb_1$fuel»]
    simp [low, digits, hz]
  | succ n ih =>
    rw [show extra+2+3*(n+1) = (extra+2+3*n)+3 by omega]
    by_cases hz : wrapping_shr_u64 v 7 = 0
    · rw [«$block_push_uleb_1$fuel»]
      simp [low, digits, hz]
    · have hnext : (wrapping_shr_u64 v 7).toNat < 128^(n+1) := by
        rw [shr_nat, Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.pow_succ] at h
        exact h
      rw [«$block_push_uleb_1$fuel»]
      simp [hz, digits, low]
      rw [«$block_push_uleb_4$fuel»]
      try simp
      rw [«$block_push_uleb_5$fuel»]
      try simp
      have hh := ih (wrapping_shr_u64 v 7) (buf.push (low v ||| 128)) hnext
      exact hh

def decode : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat % 128 + 128 * decode bs

theorem digits_value (n : Nat) (v : UInt64) (h : v.toNat < 128^(n+1)) :
    decode (digits (n+1) v).toList = v.toNat := by
  induction n generalizing v with
  | zero =>
    have hz : wrapping_shr_u64 v 7 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [shr_nat]
      simp at h
      simp [Nat.div_eq_of_lt h]
    simp [digits, hz, decode, low_nat]
    simp at h
    exact h
  | succ n ih =>
    by_cases hz : wrapping_shr_u64 v 7 = 0
    · have hdiv : v.toNat / 128 = 0 := by simpa [hz] using (shr_nat v).symm
      simp [digits, hz, decode, low_nat]
      omega
    · have hnext : (wrapping_shr_u64 v 7).toNat < 128^(n+1) := by
        rw [shr_nat, Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.pow_succ] at h
        exact h
      have hv := ih (wrapping_shr_u64 v 7) hnext
      change decode (digits (n+1+1) v).toList = _
      rw [digits]
      simp only [hz, ite_false, Array.toList_append, List.singleton_append, decode, cont_nat]
      rw [hv, shr_nat]
      omega

theorem digits_length (n : Nat) (v : UInt64) :
    (digits (n+1) v).size ≤ n+1 ∧ 0 < (digits (n+1) v).size := by
  induction n generalizing v with
  | zero => simp [digits]; split <;> simp
  | succ n ih =>
    rw [digits]
    split
    · simp
    · have h := ih (wrapping_shr_u64 v 7)
      simp only [Array.size_append, Array.size_singleton]
      omega

theorem encoded_exact (extra : Nat) (v : UInt64) (buf : Array UInt8) :
    «push_uleb$fuel» (m := Option) (extra+31) buf v =
      some ((),buf ++ digits 10 v) := by
  have hv := v.toNat_lt
  have h : v.toNat < 128^10 := by omega
  rw [show extra+31 = (extra+2+3*9)+2 by omega]
  simp [«push_uleb$fuel»]
  exact emit_loop 9 extra v buf h

theorem encoded_value (v : UInt64) :
    decode (digits 10 v).toList = v.toNat := by
  have h := v.toNat_lt
  exact digits_value 9 v (by omega)

def finish (cfa : UInt64) (arm : Bool) : Option UInt64 :=
  let initial : UInt64 := if arm then 0 else 8
  if cfa < initial then Option.none else some (cfa - initial)

def accumulate (cfa : UInt64) (shift : UInt32) (byte : UInt8) : UInt64 :=
  cfa ||| wrapping_shl_u64 ((UInt64.ofInt (Int.ofNat byte.toNat)) &&& 127) shift

def scan (program : Array UInt8) (arm : Bool) : Nat → UInt64 → UInt64 → UInt32 → Option UInt64
  | 0, _, _, _ => Option.none
  | n+1, i, cfa, shift =>
    let byte := byte_at program i
    if shift = 63 ∧ byte > 1 then Option.none
    else
      let next := accumulate cfa shift byte
      if (byte &&& 128) = 0 then finish next arm
      else scan program arm n (i+1) next (shift+7)

theorem read_loop (program : Array UInt8) (arm : Bool) (extra n : Nat)
    (i bound : UInt64) (cfa : UInt64) (shift : UInt32)
    (h : i.toNat + n = bound.toNat) :
    «$block_frame_size_26$fuel» (m := Option) (extra+11+9*n) i bound cfa shift arm program =
      some (scan program arm n i cfa shift) := by
  induction n generalizing i cfa shift with
  | zero =>
    have hi : ¬ i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [«$block_frame_size_26$fuel»]
    simp [hi, scan]
  | succ n ih =>
    have hi : i < bound := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hnext : (i+1).toNat + n = bound.toNat := by
      rw [UInt64.toNat_add]
      have hb := bound.toNat_lt
      simp only [show (1 : UInt64).toNat = 1 by rfl]
      rw [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2^64)]
      omega
    rw [show extra+11+9*(n+1) = (extra+11+9*n)+9 by omega, «$block_frame_size_26$fuel»]
    simp [hi]
    rw [«$block_frame_size_27$fuel»]
    by_cases hs : shift = 63
    · simp [hs, scan]
      rw [«$block_frame_size_29$fuel», «$block_frame_size_31$fuel»]
      by_cases hb : byte_at program i > 1
      · simp [hb]
      · simp [hb]
        rw [«$block_frame_size_33$fuel», «$block_frame_size_34$fuel»]
        by_cases hc : (byte_at program i &&& 128) = 0
        · cases arm <;> simp [hc, accumulate, finish] <;> rw [show extra+11+9*n = (extra+9*n)+11 by omega] <;> split <;> rfl
        · simp [hc, accumulate]
          rw [«$block_frame_size_37$fuel», «$block_frame_size_38$fuel», «$block_frame_size_47$fuel»]
          exact ih (i+1) _ (63+7) hnext
    · simp [hs, scan]
      rw [«$block_frame_size_30$fuel», «$block_frame_size_31$fuel»]
      simp
      rw [«$block_frame_size_33$fuel», «$block_frame_size_34$fuel»]
      by_cases hc : (byte_at program i &&& 128) = 0
      · cases arm <;> simp [hc, accumulate, finish] <;> rw [show extra+11+9*n = (extra+9*n)+11 by omega] <;> split <;> rfl
      · simp [hc, accumulate]
        rw [«$block_frame_size_37$fuel», «$block_frame_size_38$fuel», «$block_frame_size_47$fuel»]
        exact ih (i+1) _ (shift+7) hnext

theorem entry_scan (program : Array UInt8) (arm : Bool) (extra n : Nat)
    (opcode : UInt64)
    (hn : program.size.toUInt64 ≠ 0)
    (ha : advance_bytes (byte_at program 0) = some opcode)
    (ho : opcode < program.size.toUInt64)
    (hc : byte_at program opcode = 14)
    (hb : (opcode+1).toNat+n = program.size.toUInt64.toNat) :
    «frame_size$fuel» (m := Option) (extra+24+9*n) program arm =
      some (scan program arm n (opcode+1) 0 0) := by
  rw [show extra+24+9*n = (extra+11+9*n)+13 by omega]
  simp [«frame_size$fuel», hn, ha]
  rw [«$block_frame_size_9$fuel»]
  simp [ho]
  rw [«$block_frame_size_11$fuel», «$block_frame_size_13$fuel»]
  simp [hc]
  exact read_loop program arm extra n (opcode+1) program.size.toUInt64 0 0 hb

theorem terminal_arm (cfa : UInt64) : finish cfa true = some cfa := by
  simp [finish]

theorem terminal_x86 (cfa : UInt64) : finish cfa false =
    if cfa < 8 then Option.none else some (cfa-8) := by
  rfl

theorem rejects_too_large (program : Array UInt8) (arm : Bool) (n : Nat)
    (i cfa : UInt64) (h : byte_at program i > 1) :
    scan program arm (n+1) i cfa 63 = Option.none := by
  simp [scan, h]

theorem frame_one_byte (cfa : UInt64) (arm : Bool) (h : cfa.toNat < 128) :
    «frame_size$fuel» (m := Option) 33 #[65,14,low cfa] arm = some (finish cfa arm) := by
  have hh := entry_scan #[65,14,low cfa] arm 0 1 1 (by simp) (by rfl) (by simp) (by rfl) (by simp)
  rw [show (33 : Nat) = 0+24+9*1 by decide]
  rw [hh]
  have hl : (low cfa).toNat = cfa.toNat := by rw [low_nat, Nat.mod_eq_of_lt h]
  have hc : (low cfa &&& 128) = 0 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, hl]
    have hc0 : cfa.toNat &&& 128 = 0 := by
      have hh : cfa.toNat &&& 128 < 2^7 := by
        rw [Nat.and_comm]
        exact Nat.and_lt_two_pow 128 h
      rw [← Nat.mod_eq_of_lt hh, Nat.and_mod_two_pow]
      simp
    simpa using hc0
  simp [scan, byte_at, accumulate, wrapping_shl_u64, hc]
  have hw : UInt64.ofInt ((low cfa).toNat : Int) = cfa := by
    apply UInt64.toNat_inj.mp
    rw [hl]
    simp [UInt64.ofInt]
    omega
  rw [hw]
  have hm : cfa &&& 127 = cfa := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) h
  rw [hm]

theorem advance_lengths (b : UInt8) :
    advance_bytes b = (if 64 < b ∧ b < 128 then some 1
      else if b = 2 then some 2 else if b = 3 then some 3
      else if b = 4 then some 5 else Option.none) := by
  simp [advance_bytes]
  by_cases h : 64 < b ∧ b < 128
  · simp [h.1, h.2]
  · by_cases h1 : 64 < b
    · have h2 : ¬ b < 128 := fun h2 => h ⟨h1,h2⟩
      simp [h, h1, h2]
      split <;> simp_all
    · simp [h, h1]
      split <;> simp_all

end FrameSize
#print axioms FrameSize.advance_lengths
#print axioms FrameSize.frame_one_byte
#print axioms FrameSize.entry_scan
#print axioms FrameSize.terminal_arm
#print axioms FrameSize.terminal_x86
#print axioms FrameSize.rejects_too_large
#print axioms FrameSize.read_loop
#print axioms FrameSize.low_nat
#print axioms FrameSize.cont_nat
#print axioms FrameSize.shr_nat
#print axioms FrameSize.digits_value
#print axioms FrameSize.digits_length
#print axioms FrameSize.encoded_exact
#print axioms FrameSize.encoded_value
#print axioms FrameSize.emit_loop
