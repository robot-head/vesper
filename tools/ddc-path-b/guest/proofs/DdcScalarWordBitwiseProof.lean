import ScalarWordBitwiseExtract

namespace Vesper.DdcScalarWordBitwiseProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev andOp : UInt32 := 7
abbrev orOp : UInt32 := 8
abbrev xorOp : UInt32 := 9
abbrev overflowFault : UInt32 := 2
abbrev runtimeFault : UInt32 := 3

theorem shift_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shr_u64 x n).toNat = x.toNat / 2^n.toNat := by
  have keep : n &&& 63 = n := by
    rw [← UInt32.toNat_inj, UInt32.toNat_and]
    change n.toNat &&& (2^6-1) = n.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases zero : n = 0
  · subst n
    simp [wrapping_shr_u64, Id.run, pure]
  · have positive : 0 < n.toNat := by
      rw [← UInt32.toNat_inj] at zero
      simp_all
      omega
    have rem : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hn
    have powPos : 0 < 2^(64-n.toNat) := Nat.two_pow_pos _
    have powLt : 2^(64-n.toNat) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have nPow : 1 < 2^n.toNat := Nat.one_lt_two_pow (by omega)
    have divLt : x.toNat / 2^n.toNat < 2^(64-n.toNat) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      rw [show 64 - n.toNat + n.toNat = 64 by omega]
      exact x.toNat_lt
    simp [wrapping_shr_u64, Id.run, pure, keep, zero, UInt64.toNat_and,
      UInt64.toNat_sub, UInt64.toNat_ofBitVec, rem]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt nPow, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt powLt]
    have maskEq : (18446744073709551615 + 2^(64-n.toNat)) % 18446744073709551616 =
        2^(64-n.toNat)-1 := by omega
    rw [maskEq, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
    have dvd : 2^(64-n.toNat) ∣ 18446744073709551616 := by
      change 2^(64-n.toNat) ∣ 2^64
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod_left, Nat.or_zero,
      Nat.mod_eq_of_lt divLt]

theorem cast32_nat (n : UInt64) (h : n.toNat < 2^32) :
    (UInt32.ofInt (Int.ofNat n.toNat)).toNat = n.toNat := by
  unfold UInt32.ofInt
  have hn : 0 ≤ Int.ofNat n.toNat := by
    change 0 ≤ (n.toNat : Int)
    omega
  have hlt : Int.ofNat n.toNat < 2^32 := by
    change (n.toNat : Int) < 4294967296
    omega
  rw [Int.emod_eq_of_lt hn hlt]
  simp [Nat.mod_eq_of_lt h]

theorem mask_nat (bits : UInt64) (hb : 0 < bits.toNat) (hb' : bits.toNat ≤ 64) :
    (mask_for bits).toNat = 2^bits.toNat - 1 := by
  have sub : (64 - bits).toNat = 64 - bits.toNat := by
    simp [UInt64.toNat_sub]
    omega
  have cast : (UInt32.ofInt (Int.ofNat (64-bits).toNat)).toNat = 64 - bits.toNat := by
    rw [cast32_nat]
    · exact sub
    · omega
  simp only [mask_for, «$block_mask_for_0», Id.run, Pure.pure]
  rw [shift_nat]
  · rw [cast]
    change (2^64-1) / 2^(64-bits.toNat) = 2^bits.toNat-1
    have hp : 0 < 2^(64-bits.toNat) := Nat.two_pow_pos _
    have product : 2^bits.toNat * 2^(64-bits.toNat) = 2^64 := by
      rw [← Nat.pow_add, show bits.toNat + (64-bits.toNat) = 64 by omega]
    have low : (2^bits.toNat-1)*2^(64-bits.toNat) ≤ 2^64-1 := by
      rw [Nat.sub_mul, product, Nat.one_mul]
      omega
    have high : 2^64-1 < 2^bits.toNat * 2^(64-bits.toNat) := by
      rw [product]
      omega
    have lo := (Nat.le_div_iff_mul_le hp).mpr low
    have hi := (Nat.div_lt_iff_lt_mul hp).mpr high
    omega
  · rw [cast]
    omega

def admitted (bits : UInt64) : Prop :=
  bits=1 ∨ bits=2 ∨ bits=4 ∨ bits=8 ∨ bits=16 ∨ bits=32 ∨ bits=64

def badWidth (bits : UInt64) : Prop :=
  bits=0 ∨ 64<bits ∨ bits &&& (bits-1) ≠ 0

theorem admitted_guard (bits : UInt64) (h : admitted bits) : ¬badWidth bits := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> unfold badWidth <;> decide

theorem finite_width_guard :
    ∀ n : Fin 65, ¬badWidth (UInt64.ofNat n.val) ↔ admitted (UInt64.ofNat n.val) := by
  unfold badWidth admitted
  decide

theorem guard_complete (bits : UInt64) :
    ¬badWidth bits ↔ admitted bits := by
  constructor
  · intro h
    have hlt : bits.toNat < 65 := by
      unfold badWidth at h
      have hb : ¬ (64 : UInt64) < bits := by
        intro h'
        exact h (Or.inr (Or.inl h'))
      rw [UInt64.lt_iff_toNat_lt] at hb
      change ¬ 64 < bits.toNat at hb
      omega
    have e : UInt64.ofNat bits.toNat = bits := by
      rw [← UInt64.toNat_inj,UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt bits.toNat_lt
    have he := finite_width_guard ⟨bits.toNat,hlt⟩
    change (¬badWidth (UInt64.ofNat bits.toNat) ↔ admitted (UInt64.ofNat bits.toNat)) at he
    rw [e] at he
    exact he.mp h
  · exact admitted_guard bits

theorem width_bounds (bits : UInt64) (h : admitted bits) :
    0 < bits.toNat ∧ bits.toNat ≤ 64 := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> decide

def W (bits : UInt64) : Nat := 2^bits.toNat
def H (bits : UInt64) : Nat := 2^(bits.toNat-1)

theorem width_powers (bits : UInt64) (h : admitted bits) :
    0 < H bits ∧ W bits=2*H bits ∧ W bits ≤ M ∧ W bits ∣ M := by
  rcases h with h|h|h|h|h|h|h <;> subst bits <;> decide

def narrowed (bits raw : UInt64) : UInt64 := raw &&& mask_for bits

theorem narrow_rank (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat = raw.toNat % W bits := by
  obtain ⟨hb,hb'⟩ := width_bounds bits h
  unfold narrowed W
  rw [UInt64.toNat_and,mask_nat bits hb hb',Nat.and_two_pow_sub_one_eq_mod]

theorem narrow_bound (bits raw : UInt64) (h : admitted bits) :
    (narrowed bits raw).toNat < W bits := by
  rw [narrow_rank bits raw h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem invalid_word (op mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : badWidth bits) :
    word op mode bits sign lhs rhs fault = (0,runtimeFault) := by
  unfold badWidth at h
  rcases h with h|h|h <;> simp [word,runtimeFault,h,Id.run,pure] <;>
    (repeat' split) <;> simp_all


theorem narrow_id (bits raw : UInt64) (h : admitted bits) (hr : raw.toNat < W bits) :
    narrowed bits raw = raw := by
  rw [←UInt64.toNat_inj,narrow_rank bits raw h,Nat.mod_eq_of_lt hr]

theorem narrow_idempotent (bits raw : UInt64) (h : admitted bits) :
    narrowed bits (narrowed bits raw)=narrowed bits raw :=
  narrow_id bits _ h (narrow_bound bits raw h)

theorem and_route (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word andOp mode bits sign lhs rhs fault =
      (narrowed bits lhs &&& narrowed bits rhs,fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits≠0 := fun e => hg (Or.inl e)
  have h64 : ¬(64 : UInt64)<bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : sign <;>
    simp [word,andOp,narrowed,Id.run,pure,h0,h64,hm,sg] <;>
    (repeat' split) <;> simp_all

theorem and_rank (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word andOp mode bits sign lhs rhs fault).1.toNat=(lhs.toNat &&& rhs.toNat)%W bits ∧
      (word andOp mode bits sign lhs rhs fault).2=fault := by
  rw [and_route mode bits sign lhs rhs fault h]
  refine ⟨?_,rfl⟩
  change (narrowed bits lhs &&& narrowed bits rhs).toNat=_
  rw [UInt64.toNat_and,narrow_rank bits lhs h,narrow_rank bits rhs h]
  unfold W
  rw [←Nat.and_mod_two_pow]

theorem and_bound (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word andOp mode bits sign lhs rhs fault).1.toNat<W bits := by
  rw [(and_rank mode bits sign lhs rhs fault h).1]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem and_bit (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (i : Nat) (h : admitted bits) :
    ((word andOp mode bits sign lhs rhs fault).1.toNat).testBit i =
      if i<bits.toNat then (lhs.toNat.testBit i && rhs.toNat.testBit i) else false := by
  rw [(and_rank mode bits sign lhs rhs fault h).1]
  unfold W
  rw [Nat.testBit_mod_two_pow,Nat.testBit_and]
  by_cases hi : i<bits.toNat <;> simp [hi]

theorem and_mode_sign_independent (mode1 mode2 : UInt32) (bits : UInt64)
    (s1 s2 : Bool) (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word andOp mode1 bits s1 lhs rhs fault = word andOp mode2 bits s2 lhs rhs fault := by
  rw [and_route mode1 bits s1 lhs rhs fault h,and_route mode2 bits s2 lhs rhs fault h]

theorem and_commutative (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word andOp mode bits sign lhs rhs fault = word andOp mode bits sign rhs lhs fault := by
  rw [and_route mode bits sign lhs rhs fault h,and_route mode bits sign rhs lhs fault h,
    UInt64.and_comm (narrowed bits lhs) (narrowed bits rhs)]

theorem or_route (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word orOp mode bits sign lhs rhs fault =
      (narrowed bits lhs ||| narrowed bits rhs,fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits≠0 := fun e => hg (Or.inl e)
  have h64 : ¬(64 : UInt64)<bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : sign <;>
    simp [word,orOp,narrowed,Id.run,pure,h0,h64,hm,sg] <;>
    (repeat' split) <;> simp_all

theorem or_rank (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word orOp mode bits sign lhs rhs fault).1.toNat=(lhs.toNat ||| rhs.toNat)%W bits ∧
      (word orOp mode bits sign lhs rhs fault).2=fault := by
  rw [or_route mode bits sign lhs rhs fault h]
  refine ⟨?_,rfl⟩
  change (narrowed bits lhs ||| narrowed bits rhs).toNat=_
  rw [UInt64.toNat_or,narrow_rank bits lhs h,narrow_rank bits rhs h]
  unfold W
  rw [←Nat.or_mod_two_pow]

theorem or_bound (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word orOp mode bits sign lhs rhs fault).1.toNat<W bits := by
  rw [(or_rank mode bits sign lhs rhs fault h).1]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem or_bit (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (i : Nat) (h : admitted bits) :
    ((word orOp mode bits sign lhs rhs fault).1.toNat).testBit i =
      if i<bits.toNat then (lhs.toNat.testBit i || rhs.toNat.testBit i) else false := by
  rw [(or_rank mode bits sign lhs rhs fault h).1]
  unfold W
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or]
  by_cases hi : i<bits.toNat <;> simp [hi]

theorem or_mode_sign_independent (mode1 mode2 : UInt32) (bits : UInt64)
    (s1 s2 : Bool) (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word orOp mode1 bits s1 lhs rhs fault = word orOp mode2 bits s2 lhs rhs fault := by
  rw [or_route mode1 bits s1 lhs rhs fault h,or_route mode2 bits s2 lhs rhs fault h]

theorem or_commutative (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word orOp mode bits sign lhs rhs fault = word orOp mode bits sign rhs lhs fault := by
  rw [or_route mode bits sign lhs rhs fault h,or_route mode bits sign rhs lhs fault h,
    UInt64.or_comm (narrowed bits lhs) (narrowed bits rhs)]

theorem xor_route (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word xorOp mode bits sign lhs rhs fault =
      (narrowed bits lhs ^^^ narrowed bits rhs,fault) := by
  have hg := admitted_guard bits h
  unfold badWidth at hg
  have h0 : bits≠0 := fun e => hg (Or.inl e)
  have h64 : ¬(64 : UInt64)<bits := fun e => hg (Or.inr (Or.inl e))
  have hm : bits &&& (bits-1)=0 := by
    by_cases e : bits &&& (bits-1)=0
    · exact e
    · exact False.elim (hg (Or.inr (Or.inr e)))
  cases sg : sign <;>
    simp [word,xorOp,narrowed,Id.run,pure,h0,h64,hm,sg] <;>
    (repeat' split) <;> simp_all

theorem xor_rank (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word xorOp mode bits sign lhs rhs fault).1.toNat=(lhs.toNat ^^^ rhs.toNat)%W bits ∧
      (word xorOp mode bits sign lhs rhs fault).2=fault := by
  rw [xor_route mode bits sign lhs rhs fault h]
  refine ⟨?_,rfl⟩
  change (narrowed bits lhs ^^^ narrowed bits rhs).toNat=_
  rw [UInt64.toNat_xor,narrow_rank bits lhs h,narrow_rank bits rhs h]
  unfold W
  rw [←Nat.xor_mod_two_pow]

theorem xor_bound (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    (word xorOp mode bits sign lhs rhs fault).1.toNat<W bits := by
  rw [(xor_rank mode bits sign lhs rhs fault h).1]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem xor_bit (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (i : Nat) (h : admitted bits) :
    ((word xorOp mode bits sign lhs rhs fault).1.toNat).testBit i =
      if i<bits.toNat then (lhs.toNat.testBit i ^^ rhs.toNat.testBit i) else false := by
  rw [(xor_rank mode bits sign lhs rhs fault h).1]
  unfold W
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor]
  by_cases hi : i<bits.toNat <;> simp [hi]

theorem xor_mode_sign_independent (mode1 mode2 : UInt32) (bits : UInt64)
    (s1 s2 : Bool) (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word xorOp mode1 bits s1 lhs rhs fault = word xorOp mode2 bits s2 lhs rhs fault := by
  rw [xor_route mode1 bits s1 lhs rhs fault h,xor_route mode2 bits s2 lhs rhs fault h]

theorem xor_commutative (mode : UInt32) (bits : UInt64) (sign : Bool)
    (lhs rhs : UInt64) (fault : UInt32) (h : admitted bits) :
    word xorOp mode bits sign lhs rhs fault = word xorOp mode bits sign rhs lhs fault := by
  rw [xor_route mode bits sign lhs rhs fault h,xor_route mode bits sign rhs lhs fault h,
    UInt64.xor_comm (narrowed bits lhs) (narrowed bits rhs)]

theorem and_idempotent (mode : UInt32) (bits : UInt64) (s : Bool)
    (a : UInt64) (fault : UInt32) (h : admitted bits) :
    word andOp mode bits s a a fault=(narrowed bits a,fault) := by
  rw [and_route mode bits s a a fault h,UInt64.and_self]

theorem or_idempotent (mode : UInt32) (bits : UInt64) (s : Bool)
    (a : UInt64) (fault : UInt32) (h : admitted bits) :
    word orOp mode bits s a a fault=(narrowed bits a,fault) := by
  rw [or_route mode bits s a a fault h,UInt64.or_self]

theorem xor_self_zero (mode : UInt32) (bits : UInt64) (s : Bool)
    (a : UInt64) (fault : UInt32) (h : admitted bits) :
    word xorOp mode bits s a a fault=(0,fault) := by
  rw [xor_route mode bits s a a fault h,UInt64.xor_self]

-- Two actual guest XOR calls recover the narrowed operand, irrespective of
-- the two mode/sign selections; the exact fault is threaded unchanged.
theorem xor_round_trip (mode1 mode2 : UInt32) (bits : UInt64) (s1 s2 : Bool)
    (a b : UInt64) (fault : UInt32) (h : admitted bits) :
    let first := word xorOp mode1 bits s1 a b fault
    word xorOp mode2 bits s2 first.1 b first.2=(narrowed bits a,fault) := by
  have hb := xor_bound mode1 bits s1 a b fault h
  rw [xor_route mode1 bits s1 a b fault h] at hb
  try dsimp only at hb
  rw [xor_route mode1 bits s1 a b fault h]
  try dsimp only
  rw [xor_route mode2 bits s2 _ b fault h,narrow_id bits _ h hb,UInt64.xor_assoc,
    UInt64.xor_self,UInt64.xor_zero]

-- Absorption is a statement about the actual two-call guest path, not an
-- assumption about a modeled bitwise implementation.
theorem and_or_absorption (mode1 mode2 : UInt32) (bits : UInt64) (s1 s2 : Bool)
    (a b : UInt64) (fault : UInt32) (h : admitted bits) :
    let first := word orOp mode1 bits s1 a b fault
    word andOp mode2 bits s2 a first.1 first.2=(narrowed bits a,fault) := by
  have hb := or_bound mode1 bits s1 a b fault h
  rw [or_route mode1 bits s1 a b fault h] at hb
  try dsimp only at hb
  rw [or_route mode1 bits s1 a b fault h]
  try dsimp only
  rw [and_route mode2 bits s2 a _ fault h,narrow_id bits _ h hb]
  congr 1
  rw [←UInt64.toNat_inj,UInt64.toNat_and,UInt64.toNat_or]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_or]
  cases (narrowed bits a).toNat.testBit i <;> simp

-- Actual emitted scalar bitwise controls.
example : word 7 0 1 false 0 1 7 = (0,7) := by decide
example : word 7 0 1 true 0 1 7 = (0,7) := by decide
example : word 7 1 1 false 0 1 7 = (0,7) := by decide
example : word 7 1 1 true 0 1 7 = (0,7) := by decide
example : word 7 2 1 false 0 1 7 = (0,7) := by decide
example : word 7 2 1 true 0 1 7 = (0,7) := by decide
example : word 8 0 1 false 0 1 7 = (1,7) := by decide
example : word 8 0 1 true 0 1 7 = (1,7) := by decide
example : word 8 1 1 false 0 1 7 = (1,7) := by decide
example : word 8 1 1 true 0 1 7 = (1,7) := by decide
example : word 8 2 1 false 0 1 7 = (1,7) := by decide
example : word 8 2 1 true 0 1 7 = (1,7) := by decide
example : word 9 0 1 false 0 1 7 = (1,7) := by decide
example : word 9 0 1 true 0 1 7 = (1,7) := by decide
example : word 9 1 1 false 0 1 7 = (1,7) := by decide
example : word 9 1 1 true 0 1 7 = (1,7) := by decide
example : word 9 2 1 false 0 1 7 = (1,7) := by decide
example : word 9 2 1 true 0 1 7 = (1,7) := by decide
example : word 7 0 1 false 1 1 7 = (1,7) := by decide
example : word 7 0 1 true 1 1 7 = (1,7) := by decide
example : word 7 1 1 false 1 1 7 = (1,7) := by decide
example : word 7 1 1 true 1 1 7 = (1,7) := by decide
example : word 7 2 1 false 1 1 7 = (1,7) := by decide
example : word 7 2 1 true 1 1 7 = (1,7) := by decide
example : word 8 0 1 false 1 1 7 = (1,7) := by decide
example : word 8 0 1 true 1 1 7 = (1,7) := by decide
example : word 8 1 1 false 1 1 7 = (1,7) := by decide
example : word 8 1 1 true 1 1 7 = (1,7) := by decide
example : word 8 2 1 false 1 1 7 = (1,7) := by decide
example : word 8 2 1 true 1 1 7 = (1,7) := by decide
example : word 9 0 1 false 1 1 7 = (0,7) := by decide
example : word 9 0 1 true 1 1 7 = (0,7) := by decide
example : word 9 1 1 false 1 1 7 = (0,7) := by decide
example : word 9 1 1 true 1 1 7 = (0,7) := by decide
example : word 9 2 1 false 1 1 7 = (0,7) := by decide
example : word 9 2 1 true 1 1 7 = (0,7) := by decide
example : word 7 0 1 false 1 0 7 = (0,7) := by decide
example : word 7 0 1 true 1 0 7 = (0,7) := by decide
example : word 7 1 1 false 1 0 7 = (0,7) := by decide
example : word 7 1 1 true 1 0 7 = (0,7) := by decide
example : word 7 2 1 false 1 0 7 = (0,7) := by decide
example : word 7 2 1 true 1 0 7 = (0,7) := by decide
example : word 8 0 1 false 1 0 7 = (1,7) := by decide
example : word 8 0 1 true 1 0 7 = (1,7) := by decide
example : word 8 1 1 false 1 0 7 = (1,7) := by decide
example : word 8 1 1 true 1 0 7 = (1,7) := by decide
example : word 8 2 1 false 1 0 7 = (1,7) := by decide
example : word 8 2 1 true 1 0 7 = (1,7) := by decide
example : word 9 0 1 false 1 0 7 = (1,7) := by decide
example : word 9 0 1 true 1 0 7 = (1,7) := by decide
example : word 9 1 1 false 1 0 7 = (1,7) := by decide
example : word 9 1 1 true 1 0 7 = (1,7) := by decide
example : word 9 2 1 false 1 0 7 = (1,7) := by decide
example : word 9 2 1 true 1 0 7 = (1,7) := by decide
example : word 7 0 1 false 3 5 7 = (1,7) := by decide
example : word 7 0 1 true 3 5 7 = (1,7) := by decide
example : word 7 1 1 false 3 5 7 = (1,7) := by decide
example : word 7 1 1 true 3 5 7 = (1,7) := by decide
example : word 7 2 1 false 3 5 7 = (1,7) := by decide
example : word 7 2 1 true 3 5 7 = (1,7) := by decide
example : word 8 0 1 false 3 5 7 = (1,7) := by decide
example : word 8 0 1 true 3 5 7 = (1,7) := by decide
example : word 8 1 1 false 3 5 7 = (1,7) := by decide
example : word 8 1 1 true 3 5 7 = (1,7) := by decide
example : word 8 2 1 false 3 5 7 = (1,7) := by decide
example : word 8 2 1 true 3 5 7 = (1,7) := by decide
example : word 9 0 1 false 3 5 7 = (0,7) := by decide
example : word 9 0 1 true 3 5 7 = (0,7) := by decide
example : word 9 1 1 false 3 5 7 = (0,7) := by decide
example : word 9 1 1 true 3 5 7 = (0,7) := by decide
example : word 9 2 1 false 3 5 7 = (0,7) := by decide
example : word 9 2 1 true 3 5 7 = (0,7) := by decide
example : word 7 0 1 false 5 5 7 = (1,7) := by decide
example : word 7 0 1 true 5 5 7 = (1,7) := by decide
example : word 7 1 1 false 5 5 7 = (1,7) := by decide
example : word 7 1 1 true 5 5 7 = (1,7) := by decide
example : word 7 2 1 false 5 5 7 = (1,7) := by decide
example : word 7 2 1 true 5 5 7 = (1,7) := by decide
example : word 8 0 1 false 5 5 7 = (1,7) := by decide
example : word 8 0 1 true 5 5 7 = (1,7) := by decide
example : word 8 1 1 false 5 5 7 = (1,7) := by decide
example : word 8 1 1 true 5 5 7 = (1,7) := by decide
example : word 8 2 1 false 5 5 7 = (1,7) := by decide
example : word 8 2 1 true 5 5 7 = (1,7) := by decide
example : word 9 0 1 false 5 5 7 = (0,7) := by decide
example : word 9 0 1 true 5 5 7 = (0,7) := by decide
example : word 9 1 1 false 5 5 7 = (0,7) := by decide
example : word 9 1 1 true 5 5 7 = (0,7) := by decide
example : word 9 2 1 false 5 5 7 = (0,7) := by decide
example : word 9 2 1 true 5 5 7 = (0,7) := by decide
example : word 7 0 1 false 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 7 0 1 true 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 7 1 1 false 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 7 1 1 true 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 7 2 1 false 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 7 2 1 true 18446744073709551615 12297829382473034410 7 = (0,7) := by decide
example : word 8 0 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 8 0 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 8 1 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 8 1 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 8 2 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 8 2 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 0 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 0 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 1 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 1 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 2 1 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 2 1 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 7 0 2 false 0 3 7 = (0,7) := by decide
example : word 7 0 2 true 0 3 7 = (0,7) := by decide
example : word 7 1 2 false 0 3 7 = (0,7) := by decide
example : word 7 1 2 true 0 3 7 = (0,7) := by decide
example : word 7 2 2 false 0 3 7 = (0,7) := by decide
example : word 7 2 2 true 0 3 7 = (0,7) := by decide
example : word 8 0 2 false 0 3 7 = (3,7) := by decide
example : word 8 0 2 true 0 3 7 = (3,7) := by decide
example : word 8 1 2 false 0 3 7 = (3,7) := by decide
example : word 8 1 2 true 0 3 7 = (3,7) := by decide
example : word 8 2 2 false 0 3 7 = (3,7) := by decide
example : word 8 2 2 true 0 3 7 = (3,7) := by decide
example : word 9 0 2 false 0 3 7 = (3,7) := by decide
example : word 9 0 2 true 0 3 7 = (3,7) := by decide
example : word 9 1 2 false 0 3 7 = (3,7) := by decide
example : word 9 1 2 true 0 3 7 = (3,7) := by decide
example : word 9 2 2 false 0 3 7 = (3,7) := by decide
example : word 9 2 2 true 0 3 7 = (3,7) := by decide
example : word 7 0 2 false 3 3 7 = (3,7) := by decide
example : word 7 0 2 true 3 3 7 = (3,7) := by decide
example : word 7 1 2 false 3 3 7 = (3,7) := by decide
example : word 7 1 2 true 3 3 7 = (3,7) := by decide
example : word 7 2 2 false 3 3 7 = (3,7) := by decide
example : word 7 2 2 true 3 3 7 = (3,7) := by decide
example : word 8 0 2 false 3 3 7 = (3,7) := by decide
example : word 8 0 2 true 3 3 7 = (3,7) := by decide
example : word 8 1 2 false 3 3 7 = (3,7) := by decide
example : word 8 1 2 true 3 3 7 = (3,7) := by decide
example : word 8 2 2 false 3 3 7 = (3,7) := by decide
example : word 8 2 2 true 3 3 7 = (3,7) := by decide
example : word 9 0 2 false 3 3 7 = (0,7) := by decide
example : word 9 0 2 true 3 3 7 = (0,7) := by decide
example : word 9 1 2 false 3 3 7 = (0,7) := by decide
example : word 9 1 2 true 3 3 7 = (0,7) := by decide
example : word 9 2 2 false 3 3 7 = (0,7) := by decide
example : word 9 2 2 true 3 3 7 = (0,7) := by decide
example : word 7 0 2 false 2 1 7 = (0,7) := by decide
example : word 7 0 2 true 2 1 7 = (0,7) := by decide
example : word 7 1 2 false 2 1 7 = (0,7) := by decide
example : word 7 1 2 true 2 1 7 = (0,7) := by decide
example : word 7 2 2 false 2 1 7 = (0,7) := by decide
example : word 7 2 2 true 2 1 7 = (0,7) := by decide
example : word 8 0 2 false 2 1 7 = (3,7) := by decide
example : word 8 0 2 true 2 1 7 = (3,7) := by decide
example : word 8 1 2 false 2 1 7 = (3,7) := by decide
example : word 8 1 2 true 2 1 7 = (3,7) := by decide
example : word 8 2 2 false 2 1 7 = (3,7) := by decide
example : word 8 2 2 true 2 1 7 = (3,7) := by decide
example : word 9 0 2 false 2 1 7 = (3,7) := by decide
example : word 9 0 2 true 2 1 7 = (3,7) := by decide
example : word 9 1 2 false 2 1 7 = (3,7) := by decide
example : word 9 1 2 true 2 1 7 = (3,7) := by decide
example : word 9 2 2 false 2 1 7 = (3,7) := by decide
example : word 9 2 2 true 2 1 7 = (3,7) := by decide
example : word 7 0 2 false 3 5 7 = (1,7) := by decide
example : word 7 0 2 true 3 5 7 = (1,7) := by decide
example : word 7 1 2 false 3 5 7 = (1,7) := by decide
example : word 7 1 2 true 3 5 7 = (1,7) := by decide
example : word 7 2 2 false 3 5 7 = (1,7) := by decide
example : word 7 2 2 true 3 5 7 = (1,7) := by decide
example : word 8 0 2 false 3 5 7 = (3,7) := by decide
example : word 8 0 2 true 3 5 7 = (3,7) := by decide
example : word 8 1 2 false 3 5 7 = (3,7) := by decide
example : word 8 1 2 true 3 5 7 = (3,7) := by decide
example : word 8 2 2 false 3 5 7 = (3,7) := by decide
example : word 8 2 2 true 3 5 7 = (3,7) := by decide
example : word 9 0 2 false 3 5 7 = (2,7) := by decide
example : word 9 0 2 true 3 5 7 = (2,7) := by decide
example : word 9 1 2 false 3 5 7 = (2,7) := by decide
example : word 9 1 2 true 3 5 7 = (2,7) := by decide
example : word 9 2 2 false 3 5 7 = (2,7) := by decide
example : word 9 2 2 true 3 5 7 = (2,7) := by decide
example : word 7 0 2 false 1 2 7 = (0,7) := by decide
example : word 7 0 2 true 1 2 7 = (0,7) := by decide
example : word 7 1 2 false 1 2 7 = (0,7) := by decide
example : word 7 1 2 true 1 2 7 = (0,7) := by decide
example : word 7 2 2 false 1 2 7 = (0,7) := by decide
example : word 7 2 2 true 1 2 7 = (0,7) := by decide
example : word 8 0 2 false 1 2 7 = (3,7) := by decide
example : word 8 0 2 true 1 2 7 = (3,7) := by decide
example : word 8 1 2 false 1 2 7 = (3,7) := by decide
example : word 8 1 2 true 1 2 7 = (3,7) := by decide
example : word 8 2 2 false 1 2 7 = (3,7) := by decide
example : word 8 2 2 true 1 2 7 = (3,7) := by decide
example : word 9 0 2 false 1 2 7 = (3,7) := by decide
example : word 9 0 2 true 1 2 7 = (3,7) := by decide
example : word 9 1 2 false 1 2 7 = (3,7) := by decide
example : word 9 1 2 true 1 2 7 = (3,7) := by decide
example : word 9 2 2 false 1 2 7 = (3,7) := by decide
example : word 9 2 2 true 1 2 7 = (3,7) := by decide
example : word 7 0 2 false 7 5 7 = (1,7) := by decide
example : word 7 0 2 true 7 5 7 = (1,7) := by decide
example : word 7 1 2 false 7 5 7 = (1,7) := by decide
example : word 7 1 2 true 7 5 7 = (1,7) := by decide
example : word 7 2 2 false 7 5 7 = (1,7) := by decide
example : word 7 2 2 true 7 5 7 = (1,7) := by decide
example : word 8 0 2 false 7 5 7 = (3,7) := by decide
example : word 8 0 2 true 7 5 7 = (3,7) := by decide
example : word 8 1 2 false 7 5 7 = (3,7) := by decide
example : word 8 1 2 true 7 5 7 = (3,7) := by decide
example : word 8 2 2 false 7 5 7 = (3,7) := by decide
example : word 8 2 2 true 7 5 7 = (3,7) := by decide
example : word 9 0 2 false 7 5 7 = (2,7) := by decide
example : word 9 0 2 true 7 5 7 = (2,7) := by decide
example : word 9 1 2 false 7 5 7 = (2,7) := by decide
example : word 9 1 2 true 7 5 7 = (2,7) := by decide
example : word 9 2 2 false 7 5 7 = (2,7) := by decide
example : word 9 2 2 true 7 5 7 = (2,7) := by decide
example : word 7 0 2 false 5 7 7 = (1,7) := by decide
example : word 7 0 2 true 5 7 7 = (1,7) := by decide
example : word 7 1 2 false 5 7 7 = (1,7) := by decide
example : word 7 1 2 true 5 7 7 = (1,7) := by decide
example : word 7 2 2 false 5 7 7 = (1,7) := by decide
example : word 7 2 2 true 5 7 7 = (1,7) := by decide
example : word 8 0 2 false 5 7 7 = (3,7) := by decide
example : word 8 0 2 true 5 7 7 = (3,7) := by decide
example : word 8 1 2 false 5 7 7 = (3,7) := by decide
example : word 8 1 2 true 5 7 7 = (3,7) := by decide
example : word 8 2 2 false 5 7 7 = (3,7) := by decide
example : word 8 2 2 true 5 7 7 = (3,7) := by decide
example : word 9 0 2 false 5 7 7 = (2,7) := by decide
example : word 9 0 2 true 5 7 7 = (2,7) := by decide
example : word 9 1 2 false 5 7 7 = (2,7) := by decide
example : word 9 1 2 true 5 7 7 = (2,7) := by decide
example : word 9 2 2 false 5 7 7 = (2,7) := by decide
example : word 9 2 2 true 5 7 7 = (2,7) := by decide
example : word 7 0 2 false 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 7 0 2 true 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 7 1 2 false 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 7 1 2 true 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 7 2 2 false 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 7 2 2 true 18446744073709551615 12297829382473034410 7 = (2,7) := by decide
example : word 8 0 2 false 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 8 0 2 true 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 8 1 2 false 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 8 1 2 true 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 8 2 2 false 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 8 2 2 true 18446744073709551615 12297829382473034410 7 = (3,7) := by decide
example : word 9 0 2 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 0 2 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 1 2 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 1 2 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 2 2 false 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 9 2 2 true 18446744073709551615 12297829382473034410 7 = (1,7) := by decide
example : word 7 0 4 false 0 15 7 = (0,7) := by decide
example : word 7 0 4 true 0 15 7 = (0,7) := by decide
example : word 7 1 4 false 0 15 7 = (0,7) := by decide
example : word 7 1 4 true 0 15 7 = (0,7) := by decide
example : word 7 2 4 false 0 15 7 = (0,7) := by decide
example : word 7 2 4 true 0 15 7 = (0,7) := by decide
example : word 8 0 4 false 0 15 7 = (15,7) := by decide
example : word 8 0 4 true 0 15 7 = (15,7) := by decide
example : word 8 1 4 false 0 15 7 = (15,7) := by decide
example : word 8 1 4 true 0 15 7 = (15,7) := by decide
example : word 8 2 4 false 0 15 7 = (15,7) := by decide
example : word 8 2 4 true 0 15 7 = (15,7) := by decide
example : word 9 0 4 false 0 15 7 = (15,7) := by decide
example : word 9 0 4 true 0 15 7 = (15,7) := by decide
example : word 9 1 4 false 0 15 7 = (15,7) := by decide
example : word 9 1 4 true 0 15 7 = (15,7) := by decide
example : word 9 2 4 false 0 15 7 = (15,7) := by decide
example : word 9 2 4 true 0 15 7 = (15,7) := by decide
example : word 7 0 4 false 15 15 7 = (15,7) := by decide
example : word 7 0 4 true 15 15 7 = (15,7) := by decide
example : word 7 1 4 false 15 15 7 = (15,7) := by decide
example : word 7 1 4 true 15 15 7 = (15,7) := by decide
example : word 7 2 4 false 15 15 7 = (15,7) := by decide
example : word 7 2 4 true 15 15 7 = (15,7) := by decide
example : word 8 0 4 false 15 15 7 = (15,7) := by decide
example : word 8 0 4 true 15 15 7 = (15,7) := by decide
example : word 8 1 4 false 15 15 7 = (15,7) := by decide
example : word 8 1 4 true 15 15 7 = (15,7) := by decide
example : word 8 2 4 false 15 15 7 = (15,7) := by decide
example : word 8 2 4 true 15 15 7 = (15,7) := by decide
example : word 9 0 4 false 15 15 7 = (0,7) := by decide
example : word 9 0 4 true 15 15 7 = (0,7) := by decide
example : word 9 1 4 false 15 15 7 = (0,7) := by decide
example : word 9 1 4 true 15 15 7 = (0,7) := by decide
example : word 9 2 4 false 15 15 7 = (0,7) := by decide
example : word 9 2 4 true 15 15 7 = (0,7) := by decide
example : word 7 0 4 false 8 7 7 = (0,7) := by decide
example : word 7 0 4 true 8 7 7 = (0,7) := by decide
example : word 7 1 4 false 8 7 7 = (0,7) := by decide
example : word 7 1 4 true 8 7 7 = (0,7) := by decide
example : word 7 2 4 false 8 7 7 = (0,7) := by decide
example : word 7 2 4 true 8 7 7 = (0,7) := by decide
example : word 8 0 4 false 8 7 7 = (15,7) := by decide
example : word 8 0 4 true 8 7 7 = (15,7) := by decide
example : word 8 1 4 false 8 7 7 = (15,7) := by decide
example : word 8 1 4 true 8 7 7 = (15,7) := by decide
example : word 8 2 4 false 8 7 7 = (15,7) := by decide
example : word 8 2 4 true 8 7 7 = (15,7) := by decide
example : word 9 0 4 false 8 7 7 = (15,7) := by decide
example : word 9 0 4 true 8 7 7 = (15,7) := by decide
example : word 9 1 4 false 8 7 7 = (15,7) := by decide
example : word 9 1 4 true 8 7 7 = (15,7) := by decide
example : word 9 2 4 false 8 7 7 = (15,7) := by decide
example : word 9 2 4 true 8 7 7 = (15,7) := by decide
example : word 7 0 4 false 3 5 7 = (1,7) := by decide
example : word 7 0 4 true 3 5 7 = (1,7) := by decide
example : word 7 1 4 false 3 5 7 = (1,7) := by decide
example : word 7 1 4 true 3 5 7 = (1,7) := by decide
example : word 7 2 4 false 3 5 7 = (1,7) := by decide
example : word 7 2 4 true 3 5 7 = (1,7) := by decide
example : word 8 0 4 false 3 5 7 = (7,7) := by decide
example : word 8 0 4 true 3 5 7 = (7,7) := by decide
example : word 8 1 4 false 3 5 7 = (7,7) := by decide
example : word 8 1 4 true 3 5 7 = (7,7) := by decide
example : word 8 2 4 false 3 5 7 = (7,7) := by decide
example : word 8 2 4 true 3 5 7 = (7,7) := by decide
example : word 9 0 4 false 3 5 7 = (6,7) := by decide
example : word 9 0 4 true 3 5 7 = (6,7) := by decide
example : word 9 1 4 false 3 5 7 = (6,7) := by decide
example : word 9 1 4 true 3 5 7 = (6,7) := by decide
example : word 9 2 4 false 3 5 7 = (6,7) := by decide
example : word 9 2 4 true 3 5 7 = (6,7) := by decide
example : word 7 0 4 false 7 8 7 = (0,7) := by decide
example : word 7 0 4 true 7 8 7 = (0,7) := by decide
example : word 7 1 4 false 7 8 7 = (0,7) := by decide
example : word 7 1 4 true 7 8 7 = (0,7) := by decide
example : word 7 2 4 false 7 8 7 = (0,7) := by decide
example : word 7 2 4 true 7 8 7 = (0,7) := by decide
example : word 8 0 4 false 7 8 7 = (15,7) := by decide
example : word 8 0 4 true 7 8 7 = (15,7) := by decide
example : word 8 1 4 false 7 8 7 = (15,7) := by decide
example : word 8 1 4 true 7 8 7 = (15,7) := by decide
example : word 8 2 4 false 7 8 7 = (15,7) := by decide
example : word 8 2 4 true 7 8 7 = (15,7) := by decide
example : word 9 0 4 false 7 8 7 = (15,7) := by decide
example : word 9 0 4 true 7 8 7 = (15,7) := by decide
example : word 9 1 4 false 7 8 7 = (15,7) := by decide
example : word 9 1 4 true 7 8 7 = (15,7) := by decide
example : word 9 2 4 false 7 8 7 = (15,7) := by decide
example : word 9 2 4 true 7 8 7 = (15,7) := by decide
example : word 7 0 4 false 19 5 7 = (1,7) := by decide
example : word 7 0 4 true 19 5 7 = (1,7) := by decide
example : word 7 1 4 false 19 5 7 = (1,7) := by decide
example : word 7 1 4 true 19 5 7 = (1,7) := by decide
example : word 7 2 4 false 19 5 7 = (1,7) := by decide
example : word 7 2 4 true 19 5 7 = (1,7) := by decide
example : word 8 0 4 false 19 5 7 = (7,7) := by decide
example : word 8 0 4 true 19 5 7 = (7,7) := by decide
example : word 8 1 4 false 19 5 7 = (7,7) := by decide
example : word 8 1 4 true 19 5 7 = (7,7) := by decide
example : word 8 2 4 false 19 5 7 = (7,7) := by decide
example : word 8 2 4 true 19 5 7 = (7,7) := by decide
example : word 9 0 4 false 19 5 7 = (6,7) := by decide
example : word 9 0 4 true 19 5 7 = (6,7) := by decide
example : word 9 1 4 false 19 5 7 = (6,7) := by decide
example : word 9 1 4 true 19 5 7 = (6,7) := by decide
example : word 9 2 4 false 19 5 7 = (6,7) := by decide
example : word 9 2 4 true 19 5 7 = (6,7) := by decide
example : word 7 0 4 false 5 19 7 = (1,7) := by decide
example : word 7 0 4 true 5 19 7 = (1,7) := by decide
example : word 7 1 4 false 5 19 7 = (1,7) := by decide
example : word 7 1 4 true 5 19 7 = (1,7) := by decide
example : word 7 2 4 false 5 19 7 = (1,7) := by decide
example : word 7 2 4 true 5 19 7 = (1,7) := by decide
example : word 8 0 4 false 5 19 7 = (7,7) := by decide
example : word 8 0 4 true 5 19 7 = (7,7) := by decide
example : word 8 1 4 false 5 19 7 = (7,7) := by decide
example : word 8 1 4 true 5 19 7 = (7,7) := by decide
example : word 8 2 4 false 5 19 7 = (7,7) := by decide
example : word 8 2 4 true 5 19 7 = (7,7) := by decide
example : word 9 0 4 false 5 19 7 = (6,7) := by decide
example : word 9 0 4 true 5 19 7 = (6,7) := by decide
example : word 9 1 4 false 5 19 7 = (6,7) := by decide
example : word 9 1 4 true 5 19 7 = (6,7) := by decide
example : word 9 2 4 false 5 19 7 = (6,7) := by decide
example : word 9 2 4 true 5 19 7 = (6,7) := by decide
example : word 7 0 4 false 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 7 0 4 true 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 7 1 4 false 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 7 1 4 true 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 7 2 4 false 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 7 2 4 true 18446744073709551615 12297829382473034410 7 = (10,7) := by decide
example : word 8 0 4 false 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 8 0 4 true 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 8 1 4 false 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 8 1 4 true 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 8 2 4 false 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 8 2 4 true 18446744073709551615 12297829382473034410 7 = (15,7) := by decide
example : word 9 0 4 false 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 9 0 4 true 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 9 1 4 false 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 9 1 4 true 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 9 2 4 false 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 9 2 4 true 18446744073709551615 12297829382473034410 7 = (5,7) := by decide
example : word 7 0 8 false 0 255 7 = (0,7) := by decide
example : word 7 0 8 true 0 255 7 = (0,7) := by decide
example : word 7 1 8 false 0 255 7 = (0,7) := by decide
example : word 7 1 8 true 0 255 7 = (0,7) := by decide
example : word 7 2 8 false 0 255 7 = (0,7) := by decide
example : word 7 2 8 true 0 255 7 = (0,7) := by decide
example : word 8 0 8 false 0 255 7 = (255,7) := by decide
example : word 8 0 8 true 0 255 7 = (255,7) := by decide
example : word 8 1 8 false 0 255 7 = (255,7) := by decide
example : word 8 1 8 true 0 255 7 = (255,7) := by decide
example : word 8 2 8 false 0 255 7 = (255,7) := by decide
example : word 8 2 8 true 0 255 7 = (255,7) := by decide
example : word 9 0 8 false 0 255 7 = (255,7) := by decide
example : word 9 0 8 true 0 255 7 = (255,7) := by decide
example : word 9 1 8 false 0 255 7 = (255,7) := by decide
example : word 9 1 8 true 0 255 7 = (255,7) := by decide
example : word 9 2 8 false 0 255 7 = (255,7) := by decide
example : word 9 2 8 true 0 255 7 = (255,7) := by decide
example : word 7 0 8 false 255 255 7 = (255,7) := by decide
example : word 7 0 8 true 255 255 7 = (255,7) := by decide
example : word 7 1 8 false 255 255 7 = (255,7) := by decide
example : word 7 1 8 true 255 255 7 = (255,7) := by decide
example : word 7 2 8 false 255 255 7 = (255,7) := by decide
example : word 7 2 8 true 255 255 7 = (255,7) := by decide
example : word 8 0 8 false 255 255 7 = (255,7) := by decide
example : word 8 0 8 true 255 255 7 = (255,7) := by decide
example : word 8 1 8 false 255 255 7 = (255,7) := by decide
example : word 8 1 8 true 255 255 7 = (255,7) := by decide
example : word 8 2 8 false 255 255 7 = (255,7) := by decide
example : word 8 2 8 true 255 255 7 = (255,7) := by decide
example : word 9 0 8 false 255 255 7 = (0,7) := by decide
example : word 9 0 8 true 255 255 7 = (0,7) := by decide
example : word 9 1 8 false 255 255 7 = (0,7) := by decide
example : word 9 1 8 true 255 255 7 = (0,7) := by decide
example : word 9 2 8 false 255 255 7 = (0,7) := by decide
example : word 9 2 8 true 255 255 7 = (0,7) := by decide
example : word 7 0 8 false 128 127 7 = (0,7) := by decide
example : word 7 0 8 true 128 127 7 = (0,7) := by decide
example : word 7 1 8 false 128 127 7 = (0,7) := by decide
example : word 7 1 8 true 128 127 7 = (0,7) := by decide
example : word 7 2 8 false 128 127 7 = (0,7) := by decide
example : word 7 2 8 true 128 127 7 = (0,7) := by decide
example : word 8 0 8 false 128 127 7 = (255,7) := by decide
example : word 8 0 8 true 128 127 7 = (255,7) := by decide
example : word 8 1 8 false 128 127 7 = (255,7) := by decide
example : word 8 1 8 true 128 127 7 = (255,7) := by decide
example : word 8 2 8 false 128 127 7 = (255,7) := by decide
example : word 8 2 8 true 128 127 7 = (255,7) := by decide
example : word 9 0 8 false 128 127 7 = (255,7) := by decide
example : word 9 0 8 true 128 127 7 = (255,7) := by decide
example : word 9 1 8 false 128 127 7 = (255,7) := by decide
example : word 9 1 8 true 128 127 7 = (255,7) := by decide
example : word 9 2 8 false 128 127 7 = (255,7) := by decide
example : word 9 2 8 true 128 127 7 = (255,7) := by decide
example : word 7 0 8 false 3 5 7 = (1,7) := by decide
example : word 7 0 8 true 3 5 7 = (1,7) := by decide
example : word 7 1 8 false 3 5 7 = (1,7) := by decide
example : word 7 1 8 true 3 5 7 = (1,7) := by decide
example : word 7 2 8 false 3 5 7 = (1,7) := by decide
example : word 7 2 8 true 3 5 7 = (1,7) := by decide
example : word 8 0 8 false 3 5 7 = (7,7) := by decide
example : word 8 0 8 true 3 5 7 = (7,7) := by decide
example : word 8 1 8 false 3 5 7 = (7,7) := by decide
example : word 8 1 8 true 3 5 7 = (7,7) := by decide
example : word 8 2 8 false 3 5 7 = (7,7) := by decide
example : word 8 2 8 true 3 5 7 = (7,7) := by decide
example : word 9 0 8 false 3 5 7 = (6,7) := by decide
example : word 9 0 8 true 3 5 7 = (6,7) := by decide
example : word 9 1 8 false 3 5 7 = (6,7) := by decide
example : word 9 1 8 true 3 5 7 = (6,7) := by decide
example : word 9 2 8 false 3 5 7 = (6,7) := by decide
example : word 9 2 8 true 3 5 7 = (6,7) := by decide
example : word 7 0 8 false 127 128 7 = (0,7) := by decide
example : word 7 0 8 true 127 128 7 = (0,7) := by decide
example : word 7 1 8 false 127 128 7 = (0,7) := by decide
example : word 7 1 8 true 127 128 7 = (0,7) := by decide
example : word 7 2 8 false 127 128 7 = (0,7) := by decide
example : word 7 2 8 true 127 128 7 = (0,7) := by decide
example : word 8 0 8 false 127 128 7 = (255,7) := by decide
example : word 8 0 8 true 127 128 7 = (255,7) := by decide
example : word 8 1 8 false 127 128 7 = (255,7) := by decide
example : word 8 1 8 true 127 128 7 = (255,7) := by decide
example : word 8 2 8 false 127 128 7 = (255,7) := by decide
example : word 8 2 8 true 127 128 7 = (255,7) := by decide
example : word 9 0 8 false 127 128 7 = (255,7) := by decide
example : word 9 0 8 true 127 128 7 = (255,7) := by decide
example : word 9 1 8 false 127 128 7 = (255,7) := by decide
example : word 9 1 8 true 127 128 7 = (255,7) := by decide
example : word 9 2 8 false 127 128 7 = (255,7) := by decide
example : word 9 2 8 true 127 128 7 = (255,7) := by decide
example : word 7 0 8 false 259 5 7 = (1,7) := by decide
example : word 7 0 8 true 259 5 7 = (1,7) := by decide
example : word 7 1 8 false 259 5 7 = (1,7) := by decide
example : word 7 1 8 true 259 5 7 = (1,7) := by decide
example : word 7 2 8 false 259 5 7 = (1,7) := by decide
example : word 7 2 8 true 259 5 7 = (1,7) := by decide
example : word 8 0 8 false 259 5 7 = (7,7) := by decide
example : word 8 0 8 true 259 5 7 = (7,7) := by decide
example : word 8 1 8 false 259 5 7 = (7,7) := by decide
example : word 8 1 8 true 259 5 7 = (7,7) := by decide
example : word 8 2 8 false 259 5 7 = (7,7) := by decide
example : word 8 2 8 true 259 5 7 = (7,7) := by decide
example : word 9 0 8 false 259 5 7 = (6,7) := by decide
example : word 9 0 8 true 259 5 7 = (6,7) := by decide
example : word 9 1 8 false 259 5 7 = (6,7) := by decide
example : word 9 1 8 true 259 5 7 = (6,7) := by decide
example : word 9 2 8 false 259 5 7 = (6,7) := by decide
example : word 9 2 8 true 259 5 7 = (6,7) := by decide
example : word 7 0 8 false 5 259 7 = (1,7) := by decide
example : word 7 0 8 true 5 259 7 = (1,7) := by decide
example : word 7 1 8 false 5 259 7 = (1,7) := by decide
example : word 7 1 8 true 5 259 7 = (1,7) := by decide
example : word 7 2 8 false 5 259 7 = (1,7) := by decide
example : word 7 2 8 true 5 259 7 = (1,7) := by decide
example : word 8 0 8 false 5 259 7 = (7,7) := by decide
example : word 8 0 8 true 5 259 7 = (7,7) := by decide
example : word 8 1 8 false 5 259 7 = (7,7) := by decide
example : word 8 1 8 true 5 259 7 = (7,7) := by decide
example : word 8 2 8 false 5 259 7 = (7,7) := by decide
example : word 8 2 8 true 5 259 7 = (7,7) := by decide
example : word 9 0 8 false 5 259 7 = (6,7) := by decide
example : word 9 0 8 true 5 259 7 = (6,7) := by decide
example : word 9 1 8 false 5 259 7 = (6,7) := by decide
example : word 9 1 8 true 5 259 7 = (6,7) := by decide
example : word 9 2 8 false 5 259 7 = (6,7) := by decide
example : word 9 2 8 true 5 259 7 = (6,7) := by decide
example : word 7 0 8 false 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 7 0 8 true 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 7 1 8 false 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 7 1 8 true 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 7 2 8 false 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 7 2 8 true 18446744073709551615 12297829382473034410 7 = (170,7) := by decide
example : word 8 0 8 false 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 8 0 8 true 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 8 1 8 false 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 8 1 8 true 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 8 2 8 false 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 8 2 8 true 18446744073709551615 12297829382473034410 7 = (255,7) := by decide
example : word 9 0 8 false 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 9 0 8 true 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 9 1 8 false 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 9 1 8 true 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 9 2 8 false 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 9 2 8 true 18446744073709551615 12297829382473034410 7 = (85,7) := by decide
example : word 7 0 16 false 0 65535 7 = (0,7) := by decide
example : word 7 0 16 true 0 65535 7 = (0,7) := by decide
example : word 7 1 16 false 0 65535 7 = (0,7) := by decide
example : word 7 1 16 true 0 65535 7 = (0,7) := by decide
example : word 7 2 16 false 0 65535 7 = (0,7) := by decide
example : word 7 2 16 true 0 65535 7 = (0,7) := by decide
example : word 8 0 16 false 0 65535 7 = (65535,7) := by decide
example : word 8 0 16 true 0 65535 7 = (65535,7) := by decide
example : word 8 1 16 false 0 65535 7 = (65535,7) := by decide
example : word 8 1 16 true 0 65535 7 = (65535,7) := by decide
example : word 8 2 16 false 0 65535 7 = (65535,7) := by decide
example : word 8 2 16 true 0 65535 7 = (65535,7) := by decide
example : word 9 0 16 false 0 65535 7 = (65535,7) := by decide
example : word 9 0 16 true 0 65535 7 = (65535,7) := by decide
example : word 9 1 16 false 0 65535 7 = (65535,7) := by decide
example : word 9 1 16 true 0 65535 7 = (65535,7) := by decide
example : word 9 2 16 false 0 65535 7 = (65535,7) := by decide
example : word 9 2 16 true 0 65535 7 = (65535,7) := by decide
example : word 7 0 16 false 65535 65535 7 = (65535,7) := by decide
example : word 7 0 16 true 65535 65535 7 = (65535,7) := by decide
example : word 7 1 16 false 65535 65535 7 = (65535,7) := by decide
example : word 7 1 16 true 65535 65535 7 = (65535,7) := by decide
example : word 7 2 16 false 65535 65535 7 = (65535,7) := by decide
example : word 7 2 16 true 65535 65535 7 = (65535,7) := by decide
example : word 8 0 16 false 65535 65535 7 = (65535,7) := by decide
example : word 8 0 16 true 65535 65535 7 = (65535,7) := by decide
example : word 8 1 16 false 65535 65535 7 = (65535,7) := by decide
example : word 8 1 16 true 65535 65535 7 = (65535,7) := by decide
example : word 8 2 16 false 65535 65535 7 = (65535,7) := by decide
example : word 8 2 16 true 65535 65535 7 = (65535,7) := by decide
example : word 9 0 16 false 65535 65535 7 = (0,7) := by decide
example : word 9 0 16 true 65535 65535 7 = (0,7) := by decide
example : word 9 1 16 false 65535 65535 7 = (0,7) := by decide
example : word 9 1 16 true 65535 65535 7 = (0,7) := by decide
example : word 9 2 16 false 65535 65535 7 = (0,7) := by decide
example : word 9 2 16 true 65535 65535 7 = (0,7) := by decide
example : word 7 0 16 false 32768 32767 7 = (0,7) := by decide
example : word 7 0 16 true 32768 32767 7 = (0,7) := by decide
example : word 7 1 16 false 32768 32767 7 = (0,7) := by decide
example : word 7 1 16 true 32768 32767 7 = (0,7) := by decide
example : word 7 2 16 false 32768 32767 7 = (0,7) := by decide
example : word 7 2 16 true 32768 32767 7 = (0,7) := by decide
example : word 8 0 16 false 32768 32767 7 = (65535,7) := by decide
example : word 8 0 16 true 32768 32767 7 = (65535,7) := by decide
example : word 8 1 16 false 32768 32767 7 = (65535,7) := by decide
example : word 8 1 16 true 32768 32767 7 = (65535,7) := by decide
example : word 8 2 16 false 32768 32767 7 = (65535,7) := by decide
example : word 8 2 16 true 32768 32767 7 = (65535,7) := by decide
example : word 9 0 16 false 32768 32767 7 = (65535,7) := by decide
example : word 9 0 16 true 32768 32767 7 = (65535,7) := by decide
example : word 9 1 16 false 32768 32767 7 = (65535,7) := by decide
example : word 9 1 16 true 32768 32767 7 = (65535,7) := by decide
example : word 9 2 16 false 32768 32767 7 = (65535,7) := by decide
example : word 9 2 16 true 32768 32767 7 = (65535,7) := by decide
example : word 7 0 16 false 3 5 7 = (1,7) := by decide
example : word 7 0 16 true 3 5 7 = (1,7) := by decide
example : word 7 1 16 false 3 5 7 = (1,7) := by decide
example : word 7 1 16 true 3 5 7 = (1,7) := by decide
example : word 7 2 16 false 3 5 7 = (1,7) := by decide
example : word 7 2 16 true 3 5 7 = (1,7) := by decide
example : word 8 0 16 false 3 5 7 = (7,7) := by decide
example : word 8 0 16 true 3 5 7 = (7,7) := by decide
example : word 8 1 16 false 3 5 7 = (7,7) := by decide
example : word 8 1 16 true 3 5 7 = (7,7) := by decide
example : word 8 2 16 false 3 5 7 = (7,7) := by decide
example : word 8 2 16 true 3 5 7 = (7,7) := by decide
example : word 9 0 16 false 3 5 7 = (6,7) := by decide
example : word 9 0 16 true 3 5 7 = (6,7) := by decide
example : word 9 1 16 false 3 5 7 = (6,7) := by decide
example : word 9 1 16 true 3 5 7 = (6,7) := by decide
example : word 9 2 16 false 3 5 7 = (6,7) := by decide
example : word 9 2 16 true 3 5 7 = (6,7) := by decide
example : word 7 0 16 false 32767 32768 7 = (0,7) := by decide
example : word 7 0 16 true 32767 32768 7 = (0,7) := by decide
example : word 7 1 16 false 32767 32768 7 = (0,7) := by decide
example : word 7 1 16 true 32767 32768 7 = (0,7) := by decide
example : word 7 2 16 false 32767 32768 7 = (0,7) := by decide
example : word 7 2 16 true 32767 32768 7 = (0,7) := by decide
example : word 8 0 16 false 32767 32768 7 = (65535,7) := by decide
example : word 8 0 16 true 32767 32768 7 = (65535,7) := by decide
example : word 8 1 16 false 32767 32768 7 = (65535,7) := by decide
example : word 8 1 16 true 32767 32768 7 = (65535,7) := by decide
example : word 8 2 16 false 32767 32768 7 = (65535,7) := by decide
example : word 8 2 16 true 32767 32768 7 = (65535,7) := by decide
example : word 9 0 16 false 32767 32768 7 = (65535,7) := by decide
example : word 9 0 16 true 32767 32768 7 = (65535,7) := by decide
example : word 9 1 16 false 32767 32768 7 = (65535,7) := by decide
example : word 9 1 16 true 32767 32768 7 = (65535,7) := by decide
example : word 9 2 16 false 32767 32768 7 = (65535,7) := by decide
example : word 9 2 16 true 32767 32768 7 = (65535,7) := by decide
example : word 7 0 16 false 65539 5 7 = (1,7) := by decide
example : word 7 0 16 true 65539 5 7 = (1,7) := by decide
example : word 7 1 16 false 65539 5 7 = (1,7) := by decide
example : word 7 1 16 true 65539 5 7 = (1,7) := by decide
example : word 7 2 16 false 65539 5 7 = (1,7) := by decide
example : word 7 2 16 true 65539 5 7 = (1,7) := by decide
example : word 8 0 16 false 65539 5 7 = (7,7) := by decide
example : word 8 0 16 true 65539 5 7 = (7,7) := by decide
example : word 8 1 16 false 65539 5 7 = (7,7) := by decide
example : word 8 1 16 true 65539 5 7 = (7,7) := by decide
example : word 8 2 16 false 65539 5 7 = (7,7) := by decide
example : word 8 2 16 true 65539 5 7 = (7,7) := by decide
example : word 9 0 16 false 65539 5 7 = (6,7) := by decide
example : word 9 0 16 true 65539 5 7 = (6,7) := by decide
example : word 9 1 16 false 65539 5 7 = (6,7) := by decide
example : word 9 1 16 true 65539 5 7 = (6,7) := by decide
example : word 9 2 16 false 65539 5 7 = (6,7) := by decide
example : word 9 2 16 true 65539 5 7 = (6,7) := by decide
example : word 7 0 16 false 5 65539 7 = (1,7) := by decide
example : word 7 0 16 true 5 65539 7 = (1,7) := by decide
example : word 7 1 16 false 5 65539 7 = (1,7) := by decide
example : word 7 1 16 true 5 65539 7 = (1,7) := by decide
example : word 7 2 16 false 5 65539 7 = (1,7) := by decide
example : word 7 2 16 true 5 65539 7 = (1,7) := by decide
example : word 8 0 16 false 5 65539 7 = (7,7) := by decide
example : word 8 0 16 true 5 65539 7 = (7,7) := by decide
example : word 8 1 16 false 5 65539 7 = (7,7) := by decide
example : word 8 1 16 true 5 65539 7 = (7,7) := by decide
example : word 8 2 16 false 5 65539 7 = (7,7) := by decide
example : word 8 2 16 true 5 65539 7 = (7,7) := by decide
example : word 9 0 16 false 5 65539 7 = (6,7) := by decide
example : word 9 0 16 true 5 65539 7 = (6,7) := by decide
example : word 9 1 16 false 5 65539 7 = (6,7) := by decide
example : word 9 1 16 true 5 65539 7 = (6,7) := by decide
example : word 9 2 16 false 5 65539 7 = (6,7) := by decide
example : word 9 2 16 true 5 65539 7 = (6,7) := by decide
example : word 7 0 16 false 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 7 0 16 true 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 7 1 16 false 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 7 1 16 true 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 7 2 16 false 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 7 2 16 true 18446744073709551615 12297829382473034410 7 = (43690,7) := by decide
example : word 8 0 16 false 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 8 0 16 true 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 8 1 16 false 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 8 1 16 true 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 8 2 16 false 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 8 2 16 true 18446744073709551615 12297829382473034410 7 = (65535,7) := by decide
example : word 9 0 16 false 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 9 0 16 true 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 9 1 16 false 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 9 1 16 true 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 9 2 16 false 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 9 2 16 true 18446744073709551615 12297829382473034410 7 = (21845,7) := by decide
example : word 7 0 32 false 0 4294967295 7 = (0,7) := by decide
example : word 7 0 32 true 0 4294967295 7 = (0,7) := by decide
example : word 7 1 32 false 0 4294967295 7 = (0,7) := by decide
example : word 7 1 32 true 0 4294967295 7 = (0,7) := by decide
example : word 7 2 32 false 0 4294967295 7 = (0,7) := by decide
example : word 7 2 32 true 0 4294967295 7 = (0,7) := by decide
example : word 8 0 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 8 0 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 8 1 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 8 1 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 8 2 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 8 2 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 0 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 0 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 1 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 1 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 2 32 false 0 4294967295 7 = (4294967295,7) := by decide
example : word 9 2 32 true 0 4294967295 7 = (4294967295,7) := by decide
example : word 7 0 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 7 0 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 7 1 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 7 1 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 7 2 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 7 2 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 0 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 0 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 1 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 1 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 2 32 false 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 8 2 32 true 4294967295 4294967295 7 = (4294967295,7) := by decide
example : word 9 0 32 false 4294967295 4294967295 7 = (0,7) := by decide
example : word 9 0 32 true 4294967295 4294967295 7 = (0,7) := by decide
example : word 9 1 32 false 4294967295 4294967295 7 = (0,7) := by decide
example : word 9 1 32 true 4294967295 4294967295 7 = (0,7) := by decide
example : word 9 2 32 false 4294967295 4294967295 7 = (0,7) := by decide
example : word 9 2 32 true 4294967295 4294967295 7 = (0,7) := by decide
example : word 7 0 32 false 2147483648 2147483647 7 = (0,7) := by decide
example : word 7 0 32 true 2147483648 2147483647 7 = (0,7) := by decide
example : word 7 1 32 false 2147483648 2147483647 7 = (0,7) := by decide
example : word 7 1 32 true 2147483648 2147483647 7 = (0,7) := by decide
example : word 7 2 32 false 2147483648 2147483647 7 = (0,7) := by decide
example : word 7 2 32 true 2147483648 2147483647 7 = (0,7) := by decide
example : word 8 0 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 8 0 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 8 1 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 8 1 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 8 2 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 8 2 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 0 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 0 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 1 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 1 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 2 32 false 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 9 2 32 true 2147483648 2147483647 7 = (4294967295,7) := by decide
example : word 7 0 32 false 3 5 7 = (1,7) := by decide
example : word 7 0 32 true 3 5 7 = (1,7) := by decide
example : word 7 1 32 false 3 5 7 = (1,7) := by decide
example : word 7 1 32 true 3 5 7 = (1,7) := by decide
example : word 7 2 32 false 3 5 7 = (1,7) := by decide
example : word 7 2 32 true 3 5 7 = (1,7) := by decide
example : word 8 0 32 false 3 5 7 = (7,7) := by decide
example : word 8 0 32 true 3 5 7 = (7,7) := by decide
example : word 8 1 32 false 3 5 7 = (7,7) := by decide
example : word 8 1 32 true 3 5 7 = (7,7) := by decide
example : word 8 2 32 false 3 5 7 = (7,7) := by decide
example : word 8 2 32 true 3 5 7 = (7,7) := by decide
example : word 9 0 32 false 3 5 7 = (6,7) := by decide
example : word 9 0 32 true 3 5 7 = (6,7) := by decide
example : word 9 1 32 false 3 5 7 = (6,7) := by decide
example : word 9 1 32 true 3 5 7 = (6,7) := by decide
example : word 9 2 32 false 3 5 7 = (6,7) := by decide
example : word 9 2 32 true 3 5 7 = (6,7) := by decide
example : word 7 0 32 false 2147483647 2147483648 7 = (0,7) := by decide
example : word 7 0 32 true 2147483647 2147483648 7 = (0,7) := by decide
example : word 7 1 32 false 2147483647 2147483648 7 = (0,7) := by decide
example : word 7 1 32 true 2147483647 2147483648 7 = (0,7) := by decide
example : word 7 2 32 false 2147483647 2147483648 7 = (0,7) := by decide
example : word 7 2 32 true 2147483647 2147483648 7 = (0,7) := by decide
example : word 8 0 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 8 0 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 8 1 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 8 1 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 8 2 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 8 2 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 0 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 0 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 1 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 1 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 2 32 false 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 9 2 32 true 2147483647 2147483648 7 = (4294967295,7) := by decide
example : word 7 0 32 false 4294967299 5 7 = (1,7) := by decide
example : word 7 0 32 true 4294967299 5 7 = (1,7) := by decide
example : word 7 1 32 false 4294967299 5 7 = (1,7) := by decide
example : word 7 1 32 true 4294967299 5 7 = (1,7) := by decide
example : word 7 2 32 false 4294967299 5 7 = (1,7) := by decide
example : word 7 2 32 true 4294967299 5 7 = (1,7) := by decide
example : word 8 0 32 false 4294967299 5 7 = (7,7) := by decide
example : word 8 0 32 true 4294967299 5 7 = (7,7) := by decide
example : word 8 1 32 false 4294967299 5 7 = (7,7) := by decide
example : word 8 1 32 true 4294967299 5 7 = (7,7) := by decide
example : word 8 2 32 false 4294967299 5 7 = (7,7) := by decide
example : word 8 2 32 true 4294967299 5 7 = (7,7) := by decide
example : word 9 0 32 false 4294967299 5 7 = (6,7) := by decide
example : word 9 0 32 true 4294967299 5 7 = (6,7) := by decide
example : word 9 1 32 false 4294967299 5 7 = (6,7) := by decide
example : word 9 1 32 true 4294967299 5 7 = (6,7) := by decide
example : word 9 2 32 false 4294967299 5 7 = (6,7) := by decide
example : word 9 2 32 true 4294967299 5 7 = (6,7) := by decide
example : word 7 0 32 false 5 4294967299 7 = (1,7) := by decide
example : word 7 0 32 true 5 4294967299 7 = (1,7) := by decide
example : word 7 1 32 false 5 4294967299 7 = (1,7) := by decide
example : word 7 1 32 true 5 4294967299 7 = (1,7) := by decide
example : word 7 2 32 false 5 4294967299 7 = (1,7) := by decide
example : word 7 2 32 true 5 4294967299 7 = (1,7) := by decide
example : word 8 0 32 false 5 4294967299 7 = (7,7) := by decide
example : word 8 0 32 true 5 4294967299 7 = (7,7) := by decide
example : word 8 1 32 false 5 4294967299 7 = (7,7) := by decide
example : word 8 1 32 true 5 4294967299 7 = (7,7) := by decide
example : word 8 2 32 false 5 4294967299 7 = (7,7) := by decide
example : word 8 2 32 true 5 4294967299 7 = (7,7) := by decide
example : word 9 0 32 false 5 4294967299 7 = (6,7) := by decide
example : word 9 0 32 true 5 4294967299 7 = (6,7) := by decide
example : word 9 1 32 false 5 4294967299 7 = (6,7) := by decide
example : word 9 1 32 true 5 4294967299 7 = (6,7) := by decide
example : word 9 2 32 false 5 4294967299 7 = (6,7) := by decide
example : word 9 2 32 true 5 4294967299 7 = (6,7) := by decide
example : word 7 0 32 false 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 7 0 32 true 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 7 1 32 false 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 7 1 32 true 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 7 2 32 false 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 7 2 32 true 18446744073709551615 12297829382473034410 7 = (2863311530,7) := by decide
example : word 8 0 32 false 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 8 0 32 true 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 8 1 32 false 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 8 1 32 true 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 8 2 32 false 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 8 2 32 true 18446744073709551615 12297829382473034410 7 = (4294967295,7) := by decide
example : word 9 0 32 false 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 9 0 32 true 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 9 1 32 false 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 9 1 32 true 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 9 2 32 false 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 9 2 32 true 18446744073709551615 12297829382473034410 7 = (1431655765,7) := by decide
example : word 7 0 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 7 0 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 7 1 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 7 1 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 7 2 64 false 0 18446744073709551615 7 = (0,7) := by decide
example : word 7 2 64 true 0 18446744073709551615 7 = (0,7) := by decide
example : word 8 0 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 false 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 true 0 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 0 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 0 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 1 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 1 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 2 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 7 2 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 18446744073709551615 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 9 0 64 true 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 9 1 64 false 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 9 1 64 true 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 9 2 64 false 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 9 2 64 true 18446744073709551615 18446744073709551615 7 = (0,7) := by decide
example : word 7 0 64 false 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 7 0 64 true 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 7 1 64 false 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 7 1 64 true 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 7 2 64 false 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 7 2 64 true 9223372036854775808 9223372036854775807 7 = (0,7) := by decide
example : word 8 0 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 false 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 true 9223372036854775808 9223372036854775807 7 = (18446744073709551615,7) := by decide
example : word 7 0 64 false 3 5 7 = (1,7) := by decide
example : word 7 0 64 true 3 5 7 = (1,7) := by decide
example : word 7 1 64 false 3 5 7 = (1,7) := by decide
example : word 7 1 64 true 3 5 7 = (1,7) := by decide
example : word 7 2 64 false 3 5 7 = (1,7) := by decide
example : word 7 2 64 true 3 5 7 = (1,7) := by decide
example : word 8 0 64 false 3 5 7 = (7,7) := by decide
example : word 8 0 64 true 3 5 7 = (7,7) := by decide
example : word 8 1 64 false 3 5 7 = (7,7) := by decide
example : word 8 1 64 true 3 5 7 = (7,7) := by decide
example : word 8 2 64 false 3 5 7 = (7,7) := by decide
example : word 8 2 64 true 3 5 7 = (7,7) := by decide
example : word 9 0 64 false 3 5 7 = (6,7) := by decide
example : word 9 0 64 true 3 5 7 = (6,7) := by decide
example : word 9 1 64 false 3 5 7 = (6,7) := by decide
example : word 9 1 64 true 3 5 7 = (6,7) := by decide
example : word 9 2 64 false 3 5 7 = (6,7) := by decide
example : word 9 2 64 true 3 5 7 = (6,7) := by decide
example : word 7 0 64 false 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 7 0 64 true 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 7 1 64 false 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 7 1 64 true 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 7 2 64 false 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 7 2 64 true 9223372036854775807 9223372036854775808 7 = (0,7) := by decide
example : word 8 0 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 1 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 false 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 9 2 64 true 9223372036854775807 9223372036854775808 7 = (18446744073709551615,7) := by decide
example : word 7 0 64 false 18446744073709551615 5 7 = (5,7) := by decide
example : word 7 0 64 true 18446744073709551615 5 7 = (5,7) := by decide
example : word 7 1 64 false 18446744073709551615 5 7 = (5,7) := by decide
example : word 7 1 64 true 18446744073709551615 5 7 = (5,7) := by decide
example : word 7 2 64 false 18446744073709551615 5 7 = (5,7) := by decide
example : word 7 2 64 true 18446744073709551615 5 7 = (5,7) := by decide
example : word 8 0 64 false 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 18446744073709551615 5 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 9 0 64 true 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 9 1 64 false 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 9 1 64 true 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 9 2 64 false 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 9 2 64 true 18446744073709551615 5 7 = (18446744073709551610,7) := by decide
example : word 7 0 64 false 5 18446744073709551615 7 = (5,7) := by decide
example : word 7 0 64 true 5 18446744073709551615 7 = (5,7) := by decide
example : word 7 1 64 false 5 18446744073709551615 7 = (5,7) := by decide
example : word 7 1 64 true 5 18446744073709551615 7 = (5,7) := by decide
example : word 7 2 64 false 5 18446744073709551615 7 = (5,7) := by decide
example : word 7 2 64 true 5 18446744073709551615 7 = (5,7) := by decide
example : word 8 0 64 false 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 5 18446744073709551615 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 9 0 64 true 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 9 1 64 false 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 9 1 64 true 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 9 2 64 false 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 9 2 64 true 5 18446744073709551615 7 = (18446744073709551610,7) := by decide
example : word 7 0 64 false 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 7 0 64 true 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 7 1 64 false 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 7 1 64 true 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 7 2 64 false 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 7 2 64 true 18446744073709551615 12297829382473034410 7 = (12297829382473034410,7) := by decide
example : word 8 0 64 false 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 8 0 64 true 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 false 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 8 1 64 true 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 false 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 8 2 64 true 18446744073709551615 12297829382473034410 7 = (18446744073709551615,7) := by decide
example : word 9 0 64 false 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 0 64 true 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 1 64 false 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 1 64 true 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 2 64 false 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 2 64 true 18446744073709551615 12297829382473034410 7 = (6148914691236517205,7) := by decide
example : word 9 4294967295 8 true 255 128 4294967295 = (127,4294967295) := by decide
example : word 7 2 0 false 3 5 7 = (0,3) := by decide
example : word 8 1 3 true 3 5 7 = (0,3) := by decide
example : word 9 0 65 false 3 5 7 = (0,3) := by decide

#print axioms shift_nat
#print axioms cast32_nat
#print axioms mask_nat
#print axioms admitted_guard
#print axioms finite_width_guard
#print axioms guard_complete
#print axioms width_bounds
#print axioms width_powers
#print axioms narrow_rank
#print axioms narrow_bound
#print axioms invalid_word
#print axioms narrow_id
#print axioms narrow_idempotent
#print axioms and_route
#print axioms and_rank
#print axioms and_bound
#print axioms and_bit
#print axioms and_mode_sign_independent
#print axioms and_commutative
#print axioms or_route
#print axioms or_rank
#print axioms or_bound
#print axioms or_bit
#print axioms or_mode_sign_independent
#print axioms or_commutative
#print axioms xor_route
#print axioms xor_rank
#print axioms xor_bound
#print axioms xor_bit
#print axioms xor_mode_sign_independent
#print axioms xor_commutative
#print axioms and_idempotent
#print axioms or_idempotent
#print axioms xor_self_zero
#print axioms xor_round_trip
#print axioms and_or_absorption
end Vesper.DdcScalarWordBitwiseProof
