import GuestWordHashExtract

namespace Vesper.DdcGuestWordHashProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev M : Nat := 18446744073709551616
abbrev offset : UInt64 := 14695981039346656037
abbrev prime : UInt64 := 1099511628211
abbrev inversePrime : UInt64 := 14886173955864302971
abbrev negativeOffset : UInt64 := 3750763034362895579

def unhash (y : UInt64) : UInt64 := y*inversePrime+negativeOffset

theorem source_route (x : UInt64) : hash_word x=(offset+x)*prime := by
  simp [hash_word,Id.run,pure,offset,prime]

theorem prime_inverse : prime*inversePrime=1 := by decide
theorem inverse_prime : inversePrime*prime=1 := by decide
theorem offset_inverse : offset+negativeOffset=0 := by decide

theorem affine_rank (c x p : UInt64) :
    ((c+x)*p).toNat=((c.toNat+x.toNat)*p.toNat)%M := by
  rw [UInt64.toNat_mul,UInt64.toNat_add]
  change ((c.toNat+x.toNat)%M*p.toNat)%M = _
  have hp : p.toNat<M := p.toNat_lt
  calc ((c.toNat+x.toNat)%M*p.toNat)%M =
      ((c.toNat+x.toNat)%M*(p.toNat%M))%M := by rw [Nat.mod_eq_of_lt hp]
    _ = ((c.toNat+x.toNat)*p.toNat)%M := (Nat.mul_mod _ _ _).symm

theorem hash_rank (x : UInt64) :
    (hash_word x).toNat=((14695981039346656037+x.toNat)*1099511628211)%M := by
  rw [source_route,affine_rank]
  try rfl

theorem hash_stride (x d : UInt64) :
    hash_word (x+d)=hash_word x+d*prime := by
  rw [source_route,source_route,←UInt64.add_assoc,UInt64.add_mul]

theorem inverse_left (x : UInt64) : unhash (hash_word x)=x := by
  unfold unhash
  rw [source_route,UInt64.mul_assoc,prime_inverse,UInt64.mul_one,
    UInt64.add_comm offset x,UInt64.add_assoc,offset_inverse]
  simp

theorem inverse_right (y : UInt64) : hash_word (unhash y)=y := by
  rw [source_route]
  unfold unhash
  rw [UInt64.add_comm offset (y*inversePrime+negativeOffset),
    UInt64.add_assoc,UInt64.add_comm negativeOffset offset,offset_inverse,
    UInt64.add_zero,UInt64.mul_assoc,inverse_prime,UInt64.mul_one]

theorem full_equality (x y : UInt64) : hash_word x=hash_word y ↔ x=y := by
  constructor
  · intro h
    have he:=congrArg unhash h
    rw [inverse_left,inverse_left] at he
    exact he
  · intro h
    rw [h]

theorem preimage_unique (y : UInt64) : ∃ x, hash_word x=y ∧
    ∀ z, hash_word z=y → z=x := by
  refine ⟨unhash y,inverse_right y,?_⟩
  intro z h
  apply (full_equality z (unhash y)).mp
  rw [inverse_right,h]

theorem inverse_rank (y : UInt64) :
    (unhash y).toNat=(y.toNat*14886173955864302971+3750763034362895579)%M := by
  unfold unhash
  rw [UInt64.toNat_add,UInt64.toNat_mul]
  change ((y.toNat*14886173955864302971)%M+3750763034362895579)%M=_
  have h : (3750763034362895579:Nat)<M := by decide
  calc ((y.toNat*14886173955864302971)%M+3750763034362895579)%M =
      ((y.toNat*14886173955864302971)%M+3750763034362895579%M)%M := by
        rw [Nat.mod_eq_of_lt h]
    _ = _ := (Nat.add_mod _ _ _).symm

theorem modulus_dvd (k : Nat) (hk:k≤64) : 2^k∣M :=
  Nat.pow_dvd_pow 2 hk

theorem hash_low (x : UInt64) (k : Nat) (hk:k≤64) :
    (hash_word x).toNat%2^k=((14695981039346656037+x.toNat)*1099511628211)%2^k := by
  rw [hash_rank,Nat.mod_mod_of_dvd _ (modulus_dvd k hk)]

theorem inverse_low (x : UInt64) (k : Nat) (hk:k≤64) :
    (unhash x).toNat%2^k=(x.toNat*14886173955864302971+3750763034362895579)%2^k := by
  rw [inverse_rank,Nat.mod_mod_of_dvd _ (modulus_dvd k hk)]

theorem add_mod_congr (a b c m : Nat) (h:a%m=b%m) : (c+a)%m=(c+b)%m := by
  calc (c+a)%m = (c%m+a%m)%m := Nat.add_mod _ _ _
    _ = (c%m+b%m)%m := by rw [h]
    _ = (c+b)%m := (Nat.add_mod _ _ _).symm

theorem mul_mod_congr (a b c m : Nat) (h:a%m=b%m) : (a*c)%m=(b*c)%m := by
  calc (a*c)%m = (a%m*(c%m))%m := Nat.mul_mod _ _ _
    _ = (b%m*(c%m))%m := by rw [h]
    _ = (b*c)%m := (Nat.mul_mod _ _ _).symm

theorem hash_low_congr (x y : UInt64) (k : Nat) (hk:k≤64)
    (h:x.toNat%2^k=y.toNat%2^k) :
    (hash_word x).toNat%2^k=(hash_word y).toNat%2^k := by
  rw [hash_low x k hk,hash_low y k hk]
  exact mul_mod_congr _ _ _ _ (add_mod_congr _ _ _ _ h)

theorem inverse_low_congr (x y : UInt64) (k : Nat) (hk:k≤64)
    (h:x.toNat%2^k=y.toNat%2^k) :
    (unhash x).toNat%2^k=(unhash y).toNat%2^k := by
  rw [inverse_low x k hk,inverse_low y k hk]
  rw [Nat.add_comm (x.toNat*14886173955864302971) _,Nat.add_comm (y.toNat*14886173955864302971) _]
  exact add_mod_congr _ _ _ _ (mul_mod_congr _ _ _ _ h)

theorem low_equality (x y : UInt64) (k : Nat) (hk:k≤64) :
    (hash_word x).toNat%2^k=(hash_word y).toNat%2^k ↔ x.toNat%2^k=y.toNat%2^k := by
  constructor
  · intro h
    have he:=inverse_low_congr (hash_word x) (hash_word y) k hk h
    rw [inverse_left,inverse_left] at he
    exact he
  · exact hash_low_congr x y k hk

theorem mask_equality (x y : UInt64) (k : Nat) (hk:k≤64) :
    (hash_word x).toNat &&& (2^k-1) = (hash_word y).toNat &&& (2^k-1) ↔
      x.toNat &&& (2^k-1)=y.toNat &&& (2^k-1) := by
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  exact low_equality x y k hk

theorem low_preimage_unique (z : UInt64) (k : Nat) (hk:k≤64) :
    ∀ x, (hash_word x).toNat%2^k=z.toNat%2^k ↔ x.toNat%2^k=(unhash z).toNat%2^k := by
  intro x
  rw [← low_equality x (unhash z) k hk,inverse_right]

-- Actual emitted word hash and inverse controls.
example : hash_word 0 = 12638153115695167455 := by decide
example : unhash 12638153115695167455 = 0 := by decide
example : hash_word 1 = 12638154215206795666 := by decide
example : unhash 12638154215206795666 = 1 := by decide
example : hash_word 2 = 12638155314718423877 := by decide
example : unhash 12638155314718423877 = 2 := by decide
example : hash_word 3 = 12638156414230052088 := by decide
example : unhash 12638156414230052088 = 3 := by decide
example : hash_word 7 = 12638160812276564932 := by decide
example : unhash 12638160812276564932 = 7 := by decide
example : hash_word 18446744073709551615 = 12638152016183539244 := by decide
example : unhash 12638152016183539244 = 18446744073709551615 := by decide
example : hash_word 18446744073709551614 = 12638150916671911033 := by decide
example : unhash 12638150916671911033 = 18446744073709551614 := by decide
example : hash_word 9223372036854775808 = 3414781078840391647 := by decide
example : unhash 3414781078840391647 = 9223372036854775808 := by decide
example : hash_word 9223372036854775807 = 3414779979328763436 := by decide
example : unhash 3414779979328763436 = 9223372036854775807 := by decide
example : hash_word 12297829382473034410 = 6489237691450898109 := by decide
example : unhash 6489237691450898109 = 12297829382473034410 := by decide
example : hash_word 6148914691236517205 = 340323366718256974 := by decide
example : unhash 340323366718256974 = 6148914691236517205 := by decide
example : hash_word 6 = 12638159712764936721 := by decide
example : unhash 12638159712764936721 = 6 := by decide
example : hash_word 4 = 12638157513741680299 := by decide
example : unhash 12638157513741680299 = 4 := by decide
example : hash_word 5 = 12638158613253308510 := by decide
example : unhash 12638158613253308510 = 5 := by decide
example : hash_word 12 = 12638166309834705987 := by decide
example : unhash 12638166309834705987 = 12 := by decide
example : hash_word 8 = 12638161911788193143 := by decide
example : unhash 12638161911788193143 = 8 := by decide
example : hash_word 9 = 12638163011299821354 := by decide
example : unhash 12638163011299821354 = 9 := by decide
example : hash_word 24 = 12638179503974244519 := by decide
example : unhash 12638179503974244519 = 24 := by decide
example : hash_word 16 = 12638170707881218831 := by decide
example : unhash 12638170707881218831 = 16 := by decide
example : hash_word 15 = 12638169608369590620 := by decide
example : unhash 12638169608369590620 = 15 := by decide
example : hash_word 17 = 12638171807392847042 := by decide
example : unhash 12638171807392847042 = 17 := by decide
example : hash_word 48 = 12638205892253321583 := by decide
example : unhash 12638205892253321583 = 48 := by decide
example : hash_word 32 = 12638188300067270207 := by decide
example : unhash 12638188300067270207 = 32 := by decide
example : hash_word 31 = 12638187200555641996 := by decide
example : unhash 12638187200555641996 = 31 := by decide
example : hash_word 33 = 12638189399578898418 := by decide
example : unhash 12638189399578898418 = 33 := by decide
example : hash_word 96 = 12638258668811475711 := by decide
example : unhash 12638258668811475711 = 96 := by decide
example : hash_word 64 = 12638223484439372959 := by decide
example : unhash 12638223484439372959 = 64 := by decide
example : hash_word 63 = 12638222384927744748 := by decide
example : unhash 12638222384927744748 = 63 := by decide
example : hash_word 65 = 12638224583951001170 := by decide
example : unhash 12638224583951001170 = 65 := by decide
example : hash_word 192 = 12638364221927783967 := by decide
example : unhash 12638364221927783967 = 192 := by decide
example : hash_word 128 = 12638293853183578463 := by decide
example : unhash 12638293853183578463 = 128 := by decide
example : hash_word 127 = 12638292753671950252 := by decide
example : unhash 12638292753671950252 = 127 := by decide
example : hash_word 129 = 12638294952695206674 := by decide
example : unhash 12638294952695206674 = 129 := by decide
example : hash_word 384 = 12638575328160400479 := by decide
example : unhash 12638575328160400479 = 384 := by decide
example : hash_word 256 = 12638434590671989471 := by decide
example : unhash 12638434590671989471 = 256 := by decide
example : hash_word 255 = 12638433491160361260 := by decide
example : unhash 12638433491160361260 = 255 := by decide
example : hash_word 257 = 12638435690183617682 := by decide
example : unhash 12638435690183617682 = 257 := by decide
example : hash_word 768 = 12638997540625633503 := by decide
example : unhash 12638997540625633503 = 768 := by decide
example : hash_word 512 = 12638716065648811487 := by decide
example : unhash 12638716065648811487 = 512 := by decide
example : hash_word 511 = 12638714966137183276 := by decide
example : unhash 12638714966137183276 = 511 := by decide
example : hash_word 513 = 12638717165160439698 := by decide
example : unhash 12638717165160439698 = 513 := by decide
example : hash_word 1536 = 12639841965556099551 := by decide
example : unhash 12639841965556099551 = 1536 := by decide
example : hash_word 1024 = 12639279015602455519 := by decide
example : unhash 12639279015602455519 = 1024 := by decide
example : hash_word 1023 = 12639277916090827308 := by decide
example : unhash 12639277916090827308 = 1023 := by decide
example : hash_word 1025 = 12639280115114083730 := by decide
example : unhash 12639280115114083730 = 1025 := by decide
example : hash_word 3072 = 12641530815417031647 := by decide
example : unhash 12641530815417031647 = 3072 := by decide
example : hash_word 2048 = 12640404915509743583 := by decide
example : unhash 12640404915509743583 = 2048 := by decide
example : hash_word 2047 = 12640403815998115372 := by decide
example : unhash 12640403815998115372 = 2047 := by decide
example : hash_word 2049 = 12640406015021371794 := by decide
example : unhash 12640406015021371794 = 2049 := by decide
example : hash_word 6144 = 12644908515138895839 := by decide
example : unhash 12644908515138895839 = 6144 := by decide
example : hash_word 4096 = 12642656715324319711 := by decide
example : unhash 12642656715324319711 = 4096 := by decide
example : hash_word 4095 = 12642655615812691500 := by decide
example : unhash 12642655615812691500 = 4095 := by decide
example : hash_word 4097 = 12642657814835947922 := by decide
example : unhash 12642657814835947922 = 4097 := by decide
example : hash_word 12288 = 12651663914582624223 := by decide
example : unhash 12651663914582624223 = 12288 := by decide
example : hash_word 8192 = 12647160314953471967 := by decide
example : unhash 12647160314953471967 = 8192 := by decide
example : hash_word 8191 = 12647159215441843756 := by decide
example : unhash 12647159215441843756 = 8191 := by decide
example : hash_word 8193 = 12647161414465100178 := by decide
example : unhash 12647161414465100178 = 8193 := by decide
example : hash_word 24576 = 12665174713470080991 := by decide
example : unhash 12665174713470080991 = 24576 := by decide
example : hash_word 16384 = 12656167514211776479 := by decide
example : unhash 12656167514211776479 = 16384 := by decide
example : hash_word 16383 = 12656166414700148268 := by decide
example : unhash 12656166414700148268 = 16383 := by decide
example : hash_word 16385 = 12656168613723404690 := by decide
example : unhash 12656168613723404690 = 16385 := by decide
example : hash_word 49152 = 12692196311244994527 := by decide
example : unhash 12692196311244994527 = 49152 := by decide
example : hash_word 32768 = 12674181912728385503 := by decide
example : unhash 12674181912728385503 = 32768 := by decide
example : hash_word 32767 = 12674180813216757292 := by decide
example : unhash 12674180813216757292 = 32767 := by decide
example : hash_word 32769 = 12674183012240013714 := by decide
example : unhash 12674183012240013714 = 32769 := by decide
example : hash_word 98304 = 12746239506794821599 := by decide
example : unhash 12746239506794821599 = 98304 := by decide
example : hash_word 65536 = 12710210709761603551 := by decide
example : unhash 12710210709761603551 = 65536 := by decide
example : hash_word 65535 = 12710209610249975340 := by decide
example : unhash 12710209610249975340 = 65535 := by decide
example : hash_word 65537 = 12710211809273231762 := by decide
example : unhash 12710211809273231762 = 65537 := by decide
example : hash_word 196608 = 12854325897894475743 := by decide
example : unhash 12854325897894475743 = 196608 := by decide
example : hash_word 131072 = 12782268303828039647 := by decide
example : unhash 12782268303828039647 = 131072 := by decide
example : hash_word 131071 = 12782267204316411436 := by decide
example : unhash 12782267204316411436 = 131071 := by decide
example : hash_word 131073 = 12782269403339667858 := by decide
example : unhash 12782269403339667858 = 131073 := by decide
example : hash_word 393216 = 13070498680093784031 := by decide
example : unhash 13070498680093784031 = 393216 := by decide
example : hash_word 262144 = 12926383491960911839 := by decide
example : unhash 12926383491960911839 = 262144 := by decide
example : hash_word 262143 = 12926382392449283628 := by decide
example : unhash 12926382392449283628 = 262143 := by decide
example : hash_word 262145 = 12926384591472540050 := by decide
example : unhash 12926384591472540050 = 262145 := by decide
example : hash_word 786432 = 13502844244492400607 := by decide
example : unhash 13502844244492400607 = 786432 := by decide
example : hash_word 524288 = 13214613868226656223 := by decide
example : unhash 13214613868226656223 = 524288 := by decide
example : hash_word 524287 = 13214612768715028012 := by decide
example : unhash 13214612768715028012 = 524287 := by decide
example : hash_word 524289 = 13214614967738284434 := by decide
example : unhash 13214614967738284434 = 524289 := by decide
example : hash_word 1572864 = 14367535373289633759 := by decide
example : unhash 14367535373289633759 = 1572864 := by decide
example : hash_word 1048576 = 13791074620758144991 := by decide
example : unhash 13791074620758144991 = 1048576 := by decide
example : hash_word 1048575 = 13791073521246516780 := by decide
example : unhash 13791073521246516780 = 1048575 := by decide
example : hash_word 1048577 = 13791075720269773202 := by decide
example : unhash 13791075720269773202 = 1048577 := by decide
example : hash_word 3145728 = 16096917630884100063 := by decide
example : unhash 16096917630884100063 = 3145728 := by decide
example : hash_word 2097152 = 14943996125821122527 := by decide
example : unhash 14943996125821122527 = 2097152 := by decide
example : hash_word 2097151 = 14943995026309494316 := by decide
example : unhash 14943995026309494316 = 2097151 := by decide
example : hash_word 2097153 = 14943997225332750738 := by decide
example : unhash 14943997225332750738 = 2097153 := by decide
example : hash_word 6291456 = 1108938072363481055 := by decide
example : unhash 1108938072363481055 = 6291456 := by decide
example : hash_word 4194304 = 17249839135947077599 := by decide
example : unhash 17249839135947077599 = 4194304 := by decide
example : hash_word 4194303 = 17249838036435449388 := by decide
example : unhash 17249838036435449388 = 4194303 := by decide
example : hash_word 4194305 = 17249840235458705810 := by decide
example : unhash 17249840235458705810 = 4194305 := by decide
example : hash_word 12582912 = 8026467102741346271 := by decide
example : unhash 8026467102741346271 = 12582912 := by decide
example : hash_word 8388608 = 3414781082489436127 := by decide
example : unhash 3414781082489436127 = 8388608 := by decide
example : hash_word 8388607 = 3414779982977807916 := by decide
example : unhash 3414779982977807916 = 8388607 := by decide
example : hash_word 8388609 = 3414782182001064338 := by decide
example : unhash 3414782182001064338 = 8388609 := by decide
example : hash_word 25165824 = 3414781089787525087 := by decide
example : unhash 3414781089787525087 = 25165824 := by decide
example : hash_word 16777216 = 12638153122993256415 := by decide
example : unhash 12638153122993256415 = 16777216 := by decide
example : hash_word 16777215 = 12638152023481628204 := by decide
example : unhash 12638152023481628204 = 16777215 := by decide
example : hash_word 16777217 = 12638154222504884626 := by decide
example : unhash 12638154222504884626 = 16777217 := by decide
example : hash_word 50331648 = 12638153137589434335 := by decide
example : unhash 12638153137589434335 = 50331648 := by decide
example : hash_word 33554432 = 12638153130291345375 := by decide
example : unhash 12638153130291345375 = 33554432 := by decide
example : hash_word 33554431 = 12638152030779717164 := by decide
example : unhash 12638152030779717164 = 33554431 := by decide
example : hash_word 33554433 = 12638154229802973586 := by decide
example : unhash 12638154229802973586 = 33554433 := by decide
example : hash_word 100663296 = 12638153159483701215 := by decide
example : unhash 12638153159483701215 = 100663296 := by decide
example : hash_word 67108864 = 12638153144887523295 := by decide
example : unhash 12638153144887523295 = 67108864 := by decide
example : hash_word 67108863 = 12638152045375895084 := by decide
example : unhash 12638152045375895084 = 67108863 := by decide
example : hash_word 67108865 = 12638154244399151506 := by decide
example : unhash 12638154244399151506 = 67108865 := by decide
example : hash_word 201326592 = 12638153203272234975 := by decide
example : unhash 12638153203272234975 = 201326592 := by decide
example : hash_word 134217728 = 12638153174079879135 := by decide
example : unhash 12638153174079879135 = 134217728 := by decide
example : hash_word 134217727 = 12638152074568250924 := by decide
example : unhash 12638152074568250924 = 134217727 := by decide
example : hash_word 134217729 = 12638154273591507346 := by decide
example : unhash 12638154273591507346 = 134217729 := by decide
example : hash_word 402653184 = 12638153290849302495 := by decide
example : unhash 12638153290849302495 = 402653184 := by decide
example : hash_word 268435456 = 12638153232464590815 := by decide
example : unhash 12638153232464590815 = 268435456 := by decide
example : hash_word 268435455 = 12638152132952962604 := by decide
example : unhash 12638152132952962604 = 268435455 := by decide
example : hash_word 268435457 = 12638154331976219026 := by decide
example : unhash 12638154331976219026 = 268435457 := by decide
example : hash_word 805306368 = 12638153466003437535 := by decide
example : unhash 12638153466003437535 = 805306368 := by decide
example : hash_word 536870912 = 12638153349234014175 := by decide
example : unhash 12638153349234014175 = 536870912 := by decide
example : hash_word 536870911 = 12638152249722385964 := by decide
example : unhash 12638152249722385964 = 536870911 := by decide
example : hash_word 536870913 = 12638154448745642386 := by decide
example : unhash 12638154448745642386 = 536870913 := by decide
example : hash_word 1610612736 = 12638153816311707615 := by decide
example : unhash 12638153816311707615 = 1610612736 := by decide
example : hash_word 1073741824 = 12638153582772860895 := by decide
example : unhash 12638153582772860895 = 1073741824 := by decide
example : hash_word 1073741823 = 12638152483261232684 := by decide
example : unhash 12638152483261232684 = 1073741823 := by decide
example : hash_word 1073741825 = 12638154682284489106 := by decide
example : unhash 12638154682284489106 = 1073741825 := by decide
example : hash_word 3221225472 = 12638154516928247775 := by decide
example : unhash 12638154516928247775 = 3221225472 := by decide
example : hash_word 2147483648 = 12638154049850554335 := by decide
example : unhash 12638154049850554335 = 2147483648 := by decide
example : hash_word 2147483647 = 12638152950338926124 := by decide
example : unhash 12638152950338926124 = 2147483647 := by decide
example : hash_word 2147483649 = 12638155149362182546 := by decide
example : unhash 12638155149362182546 = 2147483649 := by decide
example : hash_word 6442450944 = 12638155918161328095 := by decide
example : unhash 12638155918161328095 = 6442450944 := by decide
example : hash_word 4294967296 = 12638154984005941215 := by decide
example : unhash 12638154984005941215 = 4294967296 := by decide
example : hash_word 4294967295 = 12638153884494313004 := by decide
example : unhash 12638153884494313004 = 4294967295 := by decide
example : hash_word 4294967297 = 12638156083517569426 := by decide
example : unhash 12638156083517569426 = 4294967297 := by decide
example : hash_word 12884901888 = 12638158720627488735 := by decide
example : unhash 12638158720627488735 = 12884901888 := by decide
example : hash_word 8589934592 = 12638156852316714975 := by decide
example : unhash 12638156852316714975 = 8589934592 := by decide
example : hash_word 8589934591 = 12638155752805086764 := by decide
example : unhash 12638155752805086764 = 8589934591 := by decide
example : hash_word 8589934593 = 12638157951828343186 := by decide
example : unhash 12638157951828343186 = 8589934593 := by decide
example : hash_word 25769803776 = 12638164325559810015 := by decide
example : unhash 12638164325559810015 = 25769803776 := by decide
example : hash_word 17179869184 = 12638160588938262495 := by decide
example : unhash 12638160588938262495 = 17179869184 := by decide
example : hash_word 17179869183 = 12638159489426634284 := by decide
example : unhash 12638159489426634284 = 17179869183 := by decide
example : hash_word 17179869185 = 12638161688449890706 := by decide
example : unhash 12638161688449890706 = 17179869185 := by decide
example : hash_word 51539607552 = 12638175535424452575 := by decide
example : unhash 12638175535424452575 = 51539607552 := by decide
example : hash_word 34359738368 = 12638168062181357535 := by decide
example : unhash 12638168062181357535 = 34359738368 := by decide
example : hash_word 34359738367 = 12638166962669729324 := by decide
example : unhash 12638166962669729324 = 34359738367 := by decide
example : hash_word 34359738369 = 12638169161692985746 := by decide
example : unhash 12638169161692985746 = 34359738369 := by decide
example : hash_word 103079215104 = 12638197955153737695 := by decide
example : unhash 12638197955153737695 = 103079215104 := by decide
example : hash_word 68719476736 = 12638183008667547615 := by decide
example : unhash 12638183008667547615 = 68719476736 := by decide
example : hash_word 68719476735 = 12638181909155919404 := by decide
example : unhash 12638181909155919404 = 68719476735 := by decide
example : hash_word 68719476737 = 12638184108179175826 := by decide
example : unhash 12638184108179175826 = 68719476737 := by decide
example : hash_word 206158430208 = 12638242794612307935 := by decide
example : unhash 12638242794612307935 = 206158430208 := by decide
example : hash_word 137438953472 = 12638212901639927775 := by decide
example : unhash 12638212901639927775 = 137438953472 := by decide
example : hash_word 137438953471 = 12638211802128299564 := by decide
example : unhash 12638211802128299564 = 137438953471 := by decide
example : hash_word 137438953473 = 12638214001151555986 := by decide
example : unhash 12638214001151555986 = 137438953473 := by decide
example : hash_word 412316860416 = 12638332473529448415 := by decide
example : unhash 12638332473529448415 = 412316860416 := by decide
example : hash_word 274877906944 = 12638272687584688095 := by decide
example : unhash 12638272687584688095 = 274877906944 := by decide
example : hash_word 274877906943 = 12638271588073059884 := by decide
example : unhash 12638271588073059884 = 274877906943 := by decide
example : hash_word 274877906945 = 12638273787096316306 := by decide
example : unhash 12638273787096316306 = 274877906945 := by decide
example : hash_word 824633720832 = 12638511831363729375 := by decide
example : unhash 12638511831363729375 = 824633720832 := by decide
example : hash_word 549755813888 = 12638392259474208735 := by decide
example : unhash 12638392259474208735 = 549755813888 := by decide
example : hash_word 549755813887 = 12638391159962580524 := by decide
example : unhash 12638391159962580524 = 549755813887 := by decide
example : hash_word 549755813889 = 12638393358985836946 := by decide
example : unhash 12638393358985836946 = 549755813889 := by decide
example : hash_word 1649267441664 = 12638870547032291295 := by decide
example : unhash 12638870547032291295 = 1649267441664 := by decide
example : hash_word 1099511627776 = 12638631403253250015 := by decide
example : unhash 12638631403253250015 = 1099511627776 := by decide
example : hash_word 1099511627775 = 12638630303741621804 := by decide
example : unhash 12638630303741621804 = 1099511627775 := by decide
example : hash_word 1099511627777 = 12638632502764878226 := by decide
example : unhash 12638632502764878226 = 1099511627777 := by decide
example : hash_word 3298534883328 = 12639587978369415135 := by decide
example : unhash 12639587978369415135 = 3298534883328 := by decide
example : hash_word 2199023255552 = 12639109690811332575 := by decide
example : unhash 12639109690811332575 = 2199023255552 := by decide
example : hash_word 2199023255551 = 12639108591299704364 := by decide
example : unhash 12639108591299704364 = 2199023255551 := by decide
example : hash_word 2199023255553 = 12639110790322960786 := by decide
example : unhash 12639110790322960786 = 2199023255553 := by decide
example : hash_word 6597069766656 = 12641022841043662815 := by decide
example : unhash 12641022841043662815 = 6597069766656 := by decide
example : hash_word 4398046511104 = 12640066265927497695 := by decide
example : unhash 12640066265927497695 = 4398046511104 := by decide
example : hash_word 4398046511103 = 12640065166415869484 := by decide
example : unhash 12640065166415869484 = 4398046511103 := by decide
example : hash_word 4398046511105 = 12640067365439125906 := by decide
example : unhash 12640067365439125906 = 4398046511105 := by decide
example : hash_word 13194139533312 = 12643892566392158175 := by decide
example : unhash 12643892566392158175 = 13194139533312 := by decide
example : hash_word 8796093022208 = 12641979416159827935 := by decide
example : unhash 12641979416159827935 = 8796093022208 := by decide
example : hash_word 8796093022207 = 12641978316648199724 := by decide
example : unhash 12641978316648199724 = 8796093022207 := by decide
example : hash_word 8796093022209 = 12641980515671456146 := by decide
example : unhash 12641980515671456146 = 8796093022209 := by decide
example : hash_word 26388279066624 = 12649632017089148895 := by decide
example : unhash 12649632017089148895 = 26388279066624 := by decide
example : hash_word 17592186044416 = 12645805716624488415 := by decide
example : unhash 12645805716624488415 = 17592186044416 := by decide
example : hash_word 17592186044415 = 12645804617112860204 := by decide
example : unhash 12645804617112860204 = 17592186044415 := by decide
example : hash_word 17592186044417 = 12645806816136116626 := by decide
example : unhash 12645806816136116626 = 17592186044417 := by decide
example : hash_word 52776558133248 = 12661110918483130335 := by decide
example : unhash 12661110918483130335 = 52776558133248 := by decide
example : hash_word 35184372088832 = 12653458317553809375 := by decide
example : unhash 12653458317553809375 = 35184372088832 := by decide
example : hash_word 35184372088831 = 12653457218042181164 := by decide
example : unhash 12653457218042181164 = 35184372088831 := by decide
example : hash_word 35184372088833 = 12653459417065437586 := by decide
example : unhash 12653459417065437586 = 35184372088833 := by decide
example : hash_word 105553116266496 = 12684068721271093215 := by decide
example : unhash 12684068721271093215 = 105553116266496 := by decide
example : hash_word 70368744177664 = 12668763519412451295 := by decide
example : unhash 12668763519412451295 = 70368744177664 := by decide
example : hash_word 70368744177663 = 12668762419900823084 := by decide
example : unhash 12668762419900823084 = 70368744177663 := by decide
example : hash_word 70368744177665 = 12668764618924079506 := by decide
example : unhash 12668764618924079506 = 70368744177665 := by decide
example : hash_word 211106232532992 = 12729984326847018975 := by decide
example : unhash 12729984326847018975 = 211106232532992 := by decide
example : hash_word 140737488355328 = 12699373923129735135 := by decide
example : unhash 12699373923129735135 = 140737488355328 := by decide
example : hash_word 140737488355327 = 12699372823618106924 := by decide
example : unhash 12699372823618106924 = 140737488355327 := by decide
example : hash_word 140737488355329 = 12699375022641363346 := by decide
example : unhash 12699375022641363346 = 140737488355329 := by decide
example : hash_word 422212465065984 = 12821815537998870495 := by decide
example : unhash 12821815537998870495 = 422212465065984 := by decide
example : hash_word 281474976710656 = 12760594730564302815 := by decide
example : unhash 12760594730564302815 = 281474976710656 := by decide
example : hash_word 281474976710655 = 12760593631052674604 := by decide
example : unhash 12760593631052674604 = 281474976710655 := by decide
example : hash_word 281474976710657 = 12760595830075931026 := by decide
example : unhash 12760595830075931026 = 281474976710657 := by decide
example : hash_word 844424930131968 = 13005477960302573535 := by decide
example : unhash 13005477960302573535 = 844424930131968 := by decide
example : hash_word 562949953421312 = 12883036345433438175 := by decide
example : unhash 12883036345433438175 = 562949953421312 := by decide
example : hash_word 562949953421311 = 12883035245921809964 := by decide
example : unhash 12883035245921809964 = 562949953421311 := by decide
example : hash_word 562949953421313 = 12883037444945066386 := by decide
example : unhash 12883037444945066386 = 562949953421313 := by decide
example : hash_word 1688849860263936 = 13372802804909979615 := by decide
example : unhash 13372802804909979615 = 1688849860263936 := by decide
example : hash_word 1125899906842624 = 13127919575171708895 := by decide
example : unhash 13127919575171708895 = 1125899906842624 := by decide
example : hash_word 1125899906842623 = 13127918475660080684 := by decide
example : unhash 13127918475660080684 = 1125899906842623 := by decide
example : hash_word 1125899906842625 = 13127920674683337106 := by decide
example : unhash 13127920674683337106 = 1125899906842625 := by decide
example : hash_word 3377699720527872 = 14107452494124791775 := by decide
example : unhash 14107452494124791775 = 3377699720527872 := by decide
example : hash_word 2251799813685248 = 13617686034648250335 := by decide
example : unhash 13617686034648250335 = 2251799813685248 := by decide
example : hash_word 2251799813685247 = 13617684935136622124 := by decide
example : unhash 13617684935136622124 = 2251799813685247 := by decide
example : hash_word 2251799813685249 = 13617687134159878546 := by decide
example : unhash 13617687134159878546 = 2251799813685249 := by decide
example : hash_word 6755399441055744 = 15576751872554416095 := by decide
example : unhash 15576751872554416095 = 6755399441055744 := by decide
example : hash_word 4503599627370496 = 14597218953601333215 := by decide
example : unhash 14597218953601333215 = 4503599627370496 := by decide
example : hash_word 4503599627370495 = 14597217854089705004 := by decide
example : unhash 14597217854089705004 = 4503599627370495 := by decide
example : hash_word 4503599627370497 = 14597220053112961426 := by decide
example : unhash 14597220053112961426 = 4503599627370497 := by decide
example : hash_word 13510798882111488 = 68606555704113119 := by decide
example : unhash 68606555704113119 = 13510798882111488 := by decide
example : hash_word 9007199254740992 = 16556284791507498975 := by decide
example : unhash 16556284791507498975 = 9007199254740992 := by decide
example : hash_word 9007199254740991 = 16556283691995870764 := by decide
example : unhash 16556283691995870764 = 9007199254740991 := by decide
example : hash_word 9007199254740993 = 16556285891019127186 := by decide
example : unhash 16556285891019127186 = 9007199254740993 := by decide
example : hash_word 27021597764222976 = 5945804069422610399 := by decide
example : unhash 5945804069422610399 = 27021597764222976 := by decide
example : hash_word 18014398509481984 = 2027672393610278879 := by decide
example : unhash 2027672393610278879 = 18014398509481984 := by decide
example : hash_word 18014398509481983 = 2027671294098650668 := by decide
example : unhash 2027671294098650668 = 18014398509481983 := by decide
example : hash_word 18014398509481985 = 2027673493121907090 := by decide
example : unhash 2027673493121907090 = 18014398509481985 := by decide
example : hash_word 54043195528445952 = 17700199096859604959 := by decide
example : unhash 17700199096859604959 = 54043195528445952 := by decide
example : hash_word 36028797018963968 = 9863935745234941919 := by decide
example : unhash 9863935745234941919 = 36028797018963968 := by decide
example : hash_word 36028797018963967 = 9863934645723313708 := by decide
example : unhash 9863934645723313708 = 36028797018963967 := by decide
example : hash_word 36028797018963969 = 9863936844746570130 := by decide
example : unhash 9863936844746570130 = 36028797018963969 := by decide
example : hash_word 108086391056891904 = 4315501004314490847 := by decide
example : unhash 4315501004314490847 = 108086391056891904 := by decide
example : hash_word 72057594037927936 = 7089718374774716383 := by decide
example : unhash 7089718374774716383 = 72057594037927936 := by decide
example : hash_word 72057594037927935 = 7089717275263088172 := by decide
example : unhash 7089717275263088172 = 72057594037927935 := by decide
example : hash_word 72057594037927937 = 7089719474286344594 := by decide
example : unhash 7089719474286344594 = 72057594037927937 := by decide
example : hash_word 216172782113783808 = 14439592966643365855 := by decide
example : unhash 14439592966643365855 = 216172782113783808 := by decide
example : hash_word 144115188075855872 = 1541283633854265311 := by decide
example : unhash 1541283633854265311 = 144115188075855872 := by decide
example : hash_word 144115188075855871 = 1541282534342637100 := by decide
example : unhash 1541282534342637100 = 144115188075855871 := by decide
example : hash_word 144115188075855873 = 1541284733365893522 := by decide
example : unhash 1541284733365893522 = 144115188075855873 := by decide
example : hash_word 432345564227567616 = 16241032817591564255 := by decide
example : unhash 16241032817591564255 = 432345564227567616 := by decide
example : hash_word 288230376151711744 = 8891158225722914783 := by decide
example : unhash 8891158225722914783 = 288230376151711744 := by decide
example : hash_word 288230376151711743 = 8891157126211286572 := by decide
example : unhash 8891157126211286572 = 288230376151711743 := by decide
example : hash_word 288230376151711745 = 8891159325234542994 := by decide
example : unhash 8891159325234542994 = 288230376151711745 := by decide
example : hash_word 864691128455135232 = 1397168445778409439 := by decide
example : unhash 1397168445778409439 = 864691128455135232 := by decide
example : hash_word 576460752303423488 = 5144163335750662111 := by decide
example : unhash 5144163335750662111 = 576460752303423488 := by decide
example : hash_word 576460752303423487 = 5144162236239033900 := by decide
example : unhash 5144162236239033900 = 576460752303423487 := by decide
example : hash_word 576460752303423489 = 5144164435262290322 := by decide
example : unhash 5144164435262290322 = 576460752303423489 := by decide
example : hash_word 1729382256910270464 = 8602927849571203039 := by decide
example : unhash 8602927849571203039 = 1729382256910270464 := by decide
example : hash_word 1152921504606846976 = 16096917629515708383 := by decide
example : unhash 16096917629515708383 = 1152921504606846976 := by decide
example : hash_word 1152921504606846975 = 16096916530004080172 := by decide
example : unhash 16096916530004080172 = 1152921504606846975 := by decide
example : hash_word 1152921504606846977 = 16096918729027336594 := by decide
example : unhash 16096918729027336594 = 1152921504606846977 := by decide
example : hash_word 3458764513820540928 = 4567702583447238623 := by decide
example : unhash 4567702583447238623 = 3458764513820540928 := by decide
example : hash_word 2305843009213693952 = 1108938069626697695 := by decide
example : unhash 1108938069626697695 = 2305843009213693952 := by decide
example : hash_word 2305843009213693951 = 1108936970115069484 := by decide
example : unhash 1108936970115069484 = 2305843009213693951 := by decide
example : hash_word 2305843009213693953 = 1108939169138325906 := by decide
example : unhash 1108939169138325906 = 2305843009213693953 := by decide
example : hash_word 6917529027641081856 = 14943996124908861407 := by decide
example : unhash 14943996124908861407 = 6917529027641081856 := by decide
example : hash_word 4611686018427387904 = 8026467097267779551 := by decide
example : unhash 8026467097267779551 = 4611686018427387904 := by decide
example : hash_word 4611686018427387903 = 8026465997756151340 := by decide
example : unhash 8026465997756151340 = 4611686018427387903 := by decide
example : hash_word 4611686018427387905 = 8026468196779407762 := by decide
example : unhash 8026468196779407762 = 4611686018427387905 := by decide
example : hash_word 13835058055282163712 = 17249839134122555359 := by decide
example : unhash 17249839134122555359 = 13835058055282163712 := by decide
example : hash_word 9223372036854775809 = 3414782178352019858 := by decide
example : unhash 3414782178352019858 = 9223372036854775809 := by decide
example : (hash_word 81985529216486895).toNat % 1 = (hash_word 81985529216486896).toNat % 1 := by decide
example : (hash_word 81985529216486895).toNat % 2 = (hash_word 81985529216486897).toNat % 2 := by decide
example : (hash_word 81985529216486895).toNat % 2 ≠ (hash_word 81985529216486894).toNat % 2 := by decide
example : (hash_word 81985529216486895).toNat % 4 = (hash_word 81985529216486899).toNat % 4 := by decide
example : (hash_word 81985529216486895).toNat % 4 ≠ (hash_word 81985529216486894).toNat % 4 := by decide
example : (hash_word 81985529216486895).toNat % 8 = (hash_word 81985529216486903).toNat % 8 := by decide
example : (hash_word 81985529216486895).toNat % 8 ≠ (hash_word 81985529216486894).toNat % 8 := by decide
example : (hash_word 81985529216486895).toNat % 16 = (hash_word 81985529216486911).toNat % 16 := by decide
example : (hash_word 81985529216486895).toNat % 16 ≠ (hash_word 81985529216486894).toNat % 16 := by decide
example : (hash_word 81985529216486895).toNat % 32 = (hash_word 81985529216486927).toNat % 32 := by decide
example : (hash_word 81985529216486895).toNat % 32 ≠ (hash_word 81985529216486894).toNat % 32 := by decide
example : (hash_word 81985529216486895).toNat % 64 = (hash_word 81985529216486959).toNat % 64 := by decide
example : (hash_word 81985529216486895).toNat % 64 ≠ (hash_word 81985529216486894).toNat % 64 := by decide
example : (hash_word 81985529216486895).toNat % 128 = (hash_word 81985529216487023).toNat % 128 := by decide
example : (hash_word 81985529216486895).toNat % 128 ≠ (hash_word 81985529216486894).toNat % 128 := by decide
example : (hash_word 81985529216486895).toNat % 256 = (hash_word 81985529216487151).toNat % 256 := by decide
example : (hash_word 81985529216486895).toNat % 256 ≠ (hash_word 81985529216486894).toNat % 256 := by decide
example : (hash_word 81985529216486895).toNat % 512 = (hash_word 81985529216487407).toNat % 512 := by decide
example : (hash_word 81985529216486895).toNat % 512 ≠ (hash_word 81985529216486894).toNat % 512 := by decide
example : (hash_word 81985529216486895).toNat % 1024 = (hash_word 81985529216487919).toNat % 1024 := by decide
example : (hash_word 81985529216486895).toNat % 1024 ≠ (hash_word 81985529216486894).toNat % 1024 := by decide
example : (hash_word 81985529216486895).toNat % 2048 = (hash_word 81985529216488943).toNat % 2048 := by decide
example : (hash_word 81985529216486895).toNat % 2048 ≠ (hash_word 81985529216486894).toNat % 2048 := by decide
example : (hash_word 81985529216486895).toNat % 4096 = (hash_word 81985529216490991).toNat % 4096 := by decide
example : (hash_word 81985529216486895).toNat % 4096 ≠ (hash_word 81985529216486894).toNat % 4096 := by decide
example : (hash_word 81985529216486895).toNat % 8192 = (hash_word 81985529216495087).toNat % 8192 := by decide
example : (hash_word 81985529216486895).toNat % 8192 ≠ (hash_word 81985529216486894).toNat % 8192 := by decide
example : (hash_word 81985529216486895).toNat % 16384 = (hash_word 81985529216503279).toNat % 16384 := by decide
example : (hash_word 81985529216486895).toNat % 16384 ≠ (hash_word 81985529216486894).toNat % 16384 := by decide
example : (hash_word 81985529216486895).toNat % 32768 = (hash_word 81985529216519663).toNat % 32768 := by decide
example : (hash_word 81985529216486895).toNat % 32768 ≠ (hash_word 81985529216486894).toNat % 32768 := by decide
example : (hash_word 81985529216486895).toNat % 65536 = (hash_word 81985529216552431).toNat % 65536 := by decide
example : (hash_word 81985529216486895).toNat % 65536 ≠ (hash_word 81985529216486894).toNat % 65536 := by decide
example : (hash_word 81985529216486895).toNat % 131072 = (hash_word 81985529216617967).toNat % 131072 := by decide
example : (hash_word 81985529216486895).toNat % 131072 ≠ (hash_word 81985529216486894).toNat % 131072 := by decide
example : (hash_word 81985529216486895).toNat % 262144 = (hash_word 81985529216749039).toNat % 262144 := by decide
example : (hash_word 81985529216486895).toNat % 262144 ≠ (hash_word 81985529216486894).toNat % 262144 := by decide
example : (hash_word 81985529216486895).toNat % 524288 = (hash_word 81985529217011183).toNat % 524288 := by decide
example : (hash_word 81985529216486895).toNat % 524288 ≠ (hash_word 81985529216486894).toNat % 524288 := by decide
example : (hash_word 81985529216486895).toNat % 1048576 = (hash_word 81985529217535471).toNat % 1048576 := by decide
example : (hash_word 81985529216486895).toNat % 1048576 ≠ (hash_word 81985529216486894).toNat % 1048576 := by decide
example : (hash_word 81985529216486895).toNat % 2097152 = (hash_word 81985529218584047).toNat % 2097152 := by decide
example : (hash_word 81985529216486895).toNat % 2097152 ≠ (hash_word 81985529216486894).toNat % 2097152 := by decide
example : (hash_word 81985529216486895).toNat % 4194304 = (hash_word 81985529220681199).toNat % 4194304 := by decide
example : (hash_word 81985529216486895).toNat % 4194304 ≠ (hash_word 81985529216486894).toNat % 4194304 := by decide
example : (hash_word 81985529216486895).toNat % 8388608 = (hash_word 81985529224875503).toNat % 8388608 := by decide
example : (hash_word 81985529216486895).toNat % 8388608 ≠ (hash_word 81985529216486894).toNat % 8388608 := by decide
example : (hash_word 81985529216486895).toNat % 16777216 = (hash_word 81985529233264111).toNat % 16777216 := by decide
example : (hash_word 81985529216486895).toNat % 16777216 ≠ (hash_word 81985529216486894).toNat % 16777216 := by decide
example : (hash_word 81985529216486895).toNat % 33554432 = (hash_word 81985529250041327).toNat % 33554432 := by decide
example : (hash_word 81985529216486895).toNat % 33554432 ≠ (hash_word 81985529216486894).toNat % 33554432 := by decide
example : (hash_word 81985529216486895).toNat % 67108864 = (hash_word 81985529283595759).toNat % 67108864 := by decide
example : (hash_word 81985529216486895).toNat % 67108864 ≠ (hash_word 81985529216486894).toNat % 67108864 := by decide
example : (hash_word 81985529216486895).toNat % 134217728 = (hash_word 81985529350704623).toNat % 134217728 := by decide
example : (hash_word 81985529216486895).toNat % 134217728 ≠ (hash_word 81985529216486894).toNat % 134217728 := by decide
example : (hash_word 81985529216486895).toNat % 268435456 = (hash_word 81985529484922351).toNat % 268435456 := by decide
example : (hash_word 81985529216486895).toNat % 268435456 ≠ (hash_word 81985529216486894).toNat % 268435456 := by decide
example : (hash_word 81985529216486895).toNat % 536870912 = (hash_word 81985529753357807).toNat % 536870912 := by decide
example : (hash_word 81985529216486895).toNat % 536870912 ≠ (hash_word 81985529216486894).toNat % 536870912 := by decide
example : (hash_word 81985529216486895).toNat % 1073741824 = (hash_word 81985530290228719).toNat % 1073741824 := by decide
example : (hash_word 81985529216486895).toNat % 1073741824 ≠ (hash_word 81985529216486894).toNat % 1073741824 := by decide
example : (hash_word 81985529216486895).toNat % 2147483648 = (hash_word 81985531363970543).toNat % 2147483648 := by decide
example : (hash_word 81985529216486895).toNat % 2147483648 ≠ (hash_word 81985529216486894).toNat % 2147483648 := by decide
example : (hash_word 81985529216486895).toNat % 4294967296 = (hash_word 81985533511454191).toNat % 4294967296 := by decide
example : (hash_word 81985529216486895).toNat % 4294967296 ≠ (hash_word 81985529216486894).toNat % 4294967296 := by decide
example : (hash_word 81985529216486895).toNat % 8589934592 = (hash_word 81985537806421487).toNat % 8589934592 := by decide
example : (hash_word 81985529216486895).toNat % 8589934592 ≠ (hash_word 81985529216486894).toNat % 8589934592 := by decide
example : (hash_word 81985529216486895).toNat % 17179869184 = (hash_word 81985546396356079).toNat % 17179869184 := by decide
example : (hash_word 81985529216486895).toNat % 17179869184 ≠ (hash_word 81985529216486894).toNat % 17179869184 := by decide
example : (hash_word 81985529216486895).toNat % 34359738368 = (hash_word 81985563576225263).toNat % 34359738368 := by decide
example : (hash_word 81985529216486895).toNat % 34359738368 ≠ (hash_word 81985529216486894).toNat % 34359738368 := by decide
example : (hash_word 81985529216486895).toNat % 68719476736 = (hash_word 81985597935963631).toNat % 68719476736 := by decide
example : (hash_word 81985529216486895).toNat % 68719476736 ≠ (hash_word 81985529216486894).toNat % 68719476736 := by decide
example : (hash_word 81985529216486895).toNat % 137438953472 = (hash_word 81985666655440367).toNat % 137438953472 := by decide
example : (hash_word 81985529216486895).toNat % 137438953472 ≠ (hash_word 81985529216486894).toNat % 137438953472 := by decide
example : (hash_word 81985529216486895).toNat % 274877906944 = (hash_word 81985804094393839).toNat % 274877906944 := by decide
example : (hash_word 81985529216486895).toNat % 274877906944 ≠ (hash_word 81985529216486894).toNat % 274877906944 := by decide
example : (hash_word 81985529216486895).toNat % 549755813888 = (hash_word 81986078972300783).toNat % 549755813888 := by decide
example : (hash_word 81985529216486895).toNat % 549755813888 ≠ (hash_word 81985529216486894).toNat % 549755813888 := by decide
example : (hash_word 81985529216486895).toNat % 1099511627776 = (hash_word 81986628728114671).toNat % 1099511627776 := by decide
example : (hash_word 81985529216486895).toNat % 1099511627776 ≠ (hash_word 81985529216486894).toNat % 1099511627776 := by decide
example : (hash_word 81985529216486895).toNat % 2199023255552 = (hash_word 81987728239742447).toNat % 2199023255552 := by decide
example : (hash_word 81985529216486895).toNat % 2199023255552 ≠ (hash_word 81985529216486894).toNat % 2199023255552 := by decide
example : (hash_word 81985529216486895).toNat % 4398046511104 = (hash_word 81989927262997999).toNat % 4398046511104 := by decide
example : (hash_word 81985529216486895).toNat % 4398046511104 ≠ (hash_word 81985529216486894).toNat % 4398046511104 := by decide
example : (hash_word 81985529216486895).toNat % 8796093022208 = (hash_word 81994325309509103).toNat % 8796093022208 := by decide
example : (hash_word 81985529216486895).toNat % 8796093022208 ≠ (hash_word 81985529216486894).toNat % 8796093022208 := by decide
example : (hash_word 81985529216486895).toNat % 17592186044416 = (hash_word 82003121402531311).toNat % 17592186044416 := by decide
example : (hash_word 81985529216486895).toNat % 17592186044416 ≠ (hash_word 81985529216486894).toNat % 17592186044416 := by decide
example : (hash_word 81985529216486895).toNat % 35184372088832 = (hash_word 82020713588575727).toNat % 35184372088832 := by decide
example : (hash_word 81985529216486895).toNat % 35184372088832 ≠ (hash_word 81985529216486894).toNat % 35184372088832 := by decide
example : (hash_word 81985529216486895).toNat % 70368744177664 = (hash_word 82055897960664559).toNat % 70368744177664 := by decide
example : (hash_word 81985529216486895).toNat % 70368744177664 ≠ (hash_word 81985529216486894).toNat % 70368744177664 := by decide
example : (hash_word 81985529216486895).toNat % 140737488355328 = (hash_word 82126266704842223).toNat % 140737488355328 := by decide
example : (hash_word 81985529216486895).toNat % 140737488355328 ≠ (hash_word 81985529216486894).toNat % 140737488355328 := by decide
example : (hash_word 81985529216486895).toNat % 281474976710656 = (hash_word 82267004193197551).toNat % 281474976710656 := by decide
example : (hash_word 81985529216486895).toNat % 281474976710656 ≠ (hash_word 81985529216486894).toNat % 281474976710656 := by decide
example : (hash_word 81985529216486895).toNat % 562949953421312 = (hash_word 82548479169908207).toNat % 562949953421312 := by decide
example : (hash_word 81985529216486895).toNat % 562949953421312 ≠ (hash_word 81985529216486894).toNat % 562949953421312 := by decide
example : (hash_word 81985529216486895).toNat % 1125899906842624 = (hash_word 83111429123329519).toNat % 1125899906842624 := by decide
example : (hash_word 81985529216486895).toNat % 1125899906842624 ≠ (hash_word 81985529216486894).toNat % 1125899906842624 := by decide
example : (hash_word 81985529216486895).toNat % 2251799813685248 = (hash_word 84237329030172143).toNat % 2251799813685248 := by decide
example : (hash_word 81985529216486895).toNat % 2251799813685248 ≠ (hash_word 81985529216486894).toNat % 2251799813685248 := by decide
example : (hash_word 81985529216486895).toNat % 4503599627370496 = (hash_word 86489128843857391).toNat % 4503599627370496 := by decide
example : (hash_word 81985529216486895).toNat % 4503599627370496 ≠ (hash_word 81985529216486894).toNat % 4503599627370496 := by decide
example : (hash_word 81985529216486895).toNat % 9007199254740992 = (hash_word 90992728471227887).toNat % 9007199254740992 := by decide
example : (hash_word 81985529216486895).toNat % 9007199254740992 ≠ (hash_word 81985529216486894).toNat % 9007199254740992 := by decide
example : (hash_word 81985529216486895).toNat % 18014398509481984 = (hash_word 99999927725968879).toNat % 18014398509481984 := by decide
example : (hash_word 81985529216486895).toNat % 18014398509481984 ≠ (hash_word 81985529216486894).toNat % 18014398509481984 := by decide
example : (hash_word 81985529216486895).toNat % 36028797018963968 = (hash_word 118014326235450863).toNat % 36028797018963968 := by decide
example : (hash_word 81985529216486895).toNat % 36028797018963968 ≠ (hash_word 81985529216486894).toNat % 36028797018963968 := by decide
example : (hash_word 81985529216486895).toNat % 72057594037927936 = (hash_word 154043123254414831).toNat % 72057594037927936 := by decide
example : (hash_word 81985529216486895).toNat % 72057594037927936 ≠ (hash_word 81985529216486894).toNat % 72057594037927936 := by decide
example : (hash_word 81985529216486895).toNat % 144115188075855872 = (hash_word 226100717292342767).toNat % 144115188075855872 := by decide
example : (hash_word 81985529216486895).toNat % 144115188075855872 ≠ (hash_word 81985529216486894).toNat % 144115188075855872 := by decide
example : (hash_word 81985529216486895).toNat % 288230376151711744 = (hash_word 370215905368198639).toNat % 288230376151711744 := by decide
example : (hash_word 81985529216486895).toNat % 288230376151711744 ≠ (hash_word 81985529216486894).toNat % 288230376151711744 := by decide
example : (hash_word 81985529216486895).toNat % 576460752303423488 = (hash_word 658446281519910383).toNat % 576460752303423488 := by decide
example : (hash_word 81985529216486895).toNat % 576460752303423488 ≠ (hash_word 81985529216486894).toNat % 576460752303423488 := by decide
example : (hash_word 81985529216486895).toNat % 1152921504606846976 = (hash_word 1234907033823333871).toNat % 1152921504606846976 := by decide
example : (hash_word 81985529216486895).toNat % 1152921504606846976 ≠ (hash_word 81985529216486894).toNat % 1152921504606846976 := by decide
example : (hash_word 81985529216486895).toNat % 2305843009213693952 = (hash_word 2387828538430180847).toNat % 2305843009213693952 := by decide
example : (hash_word 81985529216486895).toNat % 2305843009213693952 ≠ (hash_word 81985529216486894).toNat % 2305843009213693952 := by decide
example : (hash_word 81985529216486895).toNat % 4611686018427387904 = (hash_word 4693671547643874799).toNat % 4611686018427387904 := by decide
example : (hash_word 81985529216486895).toNat % 4611686018427387904 ≠ (hash_word 81985529216486894).toNat % 4611686018427387904 := by decide
example : (hash_word 81985529216486895).toNat % 9223372036854775808 = (hash_word 9305357566071262703).toNat % 9223372036854775808 := by decide
example : (hash_word 81985529216486895).toNat % 9223372036854775808 ≠ (hash_word 81985529216486894).toNat % 9223372036854775808 := by decide
example : (hash_word 81985529216486895).toNat % 18446744073709551616 = (hash_word 81985529216486895).toNat % 18446744073709551616 := by decide
example : (hash_word 81985529216486895).toNat % 18446744073709551616 ≠ (hash_word 81985529216486894).toNat % 18446744073709551616 := by decide
#print axioms source_route
#print axioms prime_inverse
#print axioms inverse_prime
#print axioms offset_inverse
#print axioms affine_rank
#print axioms hash_rank
#print axioms hash_stride
#print axioms inverse_left
#print axioms inverse_right
#print axioms full_equality
#print axioms preimage_unique
#print axioms inverse_rank
#print axioms modulus_dvd
#print axioms hash_low
#print axioms inverse_low
#print axioms add_mod_congr
#print axioms mul_mod_congr
#print axioms hash_low_congr
#print axioms inverse_low_congr
#print axioms low_equality
#print axioms mask_equality
#print axioms low_preimage_unique
end Vesper.DdcGuestWordHashProof
