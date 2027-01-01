import WasmLebRoundtripExtract
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Vesper.WasmLebRoundtrip.Encoder
-- Standalone replay of the exact original encoder correspondence lemmas.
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

theorem shr_nat (v : UInt64) : (v >>> (7:UInt64)).toNat = v.toNat / 128 := by
  change (v.toBitVec >>> (7:Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

def digits : Nat → UInt64 → Array UInt8
  | 0, _ => #[]
  | n+1, v => if (v >>> (7:UInt64)) = 0 then #[low v]
    else #[low v ||| 128] ++ digits n ((v >>> (7:UInt64)))

theorem digits_length (n : Nat) (v : UInt64) :
    (digits (n+1) v).size ≤ n+1 ∧ 0 < (digits (n+1) v).size := by
  induction n generalizing v with
  | zero => simp [digits]; split <;> simp
  | succ n ih =>
    rw [digits]
    split
    · simp
    · have h := ih ((v >>> (7:UInt64)))
      simp only [Array.size_append, Array.size_singleton]
      omega

theorem shift_zero_iff (v : UInt64) :
    v >>> (7:UInt64)=0 ↔ v.toNat<128 := by
  rw [←UInt64.toNat_inj,shr_nat]
  change v.toNat/128=0 ↔ _
  omega

theorem step_bound (v : UInt64) (k : Nat) (h:v.toNat<128^(k+1)) :
    (v >>> (7:UInt64)).toNat<128^k := by
  rw [shr_nat,Nat.div_lt_iff_lt_mul (by decide)]
  rw [Nat.pow_succ] at h
  exact h

theorem ofInt7 : UInt64.ofInt 7=7 := by decide

theorem emit_stop (fuel : Nat) (v : UInt64) (buf : Array UInt8) (h:v >>> (7:UInt64)=0) :
    «$block_uleb_5$fuel» (m := Option) (fuel+3) v buf=some ((),buf.push (low v)) := by
  simp [«$block_uleb_5$fuel»,low,ofInt7,h]

theorem emit_step (fuel : Nat) (v : UInt64) (buf : Array UInt8) (h:v >>> (7:UInt64)≠0) :
    «$block_uleb_5$fuel» (m := Option) (fuel+3) v buf =
      «$block_uleb_5$fuel» (m := Option) fuel (v >>> (7:UInt64)) (buf.push (low v ||| 128)) := by
  simp [«$block_uleb_5$fuel»,«$block_uleb_8$fuel»,«$block_uleb_9$fuel»,low,ofInt7,h]

theorem emit_loop (k extra : Nat) (v : UInt64) (buf : Array UInt8)
    (h:v.toNat<128^(k+1)) :
    «$block_uleb_5$fuel» (m := Option) (extra+3+3*k) v buf =
      some ((),buf ++ digits (k+1) v) := by
  induction k generalizing v buf with
  | zero =>
    have hz := (shift_zero_iff v).mpr (by simpa using h)
    rw [show extra+3+3*0=extra+3 by omega,emit_stop _ _ _ hz]
    simp [digits,hz]
  | succ k ih =>
    rw [show extra+3+3*(k+1)=(extra+3+3*k)+3 by omega]
    by_cases hz:v >>> (7:UInt64)=0
    · rw [emit_stop _ _ _ hz]
      simp [digits,hz]
    · rw [emit_step _ _ _ hz,ih _ _ (step_bound v (k+1) h)]
      rw [show digits (k+1+1) v = #[low v ||| 128] ++ digits (k+1) (v >>> (7:UInt64)) by simp only [digits,hz,ite_false]]
      simp [Array.append_assoc]

theorem fast_low (v : UInt64) (h:v.toNat<128) :
    UInt8.ofInt (Int.ofNat v.toNat)=low v := by
  rw [←UInt8.toNat_inj, low_nat, Nat.mod_eq_of_lt h]
  simp [UInt8.ofInt]
  omega

theorem encode_exact (extra : Nat) (v : UInt64) (buf : Array UInt8) :
    «uleb$fuel» (m := Option) (extra+34) buf v=some ((),buf++digits 10 v) := by
  have hv:=v.toNat_lt
  have h:v.toNat<128^10:=by omega
  rw [show extra+34=(extra+3+3*9)+4 by omega]
  by_cases hs:v.toNat<128
  · have hz: v >>> (7:UInt64)=0:=(shift_zero_iff v).mpr hs
    have hg:v<128:=UInt64.lt_iff_toNat_lt.mpr hs
    simp [«uleb$fuel»,hg,digits,hz]
    exact congrArg buf.push (fast_low v hs)
  · have hg:¬v<128:=fun hh=>hs (UInt64.lt_iff_toNat_lt.mp hh)
    simp [«uleb$fuel»,hg]
    exact emit_loop 9 extra v buf h
#print axioms low_nat
#print axioms cont_nat
#print axioms shr_nat
#print axioms digits_length
#print axioms shift_zero_iff
#print axioms step_bound
#print axioms ofInt7
#print axioms emit_stop
#print axioms emit_step
#print axioms emit_loop
#print axioms fast_low
#print axioms encode_exact
end Vesper.WasmLebRoundtrip.Encoder

namespace Vesper.WasmLebRoundtrip.Reader
-- Standalone replay of the exact original reader correspondence lemmas.
abbrev M : Nat := 18446744073709551616

theorem shl_nat (x : UInt64) (n : UInt32) (hn : n.toNat < 64) :
    (wrapping_shl_u64 x n).toNat = (x.toNat * 2^n.toNat) % M := by
  have hp : 2^n.toNat < 2^64 := Nat.pow_lt_pow_right (by decide) hn
  have hr : 1 < 2^(64-n.toNat) := Nat.one_lt_two_pow (by omega)
  simp [wrapping_shl_u64, Id.run, pure, UInt64.toNat_mul, UInt64.toNat_ofBitVec,
    BitVec.toNat_rotateLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hr, M]

theorem or_low (a b n : Nat) (ha : a % 2^n = 0) (hb : b < 2^n) :
    a ||| b = a+b := by
  have e := Nat.mod_add_div a (2^n)
  rw [ha, Nat.zero_add] at e
  calc a ||| b = (2^n*(a/2^n)) ||| b := by rw [e]
    _ = 2^n*(a/2^n) + b := (Nat.two_pow_add_eq_or_of_lt hb _).symm
    _ = a+b := by rw [e]

def byteAt (bytes : Array UInt8) (pos : UInt64) : UInt8 :=
  (bytes[pos.toNat]?).getD 0

def shiftOf (i : Nat) : UInt32 := UInt32.ofNat (7*i)

def payload (b : UInt8) : UInt64 :=
  UInt64.ofInt (Int.ofNat (b &&& 127).toNat)

def chunk (i : Nat) (b : UInt8) : UInt64 :=
  wrapping_shl_u64 (payload b) (shiftOf i)

def combined (i : Nat) (acc : UInt64) (b : UInt8) : UInt64 := acc ||| chunk i b

theorem payload_rank (b : UInt8) : (payload b).toNat=b.toNat%128 := by
  have h: (b &&& 127).toNat=b.toNat%128 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  simp [payload,UInt64.ofInt,h]
  have hb:=b.toNat_lt
  omega

theorem more_iff (b : UInt8) : (b &&& 128)=0 ↔ b.toNat<128 := by
  have hfinite : ∀ n : Fin 256, (UInt8.ofNat n.val &&& 128)=0 ↔ n.val<128 := by decide
  have hx:UInt8.ofNat b.toNat=b:=by
    rw [←UInt8.toNat_inj,UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt b.toNat_lt
  have h:=hfinite ⟨b.toNat,b.toNat_lt⟩
  change (UInt8.ofNat b.toNat &&& 128)=0 ↔ b.toNat<128 at h
  simpa [hx] using h

theorem shift_rank (i : Nat) (hi:i<10) : (shiftOf i).toNat=7*i := by
  rw [shiftOf,UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem chunk_rank (i : Nat) (b : UInt8) (hi:i<10) :
    (chunk i b).toNat=(b.toNat%128*2^(7*i))%M := by
  unfold chunk
  rw [shl_nat _ _ (by rw [shift_rank i hi]; omega),payload_rank,shift_rank i hi]

theorem pow_divides_word (i : Nat) (hi:i<10) : 2^(7*i)∣M := by
  change 2^(7*i)∣2^64
  exact Nat.pow_dvd_pow 2 (by omega)

theorem chunk_lower_clear (i : Nat) (b : UInt8) (hi:i<10) :
    (chunk i b).toNat%2^(7*i)=0 := by
  rw [chunk_rank i b hi,Nat.mod_mod_of_dvd _ (pow_divides_word i hi)]
  exact Nat.mul_mod_left _ _

theorem combined_rank (i : Nat) (acc : UInt64) (b : UInt8)
    (hi:i<10) (ha:acc.toNat<2^(7*i)) :
    (combined i acc b).toNat=(acc.toNat+(b.toNat%128)*2^(7*i))%M := by
  unfold combined
  rw [UInt64.toNat_or,Nat.or_comm,or_low _ _ _ (chunk_lower_clear i b hi) ha]
  have hbound : (chunk i b).toNat+acc.toNat<M := by
    have h: (acc ||| chunk i b).toNat<M := (acc ||| chunk i b).toNat_lt
    rw [UInt64.toNat_or,Nat.or_comm,or_low _ _ _ (chunk_lower_clear i b hi) ha] at h
    exact h
  rw [←Nat.mod_eq_of_lt hbound,chunk_rank i b hi]
  let x:=b.toNat%128*2^(7*i)
  change (x%M+acc.toNat)%M=(acc.toNat+x)%M
  rw [Nat.add_mod (x%M) acc.toNat M,Nat.mod_mod,Nat.add_mod acc.toNat x M,Nat.add_comm]

theorem combined_bound (i : Nat) (acc : UInt64) (b : UInt8)
    (hi:i<10) (ha:acc.toNat<2^(7*i)) :
    (combined i acc b).toNat<2^(7*(i+1)) := by
  have hb:b.toNat%128<128:=Nat.mod_lt _ (by decide)
  have hmul:(b.toNat%128)*2^(7*i)≤127*2^(7*i):=Nat.mul_le_mul_right _ (by omega)
  have hfull:acc.toNat+(b.toNat%128)*2^(7*i)<128*2^(7*i):=by omega
  rw [combined_rank i acc b hi ha]
  have hmod: (acc.toNat+(b.toNat%128)*2^(7*i))%M≤acc.toNat+(b.toNat%128)*2^(7*i):=Nat.mod_le _ _
  rw [show 7*(i+1)=7*i+7 by omega,Nat.pow_add]
  change _<2^(7*i)*128
  omega

def scan (bytes : Array UInt8) : Nat → Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, pos, acc => (acc,pos)
  | n+1, i, pos, acc =>
    let b:=byteAt bytes pos
    let a:=combined i acc b
    if (b &&& 128)=0 then (a,pos+1)
    else scan bytes n (i+1) (pos+1) a

def rankScan (bytes : Array UInt8) : Nat → Nat → UInt64 → Nat → Nat × UInt64
  | 0, _, pos, acc => (acc,pos)
  | n+1, i, pos, acc =>
    let b:=byteAt bytes pos
    let a:=(acc+b.toNat%128*2^(7*i))%M
    if b.toNat<128 then (a,pos+1)
    else rankScan bytes n (i+1) (pos+1) a

theorem scan_rank (bytes : Array UInt8) (n i : Nat) (pos acc : UInt64)
    (hi:i+n≤10) (ha:acc.toNat<2^(7*i)) :
    ((scan bytes n i pos acc).1.toNat,(scan bytes n i pos acc).2)=rankScan bytes n i pos acc.toNat := by
  induction n generalizing i pos acc with
  | zero => rfl
  | succ n ih =>
    let b:=byteAt bytes pos
    have hb:=combined_rank i acc b (by omega) ha
    have hbound:=combined_bound i acc b (by omega) ha
    by_cases h:b.toNat<128
    · have hz: (b &&& 128)=0:=(more_iff b).mpr h
      simp [scan,rankScan,show byteAt bytes pos=b by rfl,h,hz,hb]
    · have hz: ¬(b &&& 128)=0:=fun hh=>h ((more_iff b).mp hh)
      simp only [scan,rankScan,show byteAt bytes pos=b by rfl,h,hz,ite_false]
      rw [←hb]
      exact ih (i+1) (pos+1) (combined i acc b) (by omega) hbound

theorem unwrap_eq {T : Type} (x : Option T) (fallback : T) :
    «Option::unwrap_or» x fallback=x.getD fallback := by
  cases x <;> rfl

theorem word_index (i : Nat) (hi:i≤10) : (UInt64.ofNat i).toNat=i := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem source_shift (i : Nat) (hi:i<10) :
    UInt32.ofInt (Int.ofNat (UInt64.ofNat i).toNat)*7=shiftOf i := by
  rw [←UInt32.toNat_inj,shift_rank i hi,UInt32.toNat_mul,word_index i (by omega)]
  simp [UInt32.ofInt]
  omega

theorem loop_end (fuel : Nat) (pos acc : UInt64) (bytes : Array UInt8) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+2) 10 10 acc pos bytes=some (acc,pos) := by rfl

theorem loop_stop (fuel i : Nat) (pos acc : UInt64) (bytes : Array UInt8)
    (hi:i<10) (h:(byteAt bytes pos &&& 128)=0) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+5) (UInt64.ofNat i) 10 acc pos bytes=
      some (combined i acc (byteAt bytes pos),pos+1) := by
  have hidx : UInt64.ofNat i < (10:UInt64) := UInt64.lt_iff_toNat_lt.mpr (by rw [word_index i (by omega)]; exact hi)
  have hs:=source_shift i hi
  simp at hs
  unfold byteAt at h
  simp [«$block_read_leb_1$fuel»,«$block_read_leb_2$fuel»,hidx,unwrap_eq,hs,
    byteAt,combined,chunk,payload,h]

theorem loop_step (fuel i : Nat) (pos acc : UInt64) (bytes : Array UInt8)
    (hi:i<10) (h:¬(byteAt bytes pos &&& 128)=0) :
    «$block_read_leb_1$fuel» (m := Option) (fuel+5) (UInt64.ofNat i) 10 acc pos bytes=
      «$block_read_leb_1$fuel» (m := Option) fuel (UInt64.ofNat (i+1)) 10 (combined i acc (byteAt bytes pos)) (pos+1) bytes := by
  have hidx : UInt64.ofNat i < (10:UInt64) := UInt64.lt_iff_toNat_lt.mpr (by rw [word_index i (by omega)]; exact hi)
  have hs:=source_shift i hi
  simp at hs
  unfold byteAt at h
  simp [«$block_read_leb_1$fuel»,«$block_read_leb_2$fuel»,«$block_read_leb_5$fuel»,«$block_read_leb_6$fuel»,«$block_read_leb_8$fuel»,
    hidx,unwrap_eq,hs,byteAt,combined,chunk,payload,h,UInt64.ofNat_add]

theorem emitted_scan (bytes : Array UInt8) (n extra i : Nat) (pos acc : UInt64)
    (hi:i+n=10) :
    «$block_read_leb_1$fuel» (m := Option) (extra+5*n+2)
        (UInt64.ofNat i) 10 acc pos bytes=some (scan bytes n i pos acc) := by
  induction n generalizing i pos acc with
  | zero =>
    have he:i=10:=by omega
    subst i
    simpa [scan] using loop_end extra pos acc bytes
  | succ n ih =>
    rw [show extra+5*(n+1)+2=(extra+5*n+2)+5 by omega]
    have hb:i<10:=by omega
    by_cases h:(byteAt bytes pos &&& 128)=0
    · rw [loop_stop _ _ _ _ _ hb h]
      simp [scan,h]
    · rw [loop_step _ _ _ _ _ hb h,ih (i+1) _ _ (by omega)]
      simp [scan,h]

theorem actual_entry (extra : Nat) (bytes : Array UInt8) (pos : UInt64) :
    «read_leb$fuel» (m := Option) (extra+54) bytes pos=some (scan bytes 10 0 pos 0) := by
  rw [show extra+54=(extra+5*10+2)+2 by omega]
  simp [«read_leb$fuel»]
  exact emitted_scan bytes 10 extra 0 pos 0 (by decide)
#print axioms shl_nat
#print axioms or_low
#print axioms payload_rank
#print axioms more_iff
#print axioms shift_rank
#print axioms chunk_rank
#print axioms pow_divides_word
#print axioms chunk_lower_clear
#print axioms combined_rank
#print axioms combined_bound
#print axioms scan_rank
#print axioms unwrap_eq
#print axioms word_index
#print axioms source_shift
#print axioms loop_end
#print axioms loop_stop
#print axioms loop_step
#print axioms emitted_scan
#print axioms actual_entry
end Vesper.WasmLebRoundtrip.Reader

namespace Vesper.WasmLebRoundtrip
open Encoder Reader

theorem prefix_byte (pre tail : Array UInt8) (b : UInt8)
    (h:pre.size<M) :
    byteAt (pre.push b++tail) (UInt64.ofNat pre.size)=b := by
  unfold byteAt
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt h,Array.getElem?_append_left (by simp),Array.getElem?_push_size]
  rfl

theorem low_payload (v : UInt64) : (low v).toNat%128=v.toNat%128 := by
  rw [low_nat,Nat.mod_mod]

theorem low_stops (v : UInt64) : (low v).toNat<128 := by
  rw [low_nat]
  exact Nat.mod_lt _ (by decide)

theorem cont_payload (v : UInt64) : (low v ||| 128).toNat%128=v.toNat%128 := by
  rw [cont_nat]
  omega

theorem cont_moves (v : UInt64) : ¬ (low v ||| 128).toNat<128 := by
  rw [cont_nat]
  omega

theorem radix_step (i : Nat) (v : UInt64) :
    (v.toNat%128)*2^(7*i) + (v.toNat/128)*2^(7*(i+1)) = v.toNat*2^(7*i) := by
  rw [show 7*(i+1)=7*i+7 by omega,Nat.pow_add]
  change v.toNat%128*2^(7*i)+(v.toNat/128)*(2^(7*i)*128)=_
  calc
    _ = (v.toNat%128+128*(v.toNat/128))*2^(7*i) := by rw [Nat.add_mul]; ac_rfl
    _ = _ := by rw [Nat.mod_add_div]

theorem accumulate_step (i acc : Nat) (v : UInt64) :
    (((acc+v.toNat%128*2^(7*i))%M)+(v >>> (7:UInt64)).toNat*2^(7*(i+1)))%M
      =(acc+v.toNat*2^(7*i))%M := by
  rw [shr_nat]
  let a:=acc+v.toNat%128*2^(7*i)
  let b:=(v.toNat/128)*2^(7*(i+1))
  change (a%M+b)%M=(acc+v.toNat*2^(7*i))%M
  have hmod:(a%M+b)%M=(a+b)%M := by
    rw [Nat.add_mod (a%M) b M,Nat.mod_mod,Nat.add_mod a b M]
  rw [hmod]
  unfold a b
  rw [Nat.add_assoc,radix_step]

-- Just the independent rank model under the actual emitted digit array.
-- Every recursion keeps the original suffix, with the consumed byte pushed
-- into the pre, so actual array lookup is the next actual emitted byte.
theorem rank_scan_digits (k i acc : Nat) (v : UInt64) (pre suffix : Array UInt8)
    (h:v.toNat<128^(k+1)) (hp:pre.size+(k+1)<M) :
    rankScan (pre++digits (k+1) v++suffix) (k+1) i
      (UInt64.ofNat pre.size) acc =
      ((acc+v.toNat*2^(7*i))%M,UInt64.ofNat (pre.size+(digits (k+1) v).size)) := by
  induction k generalizing i acc v pre with
  | zero =>
    have hz: v >>> (7:UInt64)=0 := (shift_zero_iff v).mpr (by simpa using h)
    rw [show digits (0+1) v = #[low v] by simp [digits,hz]]
    have hbyte := prefix_byte pre suffix (low v) (by omega)
    rw [←Array.push_eq_append]
    simp only [rankScan,hbyte,low_stops,ite_true,low_payload,Array.size_singleton]
    have hv:v.toNat%128=v.toNat:=Nat.mod_eq_of_lt (by simpa using h)
    rw [hv,UInt64.ofNat_add]
    rfl
  | succ k ih =>
    by_cases hz:v >>> (7:UInt64)=0
    · have hsmall:= (shift_zero_iff v).mp hz
      rw [show digits (k+1+1) v = #[low v] by simp [digits,hz]]
      have hbyte := prefix_byte pre suffix (low v) (by omega)
      rw [←Array.push_eq_append]
      simp only [rankScan,hbyte,low_stops,ite_true,low_payload,Array.size_singleton]
      rw [Nat.mod_eq_of_lt hsmall,UInt64.ofNat_add]
      rfl
    · let b := low v ||| 128
      let tail := digits (k+1) (v >>> (7:UInt64))
      have hdigits : digits (k+1+1) v=#[b]++tail:=by simp only [digits,hz,ite_false,b,tail]
      rw [hdigits]
      have he : pre++ (#[b]++tail) ++suffix = pre.push b++tail++suffix:=by simp only [Array.push_eq_append,Array.append_assoc]
      rw [he]
      have hbyte:=prefix_byte pre (tail++suffix) b (by omega)
      have hread : byteAt (pre.push b++tail++suffix) (UInt64.ofNat pre.size)=b := by
        rw [Array.append_assoc]
        exact hbyte
      have hmore : ¬b.toNat<128:=cont_moves v
      have hpay : b.toNat%128=v.toNat%128:=cont_payload v
      rw [rankScan]
      simp only [hread,hmore,ite_false,hpay,Array.size_append,Array.size_singleton]
      have hpos : UInt64.ofNat pre.size+1=UInt64.ofNat (pre.push b).size:=by
        rw [Array.size_push,UInt64.ofNat_add]
        rfl
      rw [hpos]
      have hnext:=step_bound v (k+1) h
      have hprefix : (pre.push b).size+(k+1)<M:=by rw[Array.size_push]; omega
      have hrec:=ih (i+1) ((acc+v.toNat%128*2^(7*i))%M) (v >>> (7:UInt64)) (pre.push b) hnext hprefix
      change rankScan (pre.push b++tail++suffix) (k+1) (i+1)
        (UInt64.ofNat (pre.push b).size) ((acc+v.toNat%128*2^(7*i))%M) = _ at hrec
      rw [hrec,accumulate_step]
      rw [Array.size_push]
      simp [tail,Nat.add_assoc]

theorem reader_of_digits (extra : Nat) (v : UInt64) (pre suffix : Array UInt8)
    (h:pre.size+10<M) :
    «read_leb$fuel» (m := Option) (extra+54) (pre++digits 10 v++suffix)
      (UInt64.ofNat pre.size) = some (v,UInt64.ofNat (pre.size+(digits 10 v).size)) := by
  let bytes:=pre++digits 10 v++suffix
  let pos:=UInt64.ofNat pre.size
  let ret:=scan bytes 10 0 pos 0
  have hv:=v.toNat_lt
  have hr:=scan_rank bytes 10 0 pos 0 (by decide) (by decide)
  have hm:=rank_scan_digits 9 0 0 v pre suffix (by omega) (by simpa using h)
  change rankScan bytes 10 0 pos 0=(_,_) at hm
  change (ret.1.toNat,ret.2)=rankScan bytes 10 0 pos 0 at hr
  rw [hm] at hr
  change (ret.1.toNat,ret.2)=((0+v.toNat*1)%M,UInt64.ofNat (pre.size+(digits 10 v).size)) at hr
  simp only [Nat.zero_add,Nat.mul_one,Nat.mod_eq_of_lt (show v.toNat<M from hv)] at hr
  have hvalue:ret.1=v:=UInt64.toNat_inj.mp (congrArg Prod.fst hr)
  have hcursor:=congrArg Prod.snd hr
  have he:=actual_entry extra bytes pos
  change «read_leb$fuel» (m := Option) (extra+54) bytes pos=some ret at he
  rw [show ret=(v,UInt64.ofNat (pre.size+(digits 10 v).size)) from Prod.ext hvalue hcursor] at he
  exact he

theorem emitted_roundtrip (encoderFuel readerFuel : Nat) (v : UInt64) (pre suffix : Array UInt8)
    (h:pre.size+10<M) :
    (do
      let encoded ← «uleb$fuel» (m := Option) (encoderFuel+34) pre v
      «read_leb$fuel» (m := Option) (readerFuel+54) (encoded.2++suffix) (UInt64.ofNat pre.size)) =
    some (v,UInt64.ofNat (pre.size+(digits 10 v).size)) := by
  rw [encode_exact]
  exact reader_of_digits readerFuel v pre suffix h

theorem roundtrip_at_unwrapped_cursor (encoderFuel readerFuel : Nat) (v : UInt64) (pre suffix : Array UInt8)
    (h:pre.size+10<M) :
    ∃ ret : UInt64 × UInt64,
      (do
        let encoded ← «uleb$fuel» (m := Option) (encoderFuel+34) pre v
        «read_leb$fuel» (m := Option) (readerFuel+54) (encoded.2++suffix) (UInt64.ofNat pre.size))=some ret ∧
      ret.1=v ∧ ret.2.toNat=pre.size+(digits 10 v).size := by
  refine ⟨(v,UInt64.ofNat (pre.size+(digits 10 v).size)),emitted_roundtrip encoderFuel readerFuel v pre suffix h,rfl,?_⟩
  have hb:=digits_length 9 v
  change (digits 10 v).size≤10 ∧ 0<(digits 10 v).size at hb
  change pre.size+10<18446744073709551616 at h
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 0; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (0,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 0; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (0,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 1; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (1,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 1; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (1,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 63; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (63,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 63; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (63,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 64; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (64,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 64; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (64,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 127; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (127,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 127; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (127,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 128; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (128,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 128; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (128,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 129; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (129,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 129; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (129,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 255; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (255,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 255; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (255,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 256; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (256,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 256; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (256,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 18446744073709551615; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (18446744073709551615,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 18446744073709551615; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (18446744073709551615,13) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 126; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (126,1) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 126; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (126,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 130; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (130,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 130; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (130,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 16382; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (16382,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 16382; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (16382,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 16383; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (16383,2) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 16383; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (16383,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 16384; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (16384,3) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 16384; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (16384,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 16385; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (16385,3) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 16385; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (16385,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 16386; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (16386,3) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 16386; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (16386,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2097150; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2097150,3) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2097150; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2097150,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2097151; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2097151,3) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2097151; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2097151,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2097152; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2097152,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2097152; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2097152,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2097153; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2097153,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2097153; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2097153,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 2097154; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (2097154,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 2097154; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (2097154,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 268435454; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (268435454,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 268435454; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (268435454,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 268435455; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (268435455,4) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 268435455; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (268435455,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 268435456; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (268435456,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 268435456; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (268435456,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 268435457; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (268435457,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 268435457; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (268435457,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 268435458; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (268435458,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 268435458; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (268435458,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 34359738366; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (34359738366,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 34359738366; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (34359738366,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 34359738367; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (34359738367,5) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 34359738367; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (34359738367,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 34359738368; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (34359738368,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 34359738368; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (34359738368,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 34359738369; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (34359738369,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 34359738369; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (34359738369,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 34359738370; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (34359738370,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 34359738370; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (34359738370,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 4398046511102; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (4398046511102,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 4398046511102; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (4398046511102,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 4398046511103; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (4398046511103,6) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 4398046511103; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (4398046511103,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 4398046511104; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (4398046511104,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 4398046511104; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (4398046511104,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 4398046511105; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (4398046511105,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 4398046511105; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (4398046511105,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 4398046511106; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (4398046511106,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 4398046511106; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (4398046511106,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 562949953421310; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (562949953421310,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 562949953421310; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (562949953421310,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 562949953421311; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (562949953421311,7) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 562949953421311; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (562949953421311,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 562949953421312; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (562949953421312,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 562949953421312; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (562949953421312,11) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 562949953421313; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (562949953421313,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 562949953421313; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (562949953421313,11) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 562949953421314; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (562949953421314,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 562949953421314; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (562949953421314,11) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 72057594037927934; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (72057594037927934,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 72057594037927934; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (72057594037927934,11) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 72057594037927935; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (72057594037927935,8) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 72057594037927935; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (72057594037927935,11) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 72057594037927936; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (72057594037927936,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 72057594037927936; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (72057594037927936,12) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 72057594037927937; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (72057594037927937,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 72057594037927937; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (72057594037927937,12) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 72057594037927938; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (72057594037927938,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 72057594037927938; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (72057594037927938,12) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 9223372036854775806; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (9223372036854775806,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 9223372036854775806; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (9223372036854775806,12) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 9223372036854775807; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (9223372036854775807,9) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 9223372036854775807; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (9223372036854775807,12) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 9223372036854775808; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (9223372036854775808,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 9223372036854775808; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (9223372036854775808,13) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 9223372036854775809; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (9223372036854775809,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 9223372036854775809; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (9223372036854775809,13) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[] 9223372036854775810; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 0)=some (9223372036854775810,10) := by decide
example : (do let enc ← «uleb$fuel» (m := Option) 34 #[17,42,128] 9223372036854775810; «read_leb$fuel» (m := Option) 54 (enc.2 ++ #[255,99]) 3)=some (9223372036854775810,13) := by decide

#print axioms prefix_byte
#print axioms low_payload
#print axioms low_stops
#print axioms cont_payload
#print axioms cont_moves
#print axioms radix_step
#print axioms accumulate_step
#print axioms rank_scan_digits
#print axioms reader_of_digits
#print axioms emitted_roundtrip
#print axioms roundtrip_at_unwrapped_cursor
end Vesper.WasmLebRoundtrip
