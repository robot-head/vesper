import WasmSlebExtract
namespace Vesper.WasmSlebProof
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def low (v : Int64) : UInt8 :=
  UInt8.ofInt (Int.ofNat ((UInt64.ofInt v.toInt) &&& 127).toNat)

def next (v : Int64) : Int64 := v >>> (7:Int64)

def span (k : Nat) : Int := 64*128^k

def fits (k : Nat) (x : Int) : Prop := -span k≤x ∧ x<span k

def single (v : Int64) : Prop := -64≤v.toInt ∧ v.toInt<64

instance (v : Int64) : Decidable (single v) := inferInstanceAs (Decidable (-64≤v.toInt ∧ v.toInt<64))

theorem unsigned_rank (v : Int64) :
    ((UInt64.ofInt v.toInt).toNat : Int)=v.toInt%18446744073709551616 := by
  unfold UInt64.ofInt
  rw [UInt64.toNat_ofNat']
  change (((v.toInt % 18446744073709551616).toNat % 18446744073709551616 : Nat):Int) = _
  have h:v.toInt%18446744073709551616≥0:=by omega
  have hb:v.toInt%18446744073709551616<18446744073709551616:=by omega
  have hnat:((v.toInt%18446744073709551616).toNat:Nat)<18446744073709551616:=by omega
  rw [Nat.mod_eq_of_lt hnat]
  exact Int.toNat_of_nonneg h

theorem low_nat (v : Int64) : (low v).toNat=(UInt64.ofInt v.toInt).toNat%128 := by
  have h : ((UInt64.ofInt v.toInt) &&& 127).toNat=(UInt64.ofInt v.toInt).toNat%128 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  simp [low,UInt8.ofInt,h]
  omega

theorem low_int (v : Int64) : ((low v).toNat : Int)=v.toInt%128 := by
  rw [low_nat,Int.natCast_emod,unsigned_rank]
  omega

theorem cont_nat (v : Int64) : (low v ||| 128).toNat=(low v).toNat+128 := by
  rw [UInt8.toNat_or]
  exact Nat.or_two_pow_eq_add_of_lt (n:=7) (by rw [low_nat]; omega)

theorem next_rank (v : Int64) : (next v).toInt=v.toInt/128 := by
  change (v.toBitVec.sshiftRight 7).toInt = _
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]
  rfl

theorem sign_rank (v : Int64) : (low v &&& 64)≠0 ↔ 64≤v.toInt%128 := by
  have hfinite : ∀ n : Fin 128, (UInt8.ofNat n.val &&& 64)≠0 ↔ 64≤n.val := by decide
  have hb:(low v).toNat<128:=by rw [low_nat]; omega
  have hx:UInt8.ofNat (low v).toNat=low v:=by
    rw [←UInt8.toNat_inj,UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h:=hfinite ⟨(low v).toNat,hb⟩
  change (UInt8.ofNat (low v).toNat &&& 64)≠0 ↔ 64≤(low v).toNat at h
  rw [hx] at h
  rw [h]
  have hl:=low_int v
  omega

theorem stop_iff (v : Int64) :
    (next v=0 ∧ (low v &&& 64)=0 ∨ next v=(-1:Int64) ∧ (low v &&& 64)≠0) ↔ single v := by
  have hzero : next v=0 ↔ v.toInt/128=0 := by
    rw [←Int64.toInt_inj,next_rank]
    rfl
  have hneg : next v=(-1:Int64) ↔ v.toInt/128=(-1:Int) := by
    rw [←Int64.toInt_inj,next_rank]
    rfl
  have hs := sign_rank v
  have hz : (low v &&& 64)=0 ↔ ¬64≤v.toInt%128 := by
    constructor
    · intro he hpos
      exact ((hs.mpr hpos) he)
    · intro hn
      by_cases he:(low v &&& 64)=0
      · exact he
      · exact False.elim (hn (hs.mp he))
  rw [hzero,hneg,hs,hz]
  unfold single
  omega

theorem fits_zero (v : Int64) : fits 0 v.toInt ↔ single v := by rfl

theorem span_next (k : Nat) : span (k+1)=128*span k := by
  simp [span,Int.pow_succ]
  omega

theorem fits_step (k : Nat) (v : Int64) :
    fits (k+1) v.toInt ↔ fits k (next v).toInt := by
  unfold fits
  rw [span_next,next_rank]
  omega

theorem rank_full (v : Int64) : fits 9 v.toInt := by
  have h1:=v.le_toInt
  have h2:=v.toInt_lt
  change -590295810358705651712≤v.toInt ∧ v.toInt<590295810358705651712
  omega

def digits : Nat → Int64 → Array UInt8
  | 0, _ => #[]
  | k+1, v => if single v then #[low v]
    else #[low v ||| 128] ++ digits k (next v)

def decode : List UInt8 → Int
  | [] => 0
  | b::bs =>
    if b.toNat≥128 then (b.toNat%128 : Nat)+128*decode bs
    else if b.toNat≥64 then (b.toNat:Int)-128 else b.toNat

theorem digits_length (k : Nat) (v : Int64) :
    0<(digits (k+1) v).size ∧ (digits (k+1) v).size≤k+1 := by
  induction k generalizing v with
  | zero => simp [digits]; split <;> simp
  | succ k ih =>
    rw [digits]
    split
    · simp
    · have hb:=ih (next v)
      simp only [Array.size_append,Array.size_singleton]
      omega

theorem terminal_decode (v : Int64) (h:single v) :
    decode [low v]=v.toInt := by
  have hl:=low_int v
  have hb:(low v).toNat<128:=by rw [low_nat]; omega
  unfold single at h
  unfold decode
  split
  · omega
  · split <;> omega

theorem continued_decode (v : Int64) (bs : List UInt8) :
    decode ((low v ||| 128)::bs)=v.toInt%128+128*decode bs := by
  have hl:=low_int v
  have hb:(low v).toNat<128:=by rw [low_nat]; omega
  rw [decode,cont_nat]
  simp only [show 128≤(low v).toNat+128 by omega,ite_true]
  have he:((low v).toNat+128)%128=(low v).toNat:=by omega
  rw [he,hl]

theorem digits_value (k : Nat) (v : Int64) (h:fits k v.toInt) :
    decode (digits (k+1) v).toList=v.toInt := by
  induction k generalizing v with
  | zero =>
    have hs:single v:=(fits_zero v).mp h
    simpa [digits,hs] using terminal_decode v hs
  | succ k ih =>
    by_cases hs:single v
    · simpa [digits,hs] using terminal_decode v hs
    · have hn:fits k (next v).toInt:=(fits_step k v).mp h
      rw [digits]
      simp only [hs,ite_false,Array.toList_append,List.singleton_append]
      rw [continued_decode,ih _ hn,next_rank]
      omega

theorem minimal (k : Nat) (v : Int64) (h:fits k v.toInt) :
    let len:=(digits (k+1) v).size
    0<len ∧ len≤k+1 ∧ fits (len-1) v.toInt ∧
      (1<len → ¬fits (len-2) v.toInt) := by
  induction k generalizing v with
  | zero =>
    have hs:single v:=(fits_zero v).mp h
    simp [digits,hs,h]
  | succ k ih =>
    by_cases hs:single v
    · have h0:fits 0 v.toInt:=(fits_zero v).mpr hs
      simp [digits,hs,h0]
    · have hn:fits k (next v).toInt:=(fits_step k v).mp h
      obtain ⟨hp,hb,hu,hl⟩:=ih _ hn
      let n:=(digits (k+1) (next v)).size
      rw [digits]
      simp only [hs,ite_false,Array.size_append,Array.size_singleton]
      change 0<1+n ∧ 1+n≤k+1+1 ∧ fits (1+n-1) v.toInt ∧
        (1<1+n → ¬fits (1+n-2) v.toInt)
      refine ⟨by omega,by omega,?_,?_⟩
      · rw [show 1+n-1=(n-1)+1 by omega,fits_step]
        exact hu
      · intro _ hw
        by_cases hz:n=1
        · have hw':fits 0 v.toInt:=by simpa [hz] using hw
          exact hs ((fits_zero v).mp hw')
        · rw [show 1+n-2=(n-2)+1 by omega,fits_step] at hw
          exact hl (by omega) hw

theorem shift_const : Int64.ofInt ((Int.ofNat (7:UInt32).toNat)%64)=7 := by decide

theorem int_ofInt7 : Int64.ofInt 7=7 := by decide

theorem emit_route (fuel : Nat) (v : Int64) (buf : Array UInt8) :
    «$block_sleb_8$fuel» (m := Option) (fuel+9) v buf =
      if (next v=0 ∧ (low v &&& 64)=0 ∨ next v=(-1:Int64) ∧ (low v &&& 64)≠0)
      then some ((),buf.push (low v))
      else «$block_sleb_8$fuel» (m := Option) fuel (next v) (buf.push (low v ||| 128)) := by
  by_cases h0:next v=0 <;> by_cases hn:next v=(-1:Int64) <;>
    by_cases hs:(low v &&& 64)=0 <;>
    simp [next,low] at h0 hn hs <;>
    simp [«$block_sleb_8$fuel»,«$block_sleb_10$fuel»,«$block_sleb_11$fuel»,«$block_sleb_12$fuel»,«$block_sleb_13$fuel»,«$block_sleb_14$fuel»,«$block_sleb_15$fuel»,«$block_sleb_16$fuel»,«$block_sleb_17$fuel»,«$block_sleb_18$fuel»,«$block_sleb_19$fuel»,«$block_sleb_20$fuel»,«$block_sleb_21$fuel»,int_ofInt7,shift_const,next,low,h0,hn,hs]

theorem emit_stop (fuel : Nat) (v : Int64) (buf : Array UInt8) (h:single v) :
    «$block_sleb_8$fuel» (m := Option) (fuel+9) v buf=some ((),buf.push (low v)) := by
  rw [emit_route,ite_eq_left ((stop_iff v).mpr h)]

theorem emit_step (fuel : Nat) (v : Int64) (buf : Array UInt8) (h:¬single v) :
    «$block_sleb_8$fuel» (m := Option) (fuel+9) v buf =
      «$block_sleb_8$fuel» (m := Option) fuel (next v) (buf.push (low v ||| 128)) := by
  rw [emit_route,ite_eq_right (fun hh=>h ((stop_iff v).mp hh))]

theorem emit_loop (k extra : Nat) (v : Int64) (buf : Array UInt8)
    (h:fits k v.toInt) :
    «$block_sleb_8$fuel» (m := Option) (extra+9+9*k) v buf =
      some ((),buf++digits (k+1) v) := by
  induction k generalizing v buf with
  | zero =>
    have hs:single v:=(fits_zero v).mp h
    rw [show extra+9+9*0=extra+9 by omega,emit_stop _ _ _ hs]
    simp [digits,hs]
  | succ k ih =>
    rw [show extra+9+9*(k+1)=(extra+9+9*k)+9 by omega]
    by_cases hs:single v
    · rw [emit_stop _ _ _ hs]
      simp [digits,hs]
    · rw [emit_step _ _ _ hs,ih _ _ ((fits_step k v).mp h)]
      rw [show digits (k+1+1) v=#[low v ||| 128]++digits (k+1) (next v) by simp only [digits,hs,ite_false]]
      simp [Array.append_assoc]

theorem encode_exact (extra : Nat) (v : Int64) (buf : Array UInt8) :
    «sleb$fuel» (m := Option) (extra+96) buf v=some ((),buf++digits 10 v) := by
  have h:=rank_full v
  rw [show extra+96=(extra+9+9*9)+6 by omega]
  by_cases hs:single v
  · have hlo:(-64:Int64)≤v:=Int64.le_iff_toInt_le.mpr hs.1
    have hhi:v<(64:Int64):=Int64.lt_iff_toInt_lt.mpr hs.2
    simp [«sleb$fuel»,digits,hs,hlo,hhi,low]
  · by_cases hlo:(-64:Int64)≤v
    · have hhi:¬v<(64:Int64):=fun hh=>hs ⟨Int64.le_iff_toInt_le.mp hlo,Int64.lt_iff_toInt_lt.mp hh⟩
      simp [«sleb$fuel»,hlo,hhi]
      exact emit_loop 9 extra v buf h
    · simp [«sleb$fuel»,hlo]
      exact emit_loop 9 extra v buf h

theorem reconstruction (v : Int64) : decode (digits 10 v).toList=v.toInt := digits_value 9 v (rank_full v)

theorem canonical_size (v : Int64) :
    let len:=(digits 10 v).size
    0<len ∧ len≤10 ∧ fits (len-1) v.toInt ∧ (1<len → ¬fits (len-2) v.toInt) :=
  minimal 9 v (rank_full v)

example : «sleb$fuel» (m := Option) 100 #[17,42] (-9223372036854775808:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,128,128,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (9223372036854775807:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,255,255,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1:Int64)=some ((),#[17,42,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (0:Int64)=some ((),#[17,42,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1:Int64)=some ((),#[17,42,1]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-128:Int64)=some ((),#[17,42,128,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (127:Int64)=some ((),#[17,42,255,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-129:Int64)=some ((),#[17,42,255,126]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (128:Int64)=some ((),#[17,42,128,1]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-66:Int64)=some ((),#[17,42,190,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-65:Int64)=some ((),#[17,42,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-64:Int64)=some ((),#[17,42,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-63:Int64)=some ((),#[17,42,65]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-62:Int64)=some ((),#[17,42,66]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (62:Int64)=some ((),#[17,42,62]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (63:Int64)=some ((),#[17,42,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (64:Int64)=some ((),#[17,42,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (65:Int64)=some ((),#[17,42,193,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (66:Int64)=some ((),#[17,42,194,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-8194:Int64)=some ((),#[17,42,254,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-8193:Int64)=some ((),#[17,42,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-8192:Int64)=some ((),#[17,42,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-8191:Int64)=some ((),#[17,42,129,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-8190:Int64)=some ((),#[17,42,130,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (8190:Int64)=some ((),#[17,42,254,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (8191:Int64)=some ((),#[17,42,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (8192:Int64)=some ((),#[17,42,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (8193:Int64)=some ((),#[17,42,129,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (8194:Int64)=some ((),#[17,42,130,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1048578:Int64)=some ((),#[17,42,254,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1048577:Int64)=some ((),#[17,42,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1048576:Int64)=some ((),#[17,42,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1048575:Int64)=some ((),#[17,42,129,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-1048574:Int64)=some ((),#[17,42,130,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1048574:Int64)=some ((),#[17,42,254,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1048575:Int64)=some ((),#[17,42,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1048576:Int64)=some ((),#[17,42,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1048577:Int64)=some ((),#[17,42,129,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (1048578:Int64)=some ((),#[17,42,130,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-134217730:Int64)=some ((),#[17,42,254,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-134217729:Int64)=some ((),#[17,42,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-134217728:Int64)=some ((),#[17,42,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-134217727:Int64)=some ((),#[17,42,129,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-134217726:Int64)=some ((),#[17,42,130,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (134217726:Int64)=some ((),#[17,42,254,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (134217727:Int64)=some ((),#[17,42,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (134217728:Int64)=some ((),#[17,42,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (134217729:Int64)=some ((),#[17,42,129,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (134217730:Int64)=some ((),#[17,42,130,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-17179869186:Int64)=some ((),#[17,42,254,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-17179869185:Int64)=some ((),#[17,42,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-17179869184:Int64)=some ((),#[17,42,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-17179869183:Int64)=some ((),#[17,42,129,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-17179869182:Int64)=some ((),#[17,42,130,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (17179869182:Int64)=some ((),#[17,42,254,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (17179869183:Int64)=some ((),#[17,42,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (17179869184:Int64)=some ((),#[17,42,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (17179869185:Int64)=some ((),#[17,42,129,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (17179869186:Int64)=some ((),#[17,42,130,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-2199023255554:Int64)=some ((),#[17,42,254,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-2199023255553:Int64)=some ((),#[17,42,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-2199023255552:Int64)=some ((),#[17,42,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-2199023255551:Int64)=some ((),#[17,42,129,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-2199023255550:Int64)=some ((),#[17,42,130,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (2199023255550:Int64)=some ((),#[17,42,254,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (2199023255551:Int64)=some ((),#[17,42,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (2199023255552:Int64)=some ((),#[17,42,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (2199023255553:Int64)=some ((),#[17,42,129,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (2199023255554:Int64)=some ((),#[17,42,130,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-281474976710658:Int64)=some ((),#[17,42,254,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-281474976710657:Int64)=some ((),#[17,42,255,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-281474976710656:Int64)=some ((),#[17,42,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-281474976710655:Int64)=some ((),#[17,42,129,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-281474976710654:Int64)=some ((),#[17,42,130,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (281474976710654:Int64)=some ((),#[17,42,254,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (281474976710655:Int64)=some ((),#[17,42,255,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (281474976710656:Int64)=some ((),#[17,42,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (281474976710657:Int64)=some ((),#[17,42,129,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (281474976710658:Int64)=some ((),#[17,42,130,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-36028797018963970:Int64)=some ((),#[17,42,254,255,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-36028797018963969:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-36028797018963968:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-36028797018963967:Int64)=some ((),#[17,42,129,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-36028797018963966:Int64)=some ((),#[17,42,130,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (36028797018963966:Int64)=some ((),#[17,42,254,255,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (36028797018963967:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (36028797018963968:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (36028797018963969:Int64)=some ((),#[17,42,129,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (36028797018963970:Int64)=some ((),#[17,42,130,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-4611686018427387906:Int64)=some ((),#[17,42,254,255,255,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-4611686018427387905:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,255,191,127]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-4611686018427387904:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-4611686018427387903:Int64)=some ((),#[17,42,129,128,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (-4611686018427387902:Int64)=some ((),#[17,42,130,128,128,128,128,128,128,128,64]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (4611686018427387902:Int64)=some ((),#[17,42,254,255,255,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (4611686018427387903:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,255,63]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (4611686018427387904:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (4611686018427387905:Int64)=some ((),#[17,42,129,128,128,128,128,128,128,128,192,0]) := by decide
example : «sleb$fuel» (m := Option) 100 #[17,42] (4611686018427387906:Int64)=some ((),#[17,42,130,128,128,128,128,128,128,128,192,0]) := by decide

example : «sleb$fuel» (m := Option) 96 #[17,42] (-9223372036854775808:Int64)=some ((),#[17,42,128,128,128,128,128,128,128,128,128,127]) := by decide
example : «sleb$fuel» (m := Option) 95 #[17,42] (-9223372036854775808:Int64)=none := by decide
example : «sleb$fuel» (m := Option) 94 #[17,42] (9223372036854775807:Int64)=some ((),#[17,42,255,255,255,255,255,255,255,255,255,0]) := by decide
example : «sleb$fuel» (m := Option) 93 #[17,42] (9223372036854775807:Int64)=none := by decide
example : «sleb$fuel» (m := Option) 5 #[17,42] (-64:Int64)=some ((),#[17,42,64]) := by decide
example : «sleb$fuel» (m := Option) 4 #[17,42] (-64:Int64)=none := by decide
example : «sleb$fuel» (m := Option) 5 #[17,42] (63:Int64)=some ((),#[17,42,63]) := by decide
example : «sleb$fuel» (m := Option) 4 #[17,42] (63:Int64)=none := by decide

#print axioms unsigned_rank
#print axioms low_nat
#print axioms low_int
#print axioms cont_nat
#print axioms next_rank
#print axioms sign_rank
#print axioms stop_iff
#print axioms fits_zero
#print axioms span_next
#print axioms fits_step
#print axioms rank_full
#print axioms digits_length
#print axioms terminal_decode
#print axioms continued_decode
#print axioms digits_value
#print axioms minimal
#print axioms shift_const
#print axioms int_ofInt7
#print axioms emit_route
#print axioms emit_stop
#print axioms emit_step
#print axioms emit_loop
#print axioms encode_exact
#print axioms reconstruction
#print axioms canonical_size
end Vesper.WasmSlebProof
