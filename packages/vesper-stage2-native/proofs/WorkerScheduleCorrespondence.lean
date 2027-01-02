import WorkerScheduleExtracted
import ScopedMemory

namespace Vesper.WorkerScheduleCorrespondence

open ScopedMemory ScopedMemory.Workers

-- Named layout, opcode, and fuel constants matching the extracted lowering sources.
abbrev pageBytesNat : Nat := 65536
abbrev pageShiftU32 : UInt32 := 16
abbrev wasm32MaxPages : UInt64 := 65536
abbrev threadedDataStart : Nat := 4096
abbrev workerSlabMinBytes : UInt64 := 4194304
abbrev workerSlabMaxBytes : UInt64 := 268435456
abbrev workerSlabsShareBits : UInt32 := 2
abbrev workerCellBytes : Nat := 262144
abbrev retAreaBytes : Nat := 112
abbrev sequenceHeaderBytes : Nat := 8
abbrev sequenceSlotShift : Nat := 3
abbrev sequenceSlotBytes : Nat := 2 ^ sequenceSlotShift
abbrev minParallelIterations : Nat := 2
abbrev wordShiftBits : Nat := 64
abbrev maxWorkerExponent : Nat := 63
abbrev maxWorkerCount : Nat := 2 ^ maxWorkerExponent
abbrev slabLoopStepFuel : Nat := 3
abbrev slabExitFuel : Nat := 10
abbrev u32Modulus : Nat := 4294967296
abbrev u64Modulus : Nat := 18446744073709551616
abbrev shiftMaskU32 : Nat := 63
abbrev shiftMaskBits : Nat := 6

abbrev ctlInitState : Nat := 0
abbrev ctlEpoch : Nat := 64
abbrev ctlActiveWorkers : Nat := 128
abbrev ctlTrapFlag : Nat := 192
abbrev ctlNextIdx : Nat := 256
abbrev ctlJobTotalN : Nat := 328
abbrev ctlJobCallable : Nat := 384
abbrev ctlJobData : Nat := 392
abbrev ctlPoolStarted : Nat := 400
abbrev ctlStop : Nat := 408
abbrev ctlMapSlots : Nat := 416
abbrev ctlMapBase : Nat := 424
abbrev ctlMapBytes : Nat := 432
abbrev ctlMapWidth : Nat := 440
abbrev ctlMapItems : Nat := 448
abbrev ctlWordBytes : Nat := 8
abbrev ctlRegionEnd : Nat := ctlMapItems + ctlWordBytes

abbrev heapLimitAfterHeap : UInt32 := 3
abbrev inJobAfterHeap : UInt32 := 4
abbrev slabBaseAfterHeap : UInt32 := 5
abbrev fastLimitAfterHeap : UInt32 := 6
abbrev parallelismAfterHeap : UInt32 := 7
abbrev laneAfterHeap : UInt32 := 8

abbrev opConstant : UInt64 := 0
abbrev opAdd : UInt64 := 1
abbrev opSub : UInt64 := 2
abbrev opMul : UInt64 := 3
abbrev opAnd : UInt64 := 4
abbrev opCompare : UInt64 := 12
abbrev opSelect : UInt64 := 14
abbrev opLoad : UInt64 := 23
abbrev opStoreQword : UInt64 := 27
abbrev cmpNotEqual : UInt64 := 1
abbrev cmpUnsignedLess : UInt64 := 6
abbrev cmpUnsignedLessEqual : UInt64 := 9
abbrev byteBits : UInt64 := 8
abbrev qwordBits : UInt64 := 64
abbrev headerAlignment : UInt64 := 8
abbrev firstWord : UInt64 := 0
abbrev secondWord : UInt64 := 8
abbrev thirdWord : UInt64 := 16
abbrev headerBytes : UInt64 := 24
abbrev stringLengthOffset : UInt64 := firstWord
abbrev sequenceLengthOffset : UInt64 := firstWord
abbrev sequenceDataOffset : UInt64 := thirdWord
abbrev sliceBaseOffset : UInt64 := firstWord
abbrev sliceStartOffset : UInt64 := secondWord
abbrev sliceLengthOffset : UInt64 := thirdWord
abbrev headerWords : UInt64 := 2
abbrev recordWords : UInt64 := 4
abbrev wordBytes : UInt64 := 8
abbrev homeBytes : UInt64 := 8
abbrev homeMask : UInt64 := 7
abbrev workerRecordBytes : UInt64 := 24
abbrev noValueSentinel : UInt64 := 0xffffffffffffffff
abbrev byteViewText : UInt8 := 0
abbrev byteViewSlice : UInt8 := 1
abbrev roleNone : UInt8 := 0
abbrev roleOwner : UInt8 := 1
abbrev roleSchedule : UInt8 := 2
abbrev roleCallback : UInt8 := 3

abbrev appendFuelMin : Nat := 16
abbrev initFallbackFuelMin : Nat := 18
abbrev viewLengthFuelMin : Nat := 20
abbrev readByteFuelMin : Nat := 23
abbrev checkedWordMinWords : Nat := 2
abbrev checkedWordHeadroom : Nat := 40
abbrev hasValueStepFuel : Nat := 9

abbrev ctxEntryBytes : Nat := 16
abbrev ctxEntryBytesU64 : UInt64 := 16
abbrev scopeTicketAt : Nat := 0
abbrev scopeBodyAt : Nat := 8
abbrev touchAddress : UInt32 := 1
abbrev touchLoad : UInt32 := 2
abbrev touchStore : UInt32 := 3
abbrev touchWords : Nat := 4
abbrev touchOffsetLo : Nat := 1
abbrev touchOffsetHi : Nat := 2
abbrev touchOffsetKind : Nat := 3
abbrev slotInnerStepFuel : Nat := 14
abbrev slotInnerBaseFuel : Nat := 10
abbrev slotOuterBaseFuel : Nat := 6
abbrev forkBeginMark : UInt32 := 0
abbrev forkMidMark : UInt32 := 1
abbrev forkEndMark : UInt32 := 2
abbrev forkSerialMark : UInt32 := 3
abbrev forkLocalMark : UInt32 := 4

private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)

private theorem opt_pure {α : Type} (x : α) : (Pure.pure x : Option α) = some x := rfl

private theorem u64_add_toNat_lt {a b : UInt64} (h : a.toNat + b.toNat < u64Modulus) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem nat_toUInt64_toNat_lt {n : Nat} (h : n < u64Modulus) :
    (Nat.toUInt64 n).toNat = n := by
  change n % u64Modulus = n
  exact Nat.mod_eq_of_lt h

private theorem shr_u64_exact (x : UInt64) (s : UInt32)
    (hpos : 0 < s.toNat) (hlt : s.toNat < wordShiftBits) :
    (Vesper.wrapping_shr_u64 x s).toNat = x.toNat / 2 ^ s.toNat := by
  have hs_lt : s.toNat < wordShiftBits := hlt
  have hmask : (s &&& (63 : UInt32)) = s := by
    apply u32_ext
    have hval : (s &&& (63 : UInt32)).toNat = s.toNat &&& shiftMaskU32 := by
      rw [UInt32.toNat_and]; rfl
    rw [hval]
    have : shiftMaskU32 = 2 ^ shiftMaskBits - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by dsimp [wordShiftBits, shiftMaskBits] at hs_lt ⊢; exact hs_lt)
  have hs_ne : (s == (0 : UInt32)) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h
    rw [h] at hpos
    exact Nat.lt_irrefl 0 hpos
  unfold Vesper.wrapping_shr_u64 Vesper.«$block_wrapping_shr_u64_0»
  simp only [Id.run, pure, hmask, hs_ne, Bool.false_eq_true, ↓reduceIte,
    Vesper.«$block_wrapping_shr_u64_2», Vesper.«$block_wrapping_shr_u64_3»]
  have hrot1 :
      (UInt64.ofBitVec (BitVec.rotateRight (UInt64.toBitVec 1) s.toBitVec.toNat)).toNat =
        2 ^ (wordShiftBits - s.toNat) := by
    rw [UInt64.toNat_ofBitVec, BitVec.toNat_rotateRight]
    have hsn : s.toBitVec.toNat = s.toNat := rfl
    rw [hsn]
    have h1 : (UInt64.toBitVec 1).toNat = 1 := rfl
    rw [h1]
    have hsn_mod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs_lt
    rw [hsn_mod]
    have hsh1 : 1 >>> s.toNat = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
    rw [hsh1, Nat.zero_or, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hkeep :
      (UInt64.ofBitVec (BitVec.rotateRight (UInt64.toBitVec 1) s.toBitVec.toNat) - 1).toNat =
        2 ^ (wordShiftBits - s.toNat) - 1 := by
    rw [UInt64.toNat_sub, hrot1]
    have hpow_le : 1 ≤ 2 ^ (wordShiftBits - s.toNat) := Nat.one_le_pow _ _ (by decide)
    have hpow_lt : 2 ^ (wordShiftBits - s.toNat) < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by dsimp [wordShiftBits] at hs_lt ⊢; omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]
    omega
  rw [UInt64.toNat_and, hkeep, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofBitVec,
    BitVec.toNat_rotateRight]
  have hsn : s.toBitVec.toNat = s.toNat := rfl
  rw [hsn]
  have hmod_eq : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs_lt
  rw [hmod_eq]
  have hlo : (x.toNat >>> s.toNat) < 2 ^ (64 - s.toNat) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have hmul : 2 ^ (64 - s.toNat) * 2 ^ s.toNat = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hhi_eq : (x.toNat <<< (64 - s.toNat)) % 2 ^ 64 % 2 ^ (64 - s.toNat) = 0 := by
    have hmod_dvd : 2 ^ (64 - s.toNat) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hmod_dvd, Nat.shiftLeft_eq, Nat.mul_mod_left]
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 64 - s.toNat
  · have hhi_bit : ((x.toNat <<< (64 - s.toNat)) % 2 ^ 64).testBit i = false := by
      have : ((x.toNat <<< (64 - s.toNat)) % 2 ^ 64).testBit i =
          (((x.toNat <<< (64 - s.toNat)) % 2 ^ 64) % 2 ^ (64 - s.toNat)).testBit i := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
          decide_eq_true (show i < 64 by omega), decide_eq_true hi,
          Bool.true_and, Bool.true_and]
        rw [Nat.testBit_mod_two_pow, decide_eq_true (show i < 64 by omega), Bool.true_and]
      rw [this, hhi_eq]; simp
    simp [hi, hhi_bit, Nat.shiftRight_eq_div_pow]
  · have hlo_bit : (x.toNat >>> s.toNat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, Nat.shiftRight_eq_div_pow] at hlo_bit ⊢
    exact hlo_bit

private theorem shl_u64_page_shift (x : UInt64) :
    (Vesper.wrapping_shl_u64 x pageShiftU32).toNat = (x.toNat * pageBytesNat) % u64Modulus := by
  unfold Vesper.wrapping_shl_u64 Vesper.«$block_wrapping_shl_u64_0»
  simp only [Id.run, pure, UInt64.toNat_mul, UInt64.toNat_ofBitVec, BitVec.toNat_rotateLeft]
  have hrot : (BitVec.rotateLeft (UInt64.toBitVec 1) (UInt32.toBitVec 16).toNat).toNat = 65536 := by
    decide
  rw [← BitVec.toNat_rotateLeft, hrot]

private theorem page_align_bounds (bytes : UInt64)
    (hlo : workerSlabMinBytes ≤ bytes) (hhi : bytes ≤ workerSlabMaxBytes) :
    let slab := Vesper.wrapping_shl_u64 (Vesper.wrapping_shr_u64 bytes pageShiftU32) pageShiftU32
    slab.toNat % pageBytesNat = 0 ∧
      workerSlabMinBytes ≤ slab ∧
      slab ≤ workerSlabMaxBytes ∧
      workerCellBytes < slab.toNat := by
  intro slab
  have hshr : (Vesper.wrapping_shr_u64 bytes pageShiftU32).toNat = bytes.toNat / pageBytesNat := by
    have h := shr_u64_exact bytes pageShiftU32 (by decide) (by decide)
    simpa [pageShiftU32, pageBytesNat] using h
  have hloN : 4194304 ≤ bytes.toNat := UInt64.le_iff_toNat_le.mp hlo
  have hhiN : bytes.toNat ≤ 268435456 := UInt64.le_iff_toNat_le.mp hhi
  have hslab : slab.toNat = (bytes.toNat / pageBytesNat) * pageBytesNat := by
    dsimp [slab]
    rw [shl_u64_page_shift, hshr]
    apply Nat.mod_eq_of_lt
    dsimp [pageBytesNat, u64Modulus]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hslab]; exact Nat.mul_mod_left _ _
  · rw [UInt64.le_iff_toNat_le, hslab]
    change 4194304 ≤ (bytes.toNat / 65536) * 65536
    omega
  · rw [UInt64.le_iff_toNat_le, hslab]
    change (bytes.toNat / 65536) * 65536 ≤ 268435456
    omega
  · rw [hslab]
    change 262144 < (bytes.toNat / 65536) * 65536
    omega

namespace Wasm

private theorem slab_finish_exact (fuel : Nat) (maxPages share : UInt64)
    (hfuel : 6 ≤ fuel) :
    let clamped :=
      if share < workerSlabMinBytes then workerSlabMinBytes
      else if share > workerSlabMaxBytes then workerSlabMaxBytes
      else share
    let slab := Vesper.wrapping_shl_u64 (Vesper.wrapping_shr_u64 clamped pageShiftU32) pageShiftU32
    Vesper.«$block_worker_slab_bytes_2$fuel» (m := Option) fuel share maxPages = some slab ∧
      slab.toNat % pageBytesNat = 0 ∧
      workerSlabMinBytes ≤ slab ∧
      slab ≤ workerSlabMaxBytes ∧
      workerCellBytes < slab.toNat := by
  intro clamped slab
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by omega⟩
  have hcl_lo : workerSlabMinBytes ≤ clamped := by
    dsimp [clamped]
    split
    · exact UInt64.le_refl _
    · rename_i h1
      split
      · rw [UInt64.le_iff_toNat_le]; change 4194304 ≤ 268435456; decide
      · rw [UInt64.le_iff_toNat_le]
        exact Nat.le_of_not_lt (fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h))
  have hcl_hi : clamped ≤ workerSlabMaxBytes := by
    dsimp [clamped]
    split
    · rw [UInt64.le_iff_toNat_le]; change 4194304 ≤ 268435456; decide
    · split
      · exact UInt64.le_refl _
      · rename_i h2
        rw [UInt64.le_iff_toNat_le]
        exact Nat.le_of_not_lt (fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h))
  refine ⟨?_, page_align_bounds clamped hcl_lo hcl_hi⟩
  unfold Vesper.«$block_worker_slab_bytes_2$fuel»
  dsimp only
  by_cases h1 : share < workerSlabMinBytes
  · have hcl : clamped = workerSlabMinBytes := ite_eq_left h1
    rw [show decide (share < workerSlabMinBytes) = true from decide_eq_true h1]
    simp only [↓reduceIte, Vesper.«$block_worker_slab_bytes_7$fuel»,
      Vesper.«$block_worker_slab_bytes_9$fuel», opt_pure]
    dsimp [slab]; rw [hcl]
  · have h1f : decide (share < workerSlabMinBytes) = false := decide_eq_false h1
    rw [h1f]
    simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_worker_slab_bytes_8$fuel»]
    by_cases h2 : share > workerSlabMaxBytes
    · have hcl : clamped = workerSlabMaxBytes := by
        dsimp [clamped]; simp [h1, h2]
      rw [show decide (share > workerSlabMaxBytes) = true from decide_eq_true h2]
      simp only [↓reduceIte, Vesper.«$block_worker_slab_bytes_10$fuel»,
        Vesper.«$block_worker_slab_bytes_12$fuel», Vesper.«$block_worker_slab_bytes_9$fuel»,
        opt_pure]
      dsimp [slab]; rw [hcl]
    · have hcl : clamped = share := by
        dsimp [clamped]; simp [h1, h2]
      rw [show decide (share > workerSlabMaxBytes) = false from decide_eq_false h2]
      simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_worker_slab_bytes_11$fuel»,
        Vesper.«$block_worker_slab_bytes_12$fuel», Vesper.«$block_worker_slab_bytes_9$fuel»,
        opt_pure]
      dsimp [slab]; rw [hcl]

private theorem slab_loop_terminates (e : Nat) (maxPages share k workers : UInt64) (fuel : Nat)
    (he : e ≤ maxWorkerExponent) (hk : k.toNat = 2 ^ e) (hw : workers.toNat ≤ maxWorkerCount)
    (hfuel : slabLoopStepFuel * (maxWorkerExponent - e) + slabExitFuel ≤ fuel) :
    ∃ slab : UInt64,
      Vesper.«$block_worker_slab_bytes_1$fuel» (m := Option) fuel share k maxPages workers =
        some slab ∧
      slab.toNat % pageBytesNat = 0 ∧
      workerSlabMinBytes ≤ slab ∧
      slab ≤ workerSlabMaxBytes ∧
      workerCellBytes < slab.toNat := by
  by_cases hdone : k ≥ workers
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := by
      refine ⟨fuel - 8, ?_⟩
      dsimp [slabExitFuel] at hfuel; omega
    unfold Vesper.«$block_worker_slab_bytes_1$fuel»
    have ht : decide (k ≥ workers) = true := decide_eq_true hdone
    simp only [ht, ↓reduceIte, Vesper.«$block_worker_slab_bytes_3$fuel»
      ]
    obtain ⟨heq, hb⟩ := slab_finish_exact (f + 6) maxPages share (by omega)
    exact ⟨_, heq, hb⟩
  · have hlt_e : e < maxWorkerExponent := by
      apply Nat.lt_of_not_ge
      intro hge
      have heq : e = maxWorkerExponent := by omega
      apply hdone
      rw [ge_iff_le, UInt64.le_iff_toNat_le, hk, heq]
      exact hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := by
      refine ⟨fuel - 3, ?_⟩
      dsimp [slabLoopStepFuel, slabExitFuel] at hfuel; omega
    unfold Vesper.«$block_worker_slab_bytes_1$fuel»
    have hf : decide (k ≥ workers) = false := decide_eq_false hdone
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Vesper.«$block_worker_slab_bytes_4$fuel»,
      Vesper.«$block_worker_slab_bytes_5$fuel», ]
    have hk2 : (k * 2).toNat = 2 ^ (e + 1) := by
      rw [UInt64.toNat_mul, hk]
      have h2 : (2 : UInt64).toNat = 2 := rfl
      rw [h2, ← Nat.pow_succ]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [maxWorkerExponent] at hlt_e; omega))
    apply slab_loop_terminates (e + 1) maxPages (Vesper.wrapping_shr_u64 share 1) (k * 2)
      workers f (by omega) hk2 hw
    dsimp [slabLoopStepFuel, slabExitFuel] at hfuel ⊢
    omega
termination_by maxWorkerExponent - e

/-- Fuel budget covering the 63 doublings of `worker_slab_bytes` plus entry and clamp blocks. -/
abbrev workerSlabFuel : Nat := slabLoopStepFuel * maxWorkerExponent + slabExitFuel + 2

/-- For every worker count up to `2^63`, `worker_slab_bytes$fuel` terminates with sufficient fuel. -/
theorem slab_fuel (maxPages workers : UInt64) (hw : workers.toNat ≤ maxWorkerCount) :
    ∃ slab : UInt64,
      Vesper.«worker_slab_bytes$fuel» (m := Option) workerSlabFuel maxPages workers = some slab := by
  unfold Vesper.«worker_slab_bytes$fuel» Vesper.«$block_worker_slab_bytes_0$fuel»
  obtain ⟨slab, heq, _⟩ := slab_loop_terminates 0 maxPages
    (Vesper.wrapping_shr_u64 (maxPages * 65536) 2) 1 workers
    (slabLoopStepFuel * maxWorkerExponent + slabExitFuel)
    (by decide) (by rfl) hw (Nat.le_refl _)
  exact ⟨slab, heq⟩

/-- Every slab returned by `worker_slab_bytes$fuel` is page-aligned, clamped to
`[WORKER_SLAB_MIN_BYTES, WORKER_SLAB_MAX_BYTES]`, and strictly larger than `WORKER_CELL_BYTES`. -/
theorem slab_bounds (maxPages workers slab : UInt64) (fuel : Nat)
    (hw : workers.toNat ≤ maxWorkerCount) (hfuel : workerSlabFuel ≤ fuel)
    (hres : Vesper.«worker_slab_bytes$fuel» (m := Option) fuel maxPages workers = some slab) :
    slab.toNat % pageBytesNat = 0 ∧
      workerSlabMinBytes ≤ slab ∧
      slab ≤ workerSlabMaxBytes ∧
      workerCellBytes < slab.toNat := by
  have hge2 : 2 ≤ fuel := by
    have : 2 ≤ workerSlabFuel := by decide
    exact Nat.le_trans this hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  unfold Vesper.«worker_slab_bytes$fuel» Vesper.«$block_worker_slab_bytes_0$fuel» at hres
  dsimp only at hres
  have hf_ge : slabLoopStepFuel * (maxWorkerExponent - 0) + slabExitFuel ≤ f := by
    dsimp [workerSlabFuel, slabLoopStepFuel, maxWorkerExponent, slabExitFuel] at hfuel ⊢
    omega
  obtain ⟨slab', heq, hbounds⟩ := slab_loop_terminates 0 maxPages
    (Vesper.wrapping_shr_u64 (maxPages * 65536) 2) 1 workers f
    (by decide) (by rfl) hw hf_ge
  rw [heq] at hres
  cases hres
  exact hbounds

/-- `wide_heap` selects 64-bit linear memory addresses strictly above `WASM32_MAX_PAGES`. -/
theorem wide_heap_iff (maxPages : UInt64) :
    Vesper.wide_heap maxPages = true ↔ wasm32MaxPages < maxPages := by
  unfold Vesper.wide_heap Vesper.«$block_wide_heap_0» wasm32MaxPages
  simp only [Id.run, pure, decide_eq_true_eq]

/-- The extracted after-heap globals, including `fast_limit_global` and `lane_global`,
are pairwise distinct when `heap + LANE_AFTER_HEAP` fits in `UInt32`. -/
theorem lane_globals (heap : UInt32) (hfit : heap.toNat + laneAfterHeap.toNat < UInt32.size) :
    ([heap + heapLimitAfterHeap, heap + inJobAfterHeap, heap + slabBaseAfterHeap,
      Vesper.fast_limit_global heap, heap + parallelismAfterHeap,
      Vesper.lane_global heap] : List UInt32).Nodup := by
  have hfast : Vesper.fast_limit_global heap = heap + fastLimitAfterHeap := by
    unfold Vesper.fast_limit_global Vesper.«$block_fast_limit_global_0» fastLimitAfterHeap
    simp only [Id.run, pure]
  have hlane : Vesper.lane_global heap = heap + laneAfterHeap := by
    unfold Vesper.lane_global Vesper.«$block_lane_global_0» laneAfterHeap
    simp only [Id.run, pure]
  rw [hfast, hlane]
  have ne_add (a b : UInt32) (ha : a.toNat ≤ 8) (hb : b.toNat ≤ 8) (hab : a.toNat ≠ b.toNat) :
      heap + a ≠ heap + b := by
    intro eq
    have htn := congrArg UInt32.toNat eq
    rw [UInt32.toNat_add, UInt32.toNat_add] at htn
    have hlt : heap.toNat + 8 < u32Modulus := hfit
    have h1 : (heap.toNat + a.toNat) % u32Modulus = heap.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (heap.toNat + b.toNat) % u32Modulus = heap.toNat + b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    change (heap.toNat + a.toNat) % u32Modulus = (heap.toNat + b.toNat) % u32Modulus at htn
    rw [h1, h2] at htn
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨ne_add heapLimitAfterHeap inJobAfterHeap (by decide) (by decide) (by decide),
          ne_add heapLimitAfterHeap slabBaseAfterHeap (by decide) (by decide) (by decide),
          ne_add heapLimitAfterHeap fastLimitAfterHeap (by decide) (by decide) (by decide),
          ne_add heapLimitAfterHeap parallelismAfterHeap (by decide) (by decide) (by decide),
          ne_add heapLimitAfterHeap laneAfterHeap (by decide) (by decide) (by decide)⟩,
         ⟨ne_add inJobAfterHeap slabBaseAfterHeap (by decide) (by decide) (by decide),
          ne_add inJobAfterHeap fastLimitAfterHeap (by decide) (by decide) (by decide),
          ne_add inJobAfterHeap parallelismAfterHeap (by decide) (by decide) (by decide),
          ne_add inJobAfterHeap laneAfterHeap (by decide) (by decide) (by decide)⟩,
         ⟨ne_add slabBaseAfterHeap fastLimitAfterHeap (by decide) (by decide) (by decide),
          ne_add slabBaseAfterHeap parallelismAfterHeap (by decide) (by decide) (by decide),
          ne_add slabBaseAfterHeap laneAfterHeap (by decide) (by decide) (by decide)⟩,
         ⟨ne_add fastLimitAfterHeap parallelismAfterHeap (by decide) (by decide) (by decide),
          ne_add fastLimitAfterHeap laneAfterHeap (by decide) (by decide) (by decide)⟩,
         ne_add parallelismAfterHeap laneAfterHeap (by decide) (by decide) (by decide)⟩

/-- Layout of the threaded Wasm worker slabs, control page, return areas, and map arena. -/
structure PoolLayout where
  ctlBase : Nat
  retBase : Nat
  slabBase : Nat
  mapBase : Nat
  slabSize : Nat
  workers : Nat
  mapWidth : Nat
  mapItems : Nat
  ctlAboveData : threadedDataStart ≤ ctlBase
  retAfterCtl : ctlBase + ctlRegionEnd ≤ retBase
  slabAfterRet : retBase + workers * retAreaBytes ≤ slabBase
  mapAfterSlab : slabBase + workers * slabSize ≤ mapBase
  cellFits : workerCellBytes < slabSize

def workerCellLoan (l : PoolLayout) (i : Nat) : Loan :=
  ⟨l.slabBase + i * l.slabSize, l.slabBase + i * l.slabSize + workerCellBytes, true⟩

def workerHeapLoan (l : PoolLayout) (i : Nat) : Loan :=
  ⟨l.slabBase + i * l.slabSize + workerCellBytes, l.slabBase + (i + 1) * l.slabSize, true⟩

def controlLoan (l : PoolLayout) : Loan :=
  ⟨l.ctlBase, l.ctlBase + ctlRegionEnd, true⟩

def retAreaLoan (l : PoolLayout) (i : Nat) : Loan :=
  ⟨l.retBase + i * retAreaBytes, l.retBase + (i + 1) * retAreaBytes, true⟩

def mapSlotLoan (l : PoolLayout) (idx : Nat) : Loan :=
  ⟨l.mapBase + sequenceHeaderBytes + idx * l.mapWidth,
   l.mapBase + sequenceHeaderBytes + (idx + 1) * l.mapWidth, true⟩

def mapPtrLoan (l : PoolLayout) (idx : Nat) : Loan :=
  ⟨l.mapBase + sequenceHeaderBytes + idx * sequenceSlotBytes,
   l.mapBase + sequenceHeaderBytes + (idx + 1) * sequenceSlotBytes, true⟩

/-- Distinct workers' cell stacks, heap slabs, control block, return areas, and map output
slots are pairwise `ScopedMemory.Separate`, and slab-bound checks follow from `slab_bounds`. -/
theorem regions_separate (l : PoolLayout) (i j : Nat)
    (hi : i < l.workers) (hj : j < l.workers) (hij : i ≠ j) :
    Separate (workerCellLoan l i) (workerHeapLoan l i) ∧
    Separate (workerCellLoan l i) (workerCellLoan l j) ∧
    Separate (workerHeapLoan l i) (workerHeapLoan l j) ∧
    Separate (workerCellLoan l i) (workerHeapLoan l j) ∧
    Separate (controlLoan l) (workerCellLoan l i) ∧
    Separate (controlLoan l) (workerHeapLoan l i) ∧
    Separate (controlLoan l) (retAreaLoan l i) ∧
    Separate (retAreaLoan l i) (retAreaLoan l j) ∧
    Separate (retAreaLoan l i) (workerCellLoan l j) ∧
    Separate (retAreaLoan l i) (workerHeapLoan l j) ∧
    Separate (workerCellLoan l i) (mapSlotLoan l j) ∧
    Separate (workerHeapLoan l i) (mapSlotLoan l j) ∧
    Separate (mapSlotLoan l i) (mapSlotLoan l j) ∧
    Separate (mapPtrLoan l i) (mapPtrLoan l j) := by
  have cellLt := l.cellFits
  have stepSlab {a b : Nat} (hab : a < b) : (a + 1) * l.slabSize ≤ b * l.slabSize :=
    Nat.mul_le_mul_right l.slabSize hab
  have stepRet {a b : Nat} (hab : a < b) : (a + 1) * retAreaBytes ≤ b * retAreaBytes :=
    Nat.mul_le_mul_right retAreaBytes hab
  have stepMap {a b : Nat} (hab : a < b) : (a + 1) * l.mapWidth ≤ b * l.mapWidth :=
    Nat.mul_le_mul_right l.mapWidth hab
  have stepPtr {a b : Nat} (hab : a < b) :
      (a + 1) * sequenceSlotBytes ≤ b * sequenceSlotBytes :=
    Nat.mul_le_mul_right sequenceSlotBytes hab
  have slabEndI : (i + 1) * l.slabSize ≤ l.workers * l.slabSize := stepSlab hi
  have retEndI : (i + 1) * retAreaBytes ≤ l.workers * retAreaBytes := stepRet hi
  have retEndJ : (j + 1) * retAreaBytes ≤ l.workers * retAreaBytes := stepRet hj
  have slabStartI : i * l.slabSize + l.slabSize = (i + 1) * l.slabSize := (Nat.succ_mul _ _).symm
  have slabStartJ : j * l.slabSize + l.slabSize = (j + 1) * l.slabSize := (Nat.succ_mul _ _).symm
  have hretCtl := l.retAfterCtl
  have hslabRet := l.slabAfterRet
  have hmapSlab := l.mapAfterSlab
  have hpair : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .inl (by dsimp [workerCellLoan, workerHeapLoan]; omega)
  · rcases hpair with h | h
    · have := stepSlab h; exact .inl (by dsimp [workerCellLoan]; omega)
    · have := stepSlab h; exact .inr (.inl (by dsimp [workerCellLoan]; omega))
  · rcases hpair with h | h
    · have := stepSlab h; exact .inl (by dsimp [workerHeapLoan]; omega)
    · have := stepSlab h; exact .inr (.inl (by dsimp [workerHeapLoan]; omega))
  · rcases hpair with h | h
    · have := stepSlab h; exact .inl (by dsimp [workerCellLoan, workerHeapLoan]; omega)
    · have := stepSlab h; exact .inr (.inl (by dsimp [workerCellLoan, workerHeapLoan]; omega))
  · exact .inl (by dsimp [controlLoan, workerCellLoan]; omega)
  · exact .inl (by dsimp [controlLoan, workerHeapLoan]; omega)
  · exact .inl (by dsimp [controlLoan, retAreaLoan]; omega)
  · rcases hpair with h | h
    · have := stepRet h; exact .inl (by dsimp [retAreaLoan]; omega)
    · have := stepRet h; exact .inr (.inl (by dsimp [retAreaLoan]; omega))
  · exact .inl (by dsimp [retAreaLoan, workerCellLoan]; omega)
  · exact .inl (by dsimp [retAreaLoan, workerHeapLoan]; omega)
  · exact .inl (by dsimp [workerCellLoan, mapSlotLoan]; omega)
  · exact .inl (by dsimp [workerHeapLoan, mapSlotLoan]; omega)
  · rcases hpair with h | h
    · have := stepMap h; exact .inl (by dsimp [mapSlotLoan]; omega)
    · have := stepMap h; exact .inr (.inl (by dsimp [mapSlotLoan]; omega))
  · rcases hpair with h | h
    · have := stepPtr h; exact .inl (by dsimp [mapPtrLoan]; omega)
    · have := stepPtr h; exact .inr (.inl (by dsimp [mapPtrLoan]; omega))

/-- Pool state tracking atomic `CTL_NEXT_IDX`, `CTL_ACTIVE_WORKERS`, and claimed indices. -/
structure PoolState where
  totalN : Nat
  nextIdx : Nat
  activeWorkers : Nat
  claims : List Nat

inductive PoolStep : PoolState → PoolState → Prop
  | claim {s : PoolState} (h : s.nextIdx < s.totalN) :
      PoolStep s { s with nextIdx := s.nextIdx + 1, claims := s.nextIdx :: s.claims }
  | finish {s : PoolState} (hdone : s.totalN ≤ s.nextIdx) (hact : 0 < s.activeWorkers) :
      PoolStep s { s with activeWorkers := s.activeWorkers - 1 }

inductive PoolRun : PoolState → PoolState → Prop
  | refl (s : PoolState) : PoolRun s s
  | step {s m t : PoolState} : PoolStep s m → PoolRun m t → PoolRun s t

private def PoolInv (s : PoolState) : Prop :=
  s.claims.Perm (List.range s.nextIdx) ∧ s.nextIdx ≤ s.totalN

private theorem pool_run_inv {s t : PoolState} (hrun : PoolRun s t) (hi : PoolInv s) :
    PoolInv t ∧ t.totalN = s.totalN := by
  induction hrun with
  | refl _ => exact ⟨hi, rfl⟩
  | @step cur _ _ hs _ ih =>
    cases hs with
    | claim hlt =>
      have hi' : PoolInv { cur with nextIdx := cur.nextIdx + 1, claims := cur.nextIdx :: cur.claims } := by
        refine ⟨?_, Nat.succ_le_of_lt hlt⟩
        change (cur.nextIdx :: cur.claims).Perm (List.range (cur.nextIdx + 1))
        rw [List.range_succ]
        exact (List.Perm.cons cur.nextIdx hi.1).trans (List.perm_append_singleton _ _).symm
      exact ih hi'
    | finish _ _ =>
      exact ih hi

/-- Atomic `CTL_NEXT_IDX` fetch-add claims are duplicate-free across any pool trace. -/
theorem drain_claims_nodup {s t : PoolState} (hrun : PoolRun s t)
    (hinit : PoolInv s) : t.claims.Nodup :=
  (pool_run_inv hrun hinit).1.1.nodup_iff.mpr List.nodup_range

/-- At barrier completion (`nextIdx = totalN`), the claimed indices are an exact permutation
of `List.range totalN`. -/
theorem barrier_perm_range {workers totalN : Nat} {t : PoolState}
    (hrun : PoolRun ⟨totalN, 0, workers, []⟩ t)
    (hdone : t.totalN ≤ t.nextIdx) :
    t.claims.Perm (List.range totalN) := by
  obtain ⟨⟨hperm, hle⟩, htot⟩ := pool_run_inv hrun ⟨List.Perm.refl [], Nat.zero_le _⟩
  dsimp only at htot
  have heq : t.nextIdx = totalN := by omega
  simpa [heq] using hperm

/-- For any valid pool run reaching completion with pointwise-independent iteration requests
(including the sequential fallback when `totalN < MIN_PARALLEL_ITERATIONS`), replaying the
claimed order reaches the exact same world state as running `List.range totalN` sequentially. -/
theorem schedule_equivalent {L : Type} (c : Code Nat L) (access : Nat → Op → Prop)
    {workers totalN : Nat} {t : PoolState} {s u : World Nat L}
    (hrun : PoolRun ⟨totalN, 0, workers, []⟩ t)
    (hdone : t.totalN ≤ t.nextIdx)
    (safe : ∀ i j, i ≠ j → ∀ x, access i x → ∀ y, access j y → Independent x y)
    (hexec : AccessRun c access t.claims s u) :
    AccessRun c access (List.range totalN) s u :=
  reschedule_access c safe (barrier_perm_range hrun hdone) hexec

end Wasm

namespace Native

private theorem append_loop_exact (fuel : Nat) (idx bound : UInt64)
    (seq : UInt64 × UInt64 × UInt64 × UInt64) (id : UInt64) (words : Array UInt64)
    (hbound : bound = 4) (hidx : idx.toNat ≤ 4) (hfuel : 3 * (4 - idx.toNat) + 2 ≤ fuel) :
    Vesper.«$block_append_record_1$fuel» (m := Option) fuel idx bound seq id words =
      some (id,
        let w0 := if idx.toNat ≤ 0 then words.push seq.1 else words
        let w1 := if idx.toNat ≤ 1 then w0.push seq.2.1 else w0
        let w2 := if idx.toNat ≤ 2 then w1.push seq.2.2.1 else w1
        let w3 := if idx.toNat ≤ 3 then w2.push seq.2.2.2 else w2
        w3) := by
  subst hbound
  by_cases hlt : idx < 4
  · have hltN : idx.toNat < 4 := UInt64.lt_iff_toNat_lt.mp hlt
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
    unfold Vesper.«$block_append_record_1$fuel»
    simp only [show decide (idx < 4) = true from decide_eq_true hlt, ↓reduceIte,
      Vesper.«$block_append_record_2$fuel», Vesper.«$block_append_record_4$fuel»
      ]
    have hnextN : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_lt (by dsimp [u64Modulus]; omega)
    have ih := append_loop_exact f (idx + 1) 4 seq id
      (words.push (if (idx == 0) then seq.1 else if (idx == 1) then seq.2.1
        else if (idx == 2) then seq.2.2.1 else seq.2.2.2))
      rfl (by omega) (by omega)
    rw [ih]
    congr 1
    rcases (show idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 by omega) with
      h | h | h | h
    · have hi : idx = 0 := u64_ext h
      subst hi; simp []
    · have hi : idx = 1 := u64_ext h
      subst hi; simp []
    · have hi : idx = 2 := u64_ext h
      subst hi; simp []
    · have hi : idx = 3 := u64_ext h
      subst hi; simp []
  · have heqN : idx.toNat = 4 := by
      have hge : 4 ≤ idx.toNat := by
        apply Nat.le_of_not_lt
        intro h
        exact hlt (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    unfold Vesper.«$block_append_record_1$fuel»
    simp only [show decide (idx < 4) = false from decide_eq_false hlt, Bool.false_eq_true,
      ↓reduceIte, Vesper.«$block_append_record_3$fuel», opt_pure]
    simp [heqN]
termination_by 4 - idx.toNat

/-- Helper pushing one 4-word SSA record onto `words`. -/
def pushRecord (words : Array UInt64) (op left right extra : UInt64) : Array UInt64 :=
  (((words.push op).push left).push right).push extra

/-- SSA identifier computed for the next record appended to `words`. -/
def nextRecordId (arguments : UInt64) (words : Array UInt64) : UInt64 :=
  arguments + (Nat.toUInt64 words.size - headerWords) / recordWords

private theorem nextRecordId_push (arguments : UInt64) (words : Array UInt64)
    (op left right extra : UInt64)
    (hmin : checkedWordMinWords ≤ words.size)
    (hfit : words.size + 4 < u64Modulus) :
    nextRecordId arguments (pushRecord words op left right extra) =
      nextRecordId arguments words + 1 := by
  unfold nextRecordId pushRecord headerWords recordWords
  have hsz : ((((words.push op).push left).push right).push extra).size = words.size + 4 := by
    simp [Array.size_push]
  rw [hsz]
  apply u64_ext
  have hw1 : (Nat.toUInt64 (words.size + 4) - 2).toNat = words.size + 2 := by
    rw [UInt64.toNat_sub, nat_toUInt64_toNat_lt hfit]
    change (2 ^ 64 - 2 + (words.size + 4)) % 2 ^ 64 = words.size + 2
    dsimp [u64Modulus] at hfit
    omega
  have hw0 : (Nat.toUInt64 words.size - 2).toNat = words.size - 2 := by
    rw [UInt64.toNat_sub, nat_toUInt64_toNat_lt (by omega)]
    change (2 ^ 64 - 2 + words.size) % 2 ^ 64 = words.size - 2
    dsimp [checkedWordMinWords] at hmin
    dsimp [u64Modulus] at hfit
    omega
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_div,
    hw1, hw0]
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h4, h1]
  have hdiv : (words.size + 2) / 4 = (words.size - 2) / 4 + 1 := by
    dsimp [checkedWordMinWords] at hmin; omega
  rw [hdiv]
  change (arguments.toNat + ((words.size - 2) / 4 + 1)) % 2 ^ 64 =
    ((arguments.toNat + (words.size - 2) / 4) % 2 ^ 64 + 1) % 2 ^ 64
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- `append_record$fuel` appends exactly `(op, left, right, extra)` and returns the computed id. -/
theorem append_record_exact (fuel : Nat) (words : Array UInt64)
    (arguments op left right extra : UInt64) (hfuel : appendFuelMin ≤ fuel) :
    Vesper.«append_record$fuel» (m := Option) fuel words arguments op left right extra =
      some (nextRecordId arguments words, pushRecord words op left right extra) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by dsimp [appendFuelMin] at hfuel; omega⟩
  unfold Vesper.«append_record$fuel» Vesper.«$block_append_record_0$fuel»
  have h := append_loop_exact f 0 4 (op, left, right, extra)
    (arguments + (Nat.toUInt64 words.size - 2) / 4) words rfl (by decide)
    (by dsimp [appendFuelMin] at hfuel; omega)
  simpa [nextRecordId, pushRecord, headerWords, recordWords] using h

/-- `Function::record` matches `append_record$fuel` on the projected `Function` state. -/
theorem record_matches_append (fuel : Nat) (m : Vesper.Function)
    (op lhs rhs extra : UInt64) (hfuel : appendFuelMin ≤ fuel) :
    let (id, m') := Vesper.«Function::record» m op lhs rhs extra
    Vesper.«append_record$fuel» (m := Option) fuel m.words m.gp_arguments op lhs rhs extra =
      some (id, m'.words) := by
  rw [append_record_exact fuel m.words m.gp_arguments op lhs rhs extra hfuel]
  unfold Vesper.«Function::record» Vesper.«$block_Function::record_0»
    Vesper.«Function::record_raw» Vesper.«$block_Function::record_raw_0» Vesper.add
    Vesper.«$block_add_0» nextRecordId pushRecord headerWords recordWords
  simp only [Id.run, pure]

/-- `init_fallback$fuel` emits `CONSTANT 0` followed by three `STORE_QWORD` records zeroing
all 24 bytes (`FIRST_WORD`, `SECOND_WORD`, `THIRD_WORD`) of the private fallback slot. -/
theorem init_fallback_exact (fuel : Nat) (words : Array UInt64) (arguments pointer : UInt64)
    (hfuel : initFallbackFuelMin ≤ fuel) :
    let zero := nextRecordId arguments words
    let w1 := pushRecord words opConstant 0 0 0
    let w2 := pushRecord w1 opStoreQword pointer zero firstWord
    let w3 := pushRecord w2 opStoreQword pointer zero secondWord
    let w4 := pushRecord w3 opStoreQword pointer zero thirdWord
    Vesper.«init_fallback$fuel» (m := Option) fuel words arguments pointer = some ((), w4) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by dsimp [initFallbackFuelMin] at hfuel; omega⟩
  have hf : appendFuelMin ≤ f := by dsimp [initFallbackFuelMin, appendFuelMin] at hfuel ⊢; omega
  unfold Vesper.«init_fallback$fuel» Vesper.«$block_init_fallback_0$fuel»
  dsimp only [Bind.bind, Option.bind]
  rw [append_record_exact f words arguments 0 0 0 0 hf]; dsimp only [Option.bind]
  rw [append_record_exact f (pushRecord words 0 0 0 0) arguments 27 pointer _ 0 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 27 pointer _ 8 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 27 pointer _ 16 hf]
  rfl

/-- `view_length$fuel` loads `SLICE_LENGTH` for `ByteView::Slice` and `STRING_LENGTH` otherwise. -/
theorem view_length_exact (fuel : Nat) (words : Array UInt64) (arguments view : UInt64) (kind : UInt8)
    (hfuel : viewLengthFuelMin ≤ fuel) :
    let offset := if kind == byteViewSlice then sliceLengthOffset else stringLengthOffset
    Vesper.«view_length$fuel» (m := Option) fuel words arguments view kind =
      some (nextRecordId arguments words, pushRecord words opLoad view offset qwordBits) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by dsimp only [viewLengthFuelMin] at hfuel; omega⟩
  have hf : appendFuelMin ≤ f := by dsimp only [viewLengthFuelMin, appendFuelMin] at hfuel ⊢; omega
  unfold Vesper.«view_length$fuel» Vesper.«$block_view_length_0$fuel»
  by_cases h : kind == byteViewSlice
  · simp only [h, ↓reduceIte, Vesper.«$block_view_length_1$fuel», Vesper.«$block_view_length_3$fuel»,
      Bind.bind, Option.bind, opt_pure]
    rw [append_record_exact f words arguments 23 view 16 64 hf]
  · have hfalse : (kind == byteViewSlice) = false := by
      cases hb : (kind == byteViewSlice)
      · rfl
      · exact False.elim (h hb)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte,
      Vesper.«$block_view_length_2$fuel», Vesper.«$block_view_length_3$fuel»,
      Bind.bind, Option.bind, opt_pure]
    rw [append_record_exact f words arguments 23 view 0 64 hf]

def readByteTail (arguments fallback base atIdx inRange zero : UInt64)
    (words : Array UInt64) : CheckedByte × Array UInt64 :=
  let data := nextRecordId arguments words
  let w1 := pushRecord words opLoad base sequenceDataOffset qwordBits
  let dataOk := nextRecordId arguments w1
  let w2 := pushRecord w1 opCompare data zero cmpNotEqual
  let present := nextRecordId arguments w2
  let w3 := pushRecord w2 opAnd dataOk inRange qwordBits
  let actual := nextRecordId arguments w3
  let w4 := pushRecord w3 opAdd data atIdx qwordBits
  let safe := nextRecordId arguments w4
  let w5 := pushRecord w4 opSelect present actual fallback
  let byte := nextRecordId arguments w5
  let w6 := pushRecord w5 opLoad safe 0 byteBits
  (⟨present, byte⟩, w6)

private theorem read_byte_tail_exact (fuel : Nat) (zero arguments fallback base atIdx inRange : UInt64)
    (words : Array UInt64) (hfuel : appendFuelMin + 1 ≤ fuel) :
    Vesper.«$block_read_byte_3$fuel» (m := Option) fuel zero arguments fallback words
        (base, atIdx, inRange) =
      some (readByteTail arguments fallback base atIdx inRange zero words) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hf : appendFuelMin ≤ f := by omega
  unfold Vesper.«$block_read_byte_3$fuel»
  dsimp only [Bind.bind, Option.bind]
  rw [append_record_exact f words arguments 23 base 16 64 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 12 _ zero 1 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 4 _ inRange 64 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 1 _ atIdx 64 hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 14 _ _ fallback hf]; dsimp only [Option.bind]
  rw [append_record_exact f _ arguments 23 _ 0 8 hf]
  rfl

/-- Exact SSA record sequence emitted by `read_byte$fuel` for `ByteView::Text`. -/
theorem read_byte_text_exact (fuel : Nat) (words : Array UInt64)
    (arguments view index fallback : UInt64) (hfuel : readByteFuelMin ≤ fuel) :
    let len := nextRecordId arguments words
    let w1 := pushRecord words opLoad view stringLengthOffset qwordBits
    let inside := nextRecordId arguments w1
    let w2 := pushRecord w1 opCompare index len cmpUnsignedLess
    let zero := nextRecordId arguments w2
    let w3 := pushRecord w2 opConstant 0 0 0
    Vesper.«read_byte$fuel» (m := Option) fuel words arguments view index fallback byteViewText =
      some (readByteTail arguments fallback view index inside zero w3) := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 3 := ⟨fuel - 3, by dsimp only [readByteFuelMin] at hfuel; omega⟩
  have hv : viewLengthFuelMin ≤ g + 1 := by dsimp only [readByteFuelMin, viewLengthFuelMin] at hfuel ⊢; omega
  have ha : appendFuelMin ≤ g + 1 := by dsimp only [readByteFuelMin, appendFuelMin] at hfuel ⊢; omega
  have hgt : appendFuelMin + 1 ≤ g := by dsimp only [readByteFuelMin, appendFuelMin] at hfuel ⊢; omega
  unfold Vesper.«read_byte$fuel» Vesper.«$block_read_byte_0$fuel»
  dsimp only [Bind.bind, Option.bind]
  rw [view_length_exact (g + 1) words arguments view byteViewText hv]; dsimp only [Option.bind]
  rw [append_record_exact (g + 1) _ arguments 12 index _ 6 ha]; dsimp only [Option.bind]
  rw [append_record_exact (g + 1) _ arguments 0 0 0 0 ha]; dsimp only [Option.bind]
  simp only [byteViewText, show ((0 : UInt8) == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, Vesper.«$block_read_byte_2$fuel»]
  rw [read_byte_tail_exact g _ arguments fallback view index _ _ hgt]

/-- Result of the slice-header validation prefix emitted by `read_byte$fuel` for `ByteView::Slice`. -/
def readByteSlicePrefix (arguments view index fallback inside zero : UInt64)
    (words : Array UInt64) : (UInt64 × UInt64 × UInt64) × Array UInt64 :=
  let base := nextRecordId arguments words
  let w1 := pushRecord words opLoad view sliceBaseOffset qwordBits
  let start := nextRecordId arguments w1
  let w2 := pushRecord w1 opLoad view sliceStartOffset qwordBits
  let nonnull := nextRecordId arguments w2
  let w3 := pushRecord w2 opCompare base zero cmpNotEqual
  let liveBase := nextRecordId arguments w3
  let w4 := pushRecord w3 opAnd inside nonnull qwordBits
  let header := nextRecordId arguments w4
  let w5 := pushRecord w4 opSelect liveBase base fallback
  let baseLen := nextRecordId arguments w5
  let w6 := pushRecord w5 opLoad header sequenceLengthOffset qwordBits
  let startOk := nextRecordId arguments w6
  let w7 := pushRecord w6 opCompare start baseLen cmpUnsignedLessEqual
  let remaining := nextRecordId arguments w7
  let w8 := pushRecord w7 opSub baseLen start qwordBits
  let indexOk := nextRecordId arguments w8
  let w9 := pushRecord w8 opCompare index remaining cmpUnsignedLess
  let inRange := nextRecordId arguments w9
  let w10 := pushRecord w9 opAnd startOk indexOk qwordBits
  let valid := nextRecordId arguments w10
  let w11 := pushRecord w10 opAnd liveBase inRange qwordBits
  let atIdx := nextRecordId arguments w11
  let w12 := pushRecord w11 opAdd start index qwordBits
  ((header, atIdx, valid), w12)

/-- Exact SSA record sequence emitted by `read_byte$fuel` for `ByteView::Slice`. -/
theorem read_byte_slice_exact (fuel : Nat) (words : Array UInt64)
    (arguments view index fallback : UInt64) (hfuel : readByteFuelMin ≤ fuel) :
    let len := nextRecordId arguments words
    let w1 := pushRecord words opLoad view sliceLengthOffset qwordBits
    let inside := nextRecordId arguments w1
    let w2 := pushRecord w1 opCompare index len cmpUnsignedLess
    let zero := nextRecordId arguments w2
    let w3 := pushRecord w2 opConstant 0 0 0
    let ((base, atIdx, valid), w4) := readByteSlicePrefix arguments view index fallback inside zero w3
    Vesper.«read_byte$fuel» (m := Option) fuel words arguments view index fallback byteViewSlice =
      some (readByteTail arguments fallback base atIdx valid zero w4) := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 3 := ⟨fuel - 3, by dsimp only [readByteFuelMin] at hfuel; omega⟩
  have hv : viewLengthFuelMin ≤ g + 1 := by dsimp only [readByteFuelMin, viewLengthFuelMin] at hfuel ⊢; omega
  have ha : appendFuelMin ≤ g + 1 := by dsimp only [readByteFuelMin, appendFuelMin] at hfuel ⊢; omega
  have hg : appendFuelMin ≤ g := by dsimp only [readByteFuelMin, appendFuelMin] at hfuel ⊢; omega
  have hgt : appendFuelMin + 1 ≤ g := by dsimp only [readByteFuelMin, appendFuelMin] at hfuel ⊢; omega
  unfold Vesper.«read_byte$fuel» Vesper.«$block_read_byte_0$fuel»
  simp only [Bind.bind]
  rw [view_length_exact (g + 1) words arguments view byteViewSlice hv]
  dsimp only [Option.bind]
  rw [append_record_exact (g + 1) _ arguments 12 index _ 6 ha]
  dsimp only [Option.bind]
  rw [append_record_exact (g + 1) _ arguments 0 0 0 0 ha]
  dsimp only [Option.bind]
  rw [show (byteViewSlice == (1 : UInt8)) = true by decide]
  simp only [↓reduceIte, Vesper.«$block_read_byte_1$fuel», Bind.bind]
  rw [append_record_exact g _ arguments 23 view 0 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 23 view 8 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 12 _ _ 1 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 4 _ _ 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 14 _ _ fallback hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 23 _ 0 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 12 _ _ 9 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 2 _ _ 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 12 index _ 6 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 4 _ _ 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 4 _ _ 64 hg]; dsimp only [Option.bind]
  rw [append_record_exact g _ arguments 1 _ index 64 hg]; dsimp only [Option.bind]
  rw [read_byte_tail_exact g _ arguments fallback _ _ _ _ hgt]
  rfl

/-- Semantics of the guarded byte read emitted by `read_byte`: when `present = true`, the byte
load lies inside the backing slice (`InSlice`); when `present = false`, the `SELECT` redirects the
load to the zeroed private fallback slot and yields byte `0`. -/
theorem read_byte_witness (data len index fallback : BitVec 64)
    (mem : Nat → UInt8)
    (hfb : mem fallback.toNat = 0) :
    let present : Bool := data != 0 && decide (index.toNat < len.toNat)
    let safe : BitVec 64 := if present then data + index else fallback
    let byte : UInt8 := mem safe.toNat
    (present = true → InSlice data 1 0 len.toNat (.load safe.toNat)) ∧
    (present = false → safe = fallback ∧ byte = 0) := by
  intro present safe byte
  constructor
  · intro hp
    have hpt : present = true := hp
    simp only [present, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
    refine ⟨index, 0, Nat.zero_le _, hp.2, by decide, ?_⟩
    simp only [safe, hpt, ↓reduceIte, Op.address]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [ScopedMemory.address, BitVec.toNat_add]
  · intro hf
    simp only [safe, hf, Bool.false_eq_true, ↓reduceIte, byte, hfb, and_self]

/-- `checked_word` emits the bounds-checked 64-bit load sequence; for an in-bounds index on a
non-wrapping backing buffer every byte of the 8-byte access satisfies `InSlice`, and out of bounds
the guarded load targets `headerAddr` and selects `0`. -/
theorem checked_word_witness (m : Vesper.Function) (headerReg indexReg : UInt64)
    (data : BitVec 64) (len index : Nat) (headerAddr : Nat)
    (mem : Nat → UInt8) (byteOff : BitVec 64)
    (hmin : checkedWordMinWords ≤ m.words.size)
    (hwfit : m.words.size + checkedWordHeadroom < u64Modulus)
    (hfits : data.toNat + len * wordBytes.toNat ≤ 2 ^ 64)
    (hbo : byteOff.toNat < wordBytes.toNat) :
    let baseId := nextRecordId m.gp_arguments m.words
    let w1 := pushRecord m.words opLoad headerReg sequenceLengthOffset qwordBits
    let w2 := pushRecord w1 opCompare indexReg baseId cmpUnsignedLess
    let w3 := pushRecord w2 opLoad headerReg sequenceDataOffset qwordBits
    let w4 := pushRecord w3 opConstant wordBytes 0 0
    let w5 := pushRecord w4 opMul indexReg (baseId + 3) qwordBits
    let w6 := pushRecord w5 opAdd (baseId + 2) (baseId + 4) qwordBits
    let w7 := pushRecord w6 opSelect (baseId + 1) (baseId + 5) headerReg
    let w8 := pushRecord w7 opLoad (baseId + 6) 0 qwordBits
    let w9 := pushRecord w8 opConstant 0 0 0
    let w10 := pushRecord w9 opSelect (baseId + 1) (baseId + 7) (baseId + 8)
    let ((presentReg, resultReg), m') := Vesper.checked_word headerReg indexReg m
    (m'.words = w10 ∧ presentReg = baseId + 1 ∧ resultReg = baseId + 9) ∧
    (index < len →
      InSlice data (BitVec.ofNat 64 wordBytes.toNat) 0 len
        (.load (ScopedMemory.address data (BitVec.ofNat 64 wordBytes.toNat)
          (BitVec.ofNat 64 index) byteOff).toNat)) ∧
    ((if index < len then (data + BitVec.ofNat 64 (index * wordBytes.toNat)).toNat else headerAddr) =
      headerAddr ∨ index < len) ∧
    ((if index < len then mem (data.toNat + index * wordBytes.toNat) else 0) = 0 ∨ index < len) := by
  have hrec (f : Vesper.Function) (op lhs rhs extra : UInt64) :
      Vesper.«Function::record» f op lhs rhs extra =
        (nextRecordId f.gp_arguments f.words,
         { f with words := pushRecord f.words op lhs rhs extra }) := by
    unfold Vesper.«Function::record» Vesper.«$block_Function::record_0»
      Vesper.«Function::record_raw» Vesper.«$block_Function::record_raw_0»
      Vesper.add Vesper.«$block_add_0» nextRecordId pushRecord headerWords recordWords
    simp only [Id.run, pure]
  have hpush_sz (w : Array UInt64) (a b c d : UInt64) :
      (pushRecord w a b c d).size = w.size + 4 := by
    simp [pushRecord, Array.size_push]
  have hminN : 2 ≤ m.words.size := hmin
  have hwfitN : m.words.size + 40 < 18446744073709551616 := hwfit
  have hcw :
      Vesper.checked_word headerReg indexReg m =
        let baseId := nextRecordId m.gp_arguments m.words
        let w1 := pushRecord m.words opLoad headerReg sequenceLengthOffset qwordBits
        let w2 := pushRecord w1 opCompare indexReg baseId cmpUnsignedLess
        let w3 := pushRecord w2 opLoad headerReg sequenceDataOffset qwordBits
        let w4 := pushRecord w3 opConstant wordBytes 0 0
        let w5 := pushRecord w4 opMul indexReg (baseId + 3) qwordBits
        let w6 := pushRecord w5 opAdd (baseId + 2) (baseId + 4) qwordBits
        let w7 := pushRecord w6 opSelect (baseId + 1) (baseId + 5) headerReg
        let w8 := pushRecord w7 opLoad (baseId + 6) 0 qwordBits
        let w9 := pushRecord w8 opConstant 0 0 0
        let w10 := pushRecord w9 opSelect (baseId + 1) (baseId + 7) (baseId + 8)
        ((baseId + 1, baseId + 9), { m with words := w10 }) := by
    unfold Vesper.checked_word Vesper.«$block_checked_word_0» Vesper.hosted_element_address
      Vesper.«$block_hosted_element_address_0»
    simp only [Id.run, pure, hrec]
    let baseId := nextRecordId m.gp_arguments m.words
    let w1 := pushRecord m.words opLoad headerReg sequenceLengthOffset qwordBits
    let w2 := pushRecord w1 opCompare indexReg baseId cmpUnsignedLess
    let w3 := pushRecord w2 opLoad headerReg sequenceDataOffset qwordBits
    let w4 := pushRecord w3 opConstant wordBytes 0 0
    let w5 := pushRecord w4 opMul indexReg (baseId + 3) qwordBits
    let w6 := pushRecord w5 opAdd (baseId + 2) (baseId + 4) qwordBits
    let w7 := pushRecord w6 opSelect (baseId + 1) (baseId + 5) headerReg
    let w8 := pushRecord w7 opLoad (baseId + 6) 0 qwordBits
    have h1 := nextRecordId_push m.gp_arguments m.words opLoad headerReg sequenceLengthOffset qwordBits
      hminN (by change m.words.size + 4 < 18446744073709551616; omega)
    have h2 := nextRecordId_push m.gp_arguments w1 opCompare indexReg baseId cmpUnsignedLess
      (by change 2 ≤ w1.size; simp only [w1, hpush_sz]; omega)
      (by change w1.size + 4 < 18446744073709551616; simp only [w1, hpush_sz]; omega)
    have h3 := nextRecordId_push m.gp_arguments w2 opLoad headerReg sequenceDataOffset qwordBits
      (by change 2 ≤ w2.size; simp only [w2, w1, hpush_sz]; omega)
      (by change w2.size + 4 < 18446744073709551616; simp only [w2, w1, hpush_sz]; omega)
    have h4 := nextRecordId_push m.gp_arguments w3 opConstant wordBytes 0 0
      (by change 2 ≤ w3.size; simp only [w3, w2, w1, hpush_sz]; omega)
      (by change w3.size + 4 < 18446744073709551616; simp only [w3, w2, w1, hpush_sz]; omega)
    have h5 := nextRecordId_push m.gp_arguments w4 opMul indexReg (baseId + 3) qwordBits
      (by change 2 ≤ w4.size; simp only [w4, w3, w2, w1, hpush_sz]; omega)
      (by change w4.size + 4 < 18446744073709551616; simp only [w4, w3, w2, w1, hpush_sz]; omega)
    have h6 := nextRecordId_push m.gp_arguments w5 opAdd (baseId + 2) (baseId + 4) qwordBits
      (by change 2 ≤ w5.size; simp only [w5, w4, w3, w2, w1, hpush_sz]; omega)
      (by change w5.size + 4 < 18446744073709551616; simp only [w5, w4, w3, w2, w1, hpush_sz]; omega)
    have h7 := nextRecordId_push m.gp_arguments w6 opSelect (baseId + 1) (baseId + 5) headerReg
      (by change 2 ≤ w6.size; simp only [w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
      (by change w6.size + 4 < 18446744073709551616; simp only [w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
    have h8 := nextRecordId_push m.gp_arguments w7 opLoad (baseId + 6) 0 qwordBits
      (by change 2 ≤ w7.size; simp only [w7, w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
      (by change w7.size + 4 < 18446744073709551616; simp only [w7, w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
    have h9 := nextRecordId_push m.gp_arguments w8 opConstant 0 0 0
      (by change 2 ≤ w8.size; simp only [w8, w7, w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
      (by change w8.size + 4 < 18446744073709551616; simp only [w8, w7, w6, w5, w4, w3, w2, w1, hpush_sz]; omega)
    have ha (x : UInt64) (a b : Nat) (haLt : a < u64Modulus) (hbLt : b < u64Modulus)
        (h : a + b < u64Modulus) :
        (x + Nat.toUInt64 a) + Nat.toUInt64 b = x + Nat.toUInt64 (a + b) := by
      apply u64_ext
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        nat_toUInt64_toNat_lt haLt, nat_toUInt64_toNat_lt hbLt, nat_toUInt64_toNat_lt h]
      change ((x.toNat + a) % u64Modulus + b) % u64Modulus = (x.toNat + (a + b)) % u64Modulus
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have h12 : ∀ x : UInt64, x + 1 + 1 = x + 2 := fun x => ha x 1 1 (by decide) (by decide) (by decide)
    have h23 : ∀ x : UInt64, x + 2 + 1 = x + 3 := fun x => ha x 2 1 (by decide) (by decide) (by decide)
    have h34 : ∀ x : UInt64, x + 3 + 1 = x + 4 := fun x => ha x 3 1 (by decide) (by decide) (by decide)
    have h45 : ∀ x : UInt64, x + 4 + 1 = x + 5 := fun x => ha x 4 1 (by decide) (by decide) (by decide)
    have h56 : ∀ x : UInt64, x + 5 + 1 = x + 6 := fun x => ha x 5 1 (by decide) (by decide) (by decide)
    have h67 : ∀ x : UInt64, x + 6 + 1 = x + 7 := fun x => ha x 6 1 (by decide) (by decide) (by decide)
    have h78 : ∀ x : UInt64, x + 7 + 1 = x + 8 := fun x => ha x 7 1 (by decide) (by decide) (by decide)
    have h89 : ∀ x : UInt64, x + 8 + 1 = x + 9 := fun x => ha x 8 1 (by decide) (by decide) (by decide)
    change _ = ((baseId + 1, baseId + 9), { m with words := pushRecord (pushRecord w8 opConstant 0 0 0) opSelect (baseId + 1) (baseId + 7) (baseId + 8) })
    simp only [h1, w1, h12, h2, w2, h23, h3, w3, h34, h4, w4, h45, h5, w5, h56, h6, w6, h67, h7, w7, h78, h8, w8, h89, h9, baseId]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨congrArg (fun r => r.2.words) hcw, congrArg (fun r => r.1.1) hcw, congrArg (fun r => r.1.2) hcw⟩
  · intro hlt
    refine ⟨BitVec.ofNat 64 index, byteOff, Nat.zero_le _, ?_, hbo, rfl⟩
    have hmul : (index + 1) * wordBytes.toNat ≤ len * wordBytes.toNat :=
      Nat.mul_le_mul_right wordBytes.toNat (Nat.succ_le_of_lt hlt)
    have hw8 : wordBytes.toNat = 8 := by decide
    rw [hw8] at hfits hmul
    have hidx_lt : index < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt]
    exact hlt
  · by_cases h : index < len
    · exact Or.inr h
    · exact Or.inl (ite_eq_right h)
  · by_cases h : index < len
    · exact Or.inr h
    · exact Or.inl (ite_eq_right h)

/-- Logical memory interval represented by a `CallLoan` against an owner base table. -/
def loanOf (ownerBase : UInt32 → Nat × Nat) (a : Vesper.CallLoan) : Loan :=
  match a.range with
  | some r => ⟨(ownerBase a.owner).1 + r.start.toNat, (ownerBase a.owner).1 + r.end.toNat, a.writable⟩
  | none => ⟨(ownerBase a.owner).1, (ownerBase a.owner).2, a.writable⟩

/-- `Vesper.separate` implies `ScopedMemory.Independent` for every pair of accesses permitted by
the loans represented by `a` and `b` (empty static ranges permit no accesses). -/
theorem separate_sound (ownerBase : UInt32 → Nat × Nat)
    (howners : ∀ x y, x ≠ y → (ownerBase x).2 ≤ (ownerBase y).1 ∨ (ownerBase y).2 ≤ (ownerBase x).1)
    (hfit : ∀ x (r : Vesper.StaticRange), r.start.toNat ≤ r.end.toNat →
      (ownerBase x).1 + r.end.toNat ≤ (ownerBase x).2)
    (a b : Vesper.CallLoan)
    (hsa : ∀ r, a.range = some r → r.start.toNat ≤ r.end.toNat)
    (hsb : ∀ r, b.range = some r → r.start.toNat ≤ r.end.toNat)
    (hok : Vesper.separate a b = true)
    {x y : Op} (hx : Allows (loanOf ownerBase a) x) (hy : Allows (loanOf ownerBase b) y) :
    Independent x y := by
  unfold Vesper.separate Vesper.«$block_separate_0» at hok
  simp only [Id.run, pure] at hok
  by_cases ho : a.owner != b.owner
  · have hne : a.owner ≠ b.owner := bne_iff_ne.mp ho
    have hdisj := howners a.owner b.owner hne
    have hbound (c : Vesper.CallLoan) (hc : ∀ r, c.range = some r → r.start.toNat ≤ r.end.toNat) :
        (ownerBase c.owner).1 ≤ (loanOf ownerBase c).start ∧
        (loanOf ownerBase c).stop ≤ (ownerBase c.owner).2 := by
      unfold loanOf
      cases hr : c.range with
      | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some r => exact ⟨Nat.le_add_right _ _, hfit c.owner r (hc r hr)⟩
    have ba := hbound a hsa
    have bb := hbound b hsb
    apply separate_bytes _ hx hy
    rcases hdisj with h | h
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  · have heq : a.owner = b.owner := by
      cases h : (a.owner == b.owner)
      · exact False.elim (ho (by simp [bne, h]))
      · exact beq_iff_eq.mp h
    have hof : (a.owner != b.owner) = false := by simp [ho]
    rw [hof] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_separate_2»] at hok
    by_cases hro : !a.writable && !b.writable
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hro
      exact separate_bytes
        (.inr (.inr ⟨by unfold loanOf; cases a.range <;> exact hro.1,
                     by unfold loanOf; cases b.range <;> exact hro.2⟩)) hx hy
    · cases ha : a.range with
      | none =>
        cases hwa : a.writable <;> cases hwb : b.writable
        · exact False.elim (hro (by simp [hwa, hwb]))
        · simp [hwa, hwb, ha, Vesper.«$block_separate_4», Vesper.«$block_separate_6»,
            Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
            Vesper.«$block_separate_9», Vesper.«$block_separate_13»,
            Vesper.«$block_separate_11»] at hok
        · simp [hwa, ha, Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
            Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
            Vesper.«$block_separate_9», Vesper.«$block_separate_13»,
            Vesper.«$block_separate_11»] at hok
        · simp [hwa, ha, Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
            Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
            Vesper.«$block_separate_9», Vesper.«$block_separate_13»,
            Vesper.«$block_separate_11»] at hok
      | some ar =>
        cases hb : b.range with
        | none =>
          cases hwa : a.writable <;> cases hwb : b.writable
          · exact False.elim (hro (by simp [hwa, hwb]))
          · simp [hwa, hwb, ha, hb, Vesper.«$block_separate_4», Vesper.«$block_separate_6»,
              Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
              Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
              Vesper.«$block_separate_16», Vesper.«$block_separate_14»,
              Vesper.«$block_separate_11»] at hok
          · simp [hwa, ha, hb, Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
              Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
              Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
              Vesper.«$block_separate_16», Vesper.«$block_separate_14»,
              Vesper.«$block_separate_11»] at hok
          · simp [hwa, ha, hb, Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
              Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
              Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
              Vesper.«$block_separate_16», Vesper.«$block_separate_14»,
              Vesper.«$block_separate_11»] at hok
        | some br =>
          simp only [Allows, loanOf, ha, hb, heq] at hx hy
          by_cases h1 : ar.start = ar.end
          · have h1n := congrArg UInt64.toNat h1; omega
          · by_cases h2 : br.start = br.end
            · have h2n := congrArg UInt64.toNat h2; omega
            · have h1f : (ar.start == ar.end) = false := beq_eq_false_iff_ne.mpr h1
              have h2f : (br.start == br.end) = false := beq_eq_false_iff_ne.mpr h2
              by_cases h3 : ar.end ≤ br.start
              · have := UInt64.le_iff_toNat_le.mp h3; exact Or.inl (by omega)
              · by_cases h4 : br.end ≤ ar.start
                · have := UInt64.le_iff_toNat_le.mp h4; exact Or.inl (by omega)
                · cases hwa : a.writable <;> cases hwb : b.writable
                  · exact False.elim (hro (by simp [hwa, hwb]))
                  · simp [hwa, hwb, ha, hb, h1f, h2f, h3, h4,
                      Vesper.«$block_separate_4», Vesper.«$block_separate_6»,
                      Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
                      Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
                      Vesper.«$block_separate_15», Vesper.«$block_separate_18»,
                      Vesper.«$block_separate_19», Vesper.«$block_separate_21»,
                      Vesper.«$block_separate_22», Vesper.«$block_separate_24»,
                      Vesper.«$block_separate_25»] at hok
                  · simp [hwa, ha, hb, h1f, h2f, h3, h4,
                      Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
                      Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
                      Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
                      Vesper.«$block_separate_15», Vesper.«$block_separate_18»,
                      Vesper.«$block_separate_19», Vesper.«$block_separate_21»,
                      Vesper.«$block_separate_22», Vesper.«$block_separate_24»,
                      Vesper.«$block_separate_25»] at hok
                  · simp [hwa, ha, hb, h1f, h2f, h3, h4,
                      Vesper.«$block_separate_5», Vesper.«$block_separate_6»,
                      Vesper.«$block_separate_3», Vesper.«$block_separate_8»,
                      Vesper.«$block_separate_9», Vesper.«$block_separate_12»,
                      Vesper.«$block_separate_15», Vesper.«$block_separate_18»,
                      Vesper.«$block_separate_19», Vesper.«$block_separate_21»,
                      Vesper.«$block_separate_22», Vesper.«$block_separate_24»,
                      Vesper.«$block_separate_25»] at hok

/-- `worker_role` and `worker_parameter_type` assign `job_type` exclusively to the schedule
and callback parameters of a bound worker sequence. -/
theorem worker_roles (binding : Option Vesper.WorkerBinding) (name : UInt32) :
    (∀ bound, binding = some bound →
      (bound.owner = name → Vesper.worker_role binding name = roleOwner ∧
        Vesper.worker_parameter_type binding name = none) ∧
      (bound.owner ≠ name → bound.plan.schedule_name = name →
        Vesper.worker_role binding name = roleSchedule ∧
        Vesper.worker_parameter_type binding name = some bound.plan.job_type) ∧
      (bound.owner ≠ name → bound.plan.schedule_name ≠ name → bound.plan.worker_name = name →
        Vesper.worker_role binding name = roleCallback ∧
        Vesper.worker_parameter_type binding name = some bound.plan.job_type) ∧
      (bound.owner ≠ name → bound.plan.schedule_name ≠ name → bound.plan.worker_name ≠ name →
        Vesper.worker_role binding name = roleNone ∧
        Vesper.worker_parameter_type binding name = none)) ∧
    (binding = none → Vesper.worker_role binding name = roleNone ∧
      Vesper.worker_parameter_type binding name = none) := by
  constructor
  · intro bound hbind
    subst hbind
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1
      simp [Vesper.worker_role, Vesper.«$block_worker_role_0», Vesper.«$block_worker_role_2»,
        Vesper.«$block_worker_role_4», Vesper.worker_parameter_type,
        Vesper.«$block_worker_parameter_type_0», Vesper.«$block_worker_parameter_type_2»,
        Vesper.«$block_worker_parameter_type_3», Vesper.«$block_worker_parameter_type_5»,
        Vesper.«$block_worker_parameter_type_6», roleOwner, h1]
    · intro h1 h2
      simp [Vesper.worker_role, Vesper.«$block_worker_role_0», Vesper.«$block_worker_role_2»,
        Vesper.«$block_worker_role_5», Vesper.«$block_worker_role_6»,
        Vesper.«$block_worker_role_8», Vesper.worker_parameter_type,
        Vesper.«$block_worker_parameter_type_0», Vesper.«$block_worker_parameter_type_2»,
        Vesper.«$block_worker_parameter_type_3», Vesper.«$block_worker_parameter_type_4»,
        Vesper.«$block_worker_parameter_type_8», roleSchedule, h1, h2]
    · intro h1 h2 h3
      simp [Vesper.worker_role, Vesper.«$block_worker_role_0», Vesper.«$block_worker_role_2»,
        Vesper.«$block_worker_role_5», Vesper.«$block_worker_role_6»,
        Vesper.«$block_worker_role_9», Vesper.«$block_worker_role_10»,
        Vesper.«$block_worker_role_12», Vesper.worker_parameter_type,
        Vesper.«$block_worker_parameter_type_0», Vesper.«$block_worker_parameter_type_1»,
        Vesper.«$block_worker_parameter_type_3», Vesper.«$block_worker_parameter_type_4»,
        Vesper.«$block_worker_parameter_type_8», roleCallback, h1, h2, h3]
    · intro h1 h2 h3
      simp [Vesper.worker_role, Vesper.«$block_worker_role_0», Vesper.«$block_worker_role_2»,
        Vesper.«$block_worker_role_5», Vesper.«$block_worker_role_6»,
        Vesper.«$block_worker_role_9», Vesper.«$block_worker_role_10»,
        Vesper.«$block_worker_role_13», Vesper.«$block_worker_role_14»,
        Vesper.«$block_worker_role_1», Vesper.worker_parameter_type,
        Vesper.«$block_worker_parameter_type_0», Vesper.«$block_worker_parameter_type_2»,
        Vesper.«$block_worker_parameter_type_3», Vesper.«$block_worker_parameter_type_5»,
        Vesper.«$block_worker_parameter_type_6», roleNone, h1, h2, h3]
  · intro hnone
    subst hnone
    simp [Vesper.worker_role, Vesper.«$block_worker_role_0», Vesper.«$block_worker_role_3»,
      Vesper.«$block_worker_role_1», Vesper.worker_parameter_type,
      Vesper.«$block_worker_parameter_type_0», Vesper.«$block_worker_parameter_type_2»,
      Vesper.«$block_worker_parameter_type_3», Vesper.«$block_worker_parameter_type_5»,
      Vesper.«$block_worker_parameter_type_6», roleNone]

/-- Specification for even-index `(id, member)` lookup in `values`, matching `has_value`. -/
def PairPresent (values : Array UInt64) (start : Nat) (id member : UInt64) : Prop :=
  ∃ k : Nat, start + 2 * k < values.size ∧
    values[start + 2 * k]? = some id ∧
    (member = noValueSentinel ∨ values[start + 2 * k + 1]? = some member)

private theorem has_value_loop_iff (fuel : Nat) (values : Array UInt64)
    (i id member : UInt64)
    (hsz : values.size + 1 < UInt64.size)
    (hfuel : hasValueStepFuel * ((values.size - i.toNat + 1) / 2) + 4 ≤ fuel) :
    ∃ r : Bool,
      Vesper.«$block_has_value_1$fuel» (m := Option) fuel i id member values = some r ∧
      (r = true ↔ PairPresent values i.toNat id member) := by
  have hszN : values.size + 1 < u64Modulus := hsz
  by_cases hlt : i.toNat < values.size
  · have hltU : i < Nat.toUInt64 values.size := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat_lt (by omega)]
      exact hlt
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 9 := by
      refine ⟨fuel - 9, ?_⟩
      dsimp only [hasValueStepFuel] at hfuel; omega
    have hinc1 : (Vesper.inc i).toNat = i.toNat + 1 := by
      unfold Vesper.inc Vesper.«$block_inc_0»
      simp only [Id.run, pure]
      rw [UInt64.toNat_add]
      change (i.toNat + 1) % u64Modulus = i.toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hinc2 : (Vesper.inc (Vesper.inc i)).toNat = i.toNat + 2 := by
      unfold Vesper.inc Vesper.«$block_inc_0» at hinc1 ⊢
      simp only [Id.run, pure] at hinc1 ⊢
      rw [UInt64.toNat_add, hinc1]
      change (i.toNat + 1 + 1) % u64Modulus = i.toNat + 2
      exact Nat.mod_eq_of_lt (by omega)
    unfold Vesper.«$block_has_value_1$fuel»
    simp only [show decide (i < Nat.toUInt64 values.size) = true from decide_eq_true hltU,
      ↓reduceIte, Vesper.«$block_has_value_3$fuel», ]
    by_cases hid : values[i.toNat]? = some id
    · rw [show (values[i.toNat]? == some id) = true from beq_iff_eq.mpr hid]
      simp only [↓reduceIte, Vesper.«$block_has_value_6$fuel», ]
      by_cases hm : member = noValueSentinel
      · have htrue : PairPresent values i.toNat id member := ⟨0, by omega, by simpa using hid, Or.inl hm⟩
        rw [show (member == noValueSentinel) = true from beq_iff_eq.mpr hm]
        refine ⟨true, ?_, by simp [htrue]⟩
        simp [Vesper.«$block_has_value_9$fuel», Vesper.«$block_has_value_11$fuel»,
          Vesper.«$block_has_value_8$fuel», Vesper.«$block_has_value_12$fuel»]
      · have hm_f : (member == noValueSentinel) = false := beq_eq_false_iff_ne.mpr hm
        rw [hm_f]
        simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_has_value_10$fuel»,
          Vesper.«$block_has_value_11$fuel», Vesper.«$block_has_value_8$fuel», hinc1]
        by_cases hmv : values[i.toNat + 1]? = some member
        · have htrue : PairPresent values i.toNat id member :=
            ⟨0, by omega, by simpa using hid, Or.inr (by simpa using hmv)⟩
          rw [show (values[i.toNat + 1]? == some member) = true from beq_iff_eq.mpr hmv]
          refine ⟨true, ?_, by simp [htrue]⟩
          simp [Vesper.«$block_has_value_12$fuel»]
        · have hmv_f : (values[i.toNat + 1]? == some member) = false := beq_eq_false_iff_ne.mpr hmv
          rw [hmv_f]
          simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_has_value_13$fuel»,
            Vesper.«$block_has_value_14$fuel», Vesper.«$block_has_value_5$fuel»
            ]
          have hfuel_rec : hasValueStepFuel * ((values.size - (Vesper.inc (Vesper.inc i)).toNat + 1) / 2) + 4 ≤ f := by
            rw [hinc2]; dsimp only [hasValueStepFuel] at hfuel ⊢; omega
          obtain ⟨r, hr, hiff⟩ := has_value_loop_iff f values (Vesper.inc (Vesper.inc i))
            id member hsz hfuel_rec
          refine ⟨r, hr, ?_⟩
          rw [hiff, hinc2]
          constructor
          · rintro ⟨k, hk1, hk2, hk3⟩
            exact ⟨k + 1, by omega,
              by simpa [show i.toNat + 2 + 2 * k = i.toNat + 2 * (k + 1) by omega] using hk2,
              by simpa [show i.toNat + 2 + 2 * k + 1 = i.toNat + 2 * (k + 1) + 1 by omega] using hk3⟩
          · rintro ⟨k, hk1, hk2, hk3⟩
            cases k with
            | zero => simp at hk3; exact False.elim (hk3.elim hm hmv)
            | succ k =>
              exact ⟨k, by omega,
                by simpa [show i.toNat + 2 * (k + 1) = i.toNat + 2 + 2 * k by omega] using hk2,
                by simpa [show i.toNat + 2 * (k + 1) + 1 = i.toNat + 2 + 2 * k + 1 by omega] using hk3⟩
    · have hid_f : (values[i.toNat]? == some id) = false := beq_eq_false_iff_ne.mpr hid
      rw [hid_f]
      simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_has_value_7$fuel»,
        Vesper.«$block_has_value_8$fuel», Vesper.«$block_has_value_13$fuel»,
        Vesper.«$block_has_value_14$fuel», Vesper.«$block_has_value_5$fuel»
        ]
      have hfuel_rec : hasValueStepFuel * ((values.size - (Vesper.inc (Vesper.inc i)).toNat + 1) / 2) + 4 ≤ f + 2 := by
        rw [hinc2]; dsimp only [hasValueStepFuel] at hfuel ⊢; omega
      obtain ⟨r, hr, hiff⟩ := has_value_loop_iff (f + 2) values (Vesper.inc (Vesper.inc i))
        id member hsz hfuel_rec
      refine ⟨r, hr, ?_⟩
      rw [hiff, hinc2]
      constructor
      · rintro ⟨k, hk1, hk2, hk3⟩
        exact ⟨k + 1, by omega,
          by simpa [show i.toNat + 2 + 2 * k = i.toNat + 2 * (k + 1) by omega] using hk2,
          by simpa [show i.toNat + 2 + 2 * k + 1 = i.toNat + 2 * (k + 1) + 1 by omega] using hk3⟩
      · rintro ⟨k, hk1, hk2, hk3⟩
        cases k with
        | zero => simp at hk2; exact False.elim (hid hk2)
        | succ k =>
          exact ⟨k, by omega,
            by simpa [show i.toNat + 2 * (k + 1) = i.toNat + 2 + 2 * k by omega] using hk2,
            by simpa [show i.toNat + 2 * (k + 1) + 1 = i.toNat + 2 + 2 * k + 1 by omega] using hk3⟩
  · have hgeU : ¬ (i < Nat.toUInt64 values.size) := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat_lt (by omega)]
      exact hlt
    have hnone : ¬ PairPresent values i.toNat id member := by
      rintro ⟨k, hk, _⟩; omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := by
      refine ⟨fuel - 3, ?_⟩
      dsimp only [hasValueStepFuel] at hfuel; omega
    unfold Vesper.«$block_has_value_1$fuel»
    refine ⟨false, ?_, by simp [hnone]⟩
    simp [show decide (i < Nat.toUInt64 values.size) = false from decide_eq_false hgeU,
      Vesper.«$block_has_value_4$fuel», Vesper.«$block_has_value_2$fuel»]
termination_by values.size - i.toNat
decreasing_by all_goals (simp only [hinc2]; omega)

/-- `has_value$fuel` terminates and decides even-index `(id, member)` membership when
`values.size + 1 < UInt64.size`. -/
theorem has_value_iff (values : Array UInt64) (id member : UInt64) (fuel : Nat)
    (hsz : values.size + 1 < UInt64.size)
    (hfuel : hasValueStepFuel * ((values.size + 1) / 2) + 6 ≤ fuel) :
    ∃ r : Bool,
      Vesper.«has_value$fuel» (m := Option) fuel values id member = some r ∧
      (r = true ↔ PairPresent values 0 id member) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  unfold Vesper.«has_value$fuel» Vesper.«$block_has_value_0$fuel»
  exact has_value_loop_iff f values 0 id member hsz (by simpa using hfuel)

/-- `reserve_worker_storage` aligns `atomic_home` to 8 bytes, places `job_home` after the atomic
frame, and reserves disjoint intervals of `atomic_frame.bytes` and `WORKER_RECORD_BYTES` (24). -/
theorem reserve_storage_layout (bytes : UInt64) (m : Vesper.Function)
    (hfit : bytes.toNat + homeMask.toNat + m.atomic_frame.bytes.toNat +
      workerRecordBytes.toNat < UInt64.size) :
    let (next, m') := Vesper.reserve_worker_storage bytes m
    (m.atomic_frame.bytes ≠ 0 →
      m'.atomic_home.toNat % homeBytes.toNat = 0 ∧
      bytes.toNat ≤ m'.atomic_home.toNat ∧
      m'.atomic_home.toNat + m.atomic_frame.bytes.toNat ≤ next.toNat ∧
      (m.worker_role = roleOwner →
        m'.atomic_home.toNat + m.atomic_frame.bytes.toNat ≤ m'.job_home.toNat ∧
        m'.job_home.toNat + workerRecordBytes.toNat = next.toNat)) ∧
    (m.atomic_frame.bytes = 0 → m.worker_role = roleOwner →
      m'.job_home = bytes ∧
      m'.job_home.toNat + workerRecordBytes.toNat = next.toNat) := by
  dsimp only
  have hfitN : bytes.toNat + 7 + m.atomic_frame.bytes.toNat + 24 < 18446744073709551616 := hfit
  have halign (b : UInt64) (hb : b.toNat + 7 < 18446744073709551616) :
      let aligned := Vesper.add b 7 &&& ~~~(7 : UInt64)
      aligned.toNat % 8 = 0 ∧ b.toNat ≤ aligned.toNat ∧ aligned.toNat ≤ b.toNat + 7 := by
    intro aligned
    have hsum : (Vesper.add b 7).toNat = b.toNat + 7 := by
      unfold Vesper.add Vesper.«$block_add_0»
      simp only [Id.run, pure]
      exact u64_add_toNat_lt hb
    have hmask_eq : (b.toNat + 7) &&& (18446744073709551608 : Nat) = ((b.toNat + 7) / 8) * 8 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      have hdiv : (((b.toNat + 7) / 8) * 8).testBit i =
          if i < 3 then false else (b.toNat + 7).testBit i := by
        rw [show ((b.toNat + 7) / 8) * 8 = ((b.toNat + 7) >>> 3) <<< 3 by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
        rw [Nat.testBit_shiftLeft]
        by_cases h3 : i < 3
        · have hnot : ¬ (3 ≤ i) := by omega
          simp [h3, hnot]
        · have hge : 3 ≤ i := Nat.le_of_not_lt h3
          simp [h3, hge, Nat.testBit_shiftRight]
      rw [hdiv]
      by_cases h3 : i < 3
      · have hzero : (18446744073709551608 : Nat).testBit i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        simp [h3, hzero]
      · by_cases h64 : i < 64
        · have hone : (18446744073709551608 : Nat).testBit i = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv8 : (18446744073709551608 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by decide
            rw [hdiv8]
            have hpow : 2 ^ i = 2 ^ (i - 3) * 2 ^ 3 := by rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_div_mul_right _ _ (by decide)]
            have htb := Nat.testBit_two_pow_sub_one 61 (i - 3)
            rw [Nat.testBit_eq_decide_div_mod_eq] at htb
            have hlt61 : i - 3 < 61 := by omega
            simpa [hlt61] using htb
          simp [h3, hone]
        · have hhi : (b.toNat + 7).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b.toNat + 7 < 2 ^ 64 from hb)
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h64)))
          simp [h3, hhi]
    have hval : aligned.toNat = ((b.toNat + 7) / 8) * 8 := by
      dsimp [aligned]
      rw [UInt64.toNat_and, hsum]
      exact hmask_eq
    exact ⟨by rw [hval]; omega, by rw [hval]; omega, by rw [hval]; omega⟩
  refine ⟨?_, ?_⟩
  · intro hat
    have hcond : (m.atomic_frame.bytes != 0) = true := bne_iff_ne.mpr hat
    obtain ⟨hmod, hge, hle⟩ := halign bytes (by omega)
    let aligned := Vesper.add bytes 7 &&& ~~~(7 : UInt64)
    have hge' : bytes.toNat ≤ aligned.toNat := hge
    have hle' : aligned.toNat ≤ bytes.toNat + 7 := hle
    have hsum1 : (Vesper.add aligned m.atomic_frame.bytes).toNat =
        aligned.toNat + m.atomic_frame.bytes.toNat := by
      unfold Vesper.add Vesper.«$block_add_0»
      simp only [Id.run, pure]
      exact u64_add_toNat_lt (show aligned.toNat + m.atomic_frame.bytes.toNat < 18446744073709551616 by omega)
    unfold Vesper.reserve_worker_storage Vesper.«$block_reserve_worker_storage_0»
    simp only [Id.run, pure, hcond, ↓reduceIte, Vesper.«$block_reserve_worker_storage_1»,
      Vesper.«$block_reserve_worker_storage_3»]
    by_cases hrole : m.worker_role = roleOwner
    · rw [show (m.worker_role == roleOwner) = true from beq_iff_eq.mpr hrole]
      simp only [↓reduceIte, Vesper.«$block_reserve_worker_storage_4»,
        Vesper.«$block_reserve_worker_storage_6», Id.run, pure]
      have hsum2 : (Vesper.add (Vesper.add aligned m.atomic_frame.bytes) 24).toNat =
          aligned.toNat + m.atomic_frame.bytes.toNat + 24 := by
        unfold Vesper.add Vesper.«$block_add_0»
        simp only [Id.run, pure]
        rw [UInt64.toNat_add]
        have h1s : (Vesper.add aligned m.atomic_frame.bytes).toNat =
            aligned.toNat + m.atomic_frame.bytes.toNat := hsum1
        change ((Vesper.add aligned m.atomic_frame.bytes).toNat + 24) % 18446744073709551616 =
          aligned.toNat + m.atomic_frame.bytes.toNat + 24
        rw [h1s]
        exact Nat.mod_eq_of_lt (show aligned.toNat + m.atomic_frame.bytes.toNat + 24 < 18446744073709551616 by omega)
      refine ⟨hmod, hge, ?_, fun _ => ⟨?_, ?_⟩⟩
      · have h2e : (Vesper.add (Vesper.add (Vesper.add bytes (8 - 1) &&& ~~~(8 - 1)) m.atomic_frame.bytes) 24).toNat =
            aligned.toNat + m.atomic_frame.bytes.toNat + 24 := hsum2
        change aligned.toNat + m.atomic_frame.bytes.toNat ≤ _
        rw [h2e]; omega
      · have h1e : (Vesper.add (Vesper.add bytes (8 - 1) &&& ~~~(8 - 1)) m.atomic_frame.bytes).toNat =
            aligned.toNat + m.atomic_frame.bytes.toNat := hsum1
        rw [h1e]; exact Nat.le_refl _
      · have h1e : (Vesper.add (Vesper.add bytes (8 - 1) &&& ~~~(8 - 1)) m.atomic_frame.bytes).toNat =
            aligned.toNat + m.atomic_frame.bytes.toNat := hsum1
        have h2e : (Vesper.add (Vesper.add (Vesper.add bytes (8 - 1) &&& ~~~(8 - 1)) m.atomic_frame.bytes) 24).toNat =
            aligned.toNat + m.atomic_frame.bytes.toNat + 24 := hsum2
        rw [h1e, h2e]; rfl
    · have hrf : (m.worker_role == roleOwner) = false := beq_eq_false_iff_ne.mpr hrole
      rw [hrf]
      simp only [Bool.false_eq_true, ↓reduceIte, Vesper.«$block_reserve_worker_storage_5»,
        Vesper.«$block_reserve_worker_storage_6», Id.run, pure]
      refine ⟨hmod, hge, ?_, fun h => False.elim (hrole h)⟩
      exact Nat.le_of_eq (hsum1.symm)
  · intro hz hrole
    have hcond : (m.atomic_frame.bytes != 0) = false := by simp [hz]
    have hrt : (m.worker_role == roleOwner) = true := beq_iff_eq.mpr hrole
    unfold Vesper.reserve_worker_storage Vesper.«$block_reserve_worker_storage_0»
    simp only [Id.run, pure, hcond, Bool.false_eq_true, ↓reduceIte,
      Vesper.«$block_reserve_worker_storage_2», Vesper.«$block_reserve_worker_storage_3»,
      hrt, Vesper.«$block_reserve_worker_storage_4», Vesper.«$block_reserve_worker_storage_6»]
    refine ⟨trivial, ?_⟩
    unfold Vesper.add Vesper.«$block_add_0»
    simp only [Id.run, pure]
    rw [UInt64.toNat_add]
    change bytes.toNat + 24 = (bytes.toNat + 24) % 18446744073709551616
    exact (Nat.mod_eq_of_lt (show bytes.toNat + 24 < 18446744073709551616 by omega)).symm

/-- Native worker schedules whose sequence-loan checks pass via `Vesper.separate` compose with
`ScopedMemory.Workers.reschedule_access` to preserve final state across permutations. -/
theorem schedule_equivalent {ι L : Type} [DecidableEq ι] (c : Code ι L)
    (ownerBase : UInt32 → Nat × Nat)
    (loans : ι → Vesper.CallLoan)
    (access : ι → Op → Prop)
    (howners : ∀ x y, x ≠ y → (ownerBase x).2 ≤ (ownerBase y).1 ∨ (ownerBase y).2 ≤ (ownerBase x).1)
    (hfit : ∀ x (r : Vesper.StaticRange), r.start.toNat ≤ r.end.toNat →
      (ownerBase x).1 + r.end.toNat ≤ (ownerBase x).2)
    (hsorted : ∀ i r, (loans i).range = some r → r.start.toNat ≤ r.end.toNat)
    (hsep : ∀ i j, i ≠ j → Vesper.separate (loans i) (loans j) = true)
    (hallow : ∀ i op, access i op → Allows (loanOf ownerBase (loans i)) op)
    {xs ys : List ι} {s t : World ι L}
    (perm : xs.Perm ys) (run : AccessRun c access xs s t) :
    AccessRun c access ys s t := by
  apply reschedule_access c _ perm run
  intro i j hij x hx y hy
  exact separate_sound ownerBase howners hfit (loans i) (loans j) (hsorted i) (hsorted j)
    (hsep i j hij) (hallow i x hx) (hallow j y hy)

end Native

namespace ScopeFork

/-- `context_at` maps distinct indices to pairwise disjoint 16-byte entries, all strictly
above the 16-byte `[0, CTX_ENTRY_BYTES)` header holding `SCOPE_TICKET_AT` and `SCOPE_BODY_AT`. -/
theorem context_disjoint (i j : UInt64) (hij : i < j)
    (hfit : (j.toNat + 2) * ctxEntryBytes ≤ UInt64.size) :
    let header : Loan := ⟨scopeTicketAt, ctxEntryBytes, true⟩
    let entryI : Loan := ⟨(Vesper.context_at i).toNat, (Vesper.context_at i).toNat + ctxEntryBytes, true⟩
    let entryJ : Loan := ⟨(Vesper.context_at j).toNat, (Vesper.context_at j).toNat + ctxEntryBytes, true⟩
    Separate header entryI ∧
    Separate header entryJ ∧
    Separate entryI entryJ ∧
    (Vesper.context_at i).toNat % ctxEntryBytes = 0 ∧
    (Vesper.context_at j).toNat % ctxEntryBytes = 0 := by
  have hfitN : (j.toNat + 2) * 16 ≤ 18446744073709551616 := hfit
  have hltN : i.toNat < j.toNat := UInt64.lt_iff_toNat_lt.mp hij
  have heval (k : UInt64) (hk : (k.toNat + 1) * 16 < 18446744073709551616) :
      (Vesper.context_at k).toNat = (k.toNat + 1) * 16 := by
    unfold Vesper.context_at Vesper.«$block_context_at_0»
    simp only [Id.run, pure, UInt64.toNat_mul, UInt64.toNat_add]
    have h1 : (k.toNat + 1) % 18446744073709551616 = k.toNat + 1 := Nat.mod_eq_of_lt (by omega)
    change (((k.toNat + 1) % 18446744073709551616) * 16) % 18446744073709551616 = (k.toNat + 1) * 16
    rw [h1]
    exact Nat.mod_eq_of_lt hk
  have hi_eq := heval i (by omega)
  have hj_eq := heval j (by omega)
  refine ⟨.inl ?_, .inl ?_, .inl ?_, ?_, ?_⟩
  · dsimp only [scopeTicketAt, ctxEntryBytes]; rw [hi_eq]; omega
  · dsimp only [scopeTicketAt, ctxEntryBytes]; rw [hj_eq]; omega
  · dsimp only [scopeTicketAt, ctxEntryBytes]; rw [hi_eq, hj_eq]; omega
  · rw [hi_eq]; exact Nat.mul_mod_left _ _
  · rw [hj_eq]; exact Nat.mul_mod_left _ _

/-- Conflict predicate between two 4-word touch records `(slot, lo, hi, kind)`. -/
def touchConflict (a : Array UInt64) (x : Nat) (b : Array UInt64) (y : Nat) : Prop :=
  a.getD x 0 = b.getD y 0 ∧
  (a.getD (x + touchOffsetKind) 0 = Vesper.w touchStore ∨
   b.getD (y + touchOffsetKind) 0 = Vesper.w touchStore) ∧
  (a.getD (x + touchOffsetLo) 0).toNat < (b.getD (y + touchOffsetHi) 0).toNat ∧
  (b.getD (y + touchOffsetLo) 0).toNat < (a.getD (x + touchOffsetHi) 0).toNat

/-- Pairwise conflict-freedom across two 4-word touch slices starting at `sx`, `sy`. -/
def NoTouchConflictFrom (a : Array UInt64) (sx : Nat) (b : Array UInt64) (sy : Nat) : Prop :=
  ∀ p q, sx + touchWords * p < a.size → sy + touchWords * q < b.size →
    ¬ touchConflict a (sx + touchWords * p) b (sy + touchWords * q)

/-- Fuel budget guaranteeing termination of `slots_apart$fuel` on slices of sizes `na`, `nb`. -/
def slotsApartFuel (na nb : Nat) : Nat :=
  6 + (na / touchWords + 1) * (slotOuterBaseFuel + slotInnerBaseFuel + slotInnerStepFuel * (nb / touchWords + 1))

private theorem getD_eq_unwrap_or (arr : Array UInt64) (idx : Nat) :
    Vesper.«Option::unwrap_or» arr[idx]? 0 = arr.getD idx 0 := by
  unfold Vesper.«Option::unwrap_or» Vesper.«$block_Option::unwrap_or_0»
  cases h : arr[idx]? with
  | none =>
    simp [Vesper.«$block_Option::unwrap_or_3», Vesper.«$block_Option::unwrap_or_1»,
      Array.getD_eq_getD_getElem?, h]
  | some v =>
    simp [Vesper.«$block_Option::unwrap_or_2», Vesper.«$block_Option::unwrap_or_1»,
      Array.getD_eq_getD_getElem?, h]

private theorem slots_pair_step (fuel : Nat) (x y : UInt64) (a b : Array UInt64)
    (hx3 : x.toNat + 3 < UInt64.size) (hy3 : y.toNat + 3 < UInt64.size)
    (hfuel : slotInnerStepFuel ≤ fuel) :
    (touchConflict a x.toNat b y.toNat →
      Vesper.«$block_slots_apart_11$fuel» (m := Option) fuel y x a b = some false) ∧
    (¬ touchConflict a x.toNat b y.toNat →
      ∃ f, fuel = f + 11 ∧
        Vesper.«$block_slots_apart_11$fuel» (m := Option) fuel y x a b =
          Vesper.«$block_slots_apart_7$fuel» (m := Option) f (y + 4) x a b) := by
  have hx3N : x.toNat + 3 < u64Modulus := hx3
  have hy3N : y.toNat + 3 < u64Modulus := hy3
  have hadd_lit (u : UInt64) (k : Nat) (hk : u.toNat + k < u64Modulus) :
      (u + Nat.toUInt64 k).toNat = u.toNat + k := by
    rw [UInt64.toNat_add, nat_toUInt64_toNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hk
  have hx1 : (x + 1).toNat = x.toNat + 1 := hadd_lit x 1 (by omega)
  have hx2 : (x + 2).toNat = x.toNat + 2 := hadd_lit x 2 (by omega)
  have hx3' : (x + 3).toNat = x.toNat + 3 := hadd_lit x 3 (by omega)
  have hy1 : (y + 1).toNat = y.toNat + 1 := hadd_lit y 1 (by omega)
  have hy2 : (y + 2).toNat = y.toNat + 2 := hadd_lit y 2 (by omega)
  have hy3' : (y + 3).toNat = y.toNat + 3 := hadd_lit y 3 (by omega)
  have hsame :
      (Vesper.«Option::unwrap_or» a[x.toNat]? 0 == Vesper.«Option::unwrap_or» b[y.toNat]? 0) =
      (a.getD x.toNat 0 == b.getD y.toNat 0) := by
    rw [getD_eq_unwrap_or, getD_eq_unwrap_or]
  have hwa :
      (Vesper.«Option::unwrap_or» a[(x + 3).toNat]? 0 == Vesper.w 3) =
      (a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) := by
    rw [getD_eq_unwrap_or, hx3']
  have hwb :
      (Vesper.«Option::unwrap_or» b[(y + 3).toNat]? 0 == Vesper.w 3) =
      (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore) := by
    rw [getD_eq_unwrap_or, hy3']
  have ho1 :
      decide (Vesper.«Option::unwrap_or» a[(x + 1).toNat]? 0 <
              Vesper.«Option::unwrap_or» b[(y + 2).toNat]? 0) =
      decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
              (b.getD (y.toNat + touchOffsetHi) 0).toNat) := by
    rw [getD_eq_unwrap_or, getD_eq_unwrap_or, hx1, hy2]
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  have ho2 :
      decide (Vesper.«Option::unwrap_or» b[(y + 1).toNat]? 0 <
              Vesper.«Option::unwrap_or» a[(x + 2).toNat]? 0) =
      decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
              (a.getD (x.toNat + touchOffsetHi) 0).toNat) := by
    rw [getD_eq_unwrap_or, getD_eq_unwrap_or, hy1, hx2]
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  have eval_block (f : Nat) :
      Vesper.«$block_slots_apart_11$fuel» (m := Option) (f + 11) y x a b =
      if (a.getD x.toNat 0 == b.getD y.toNat 0) &&
         ((a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) ||
          (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore)) &&
         (decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
                  (b.getD (y.toNat + touchOffsetHi) 0).toNat) &&
          decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
                  (a.getD (x.toNat + touchOffsetHi) 0).toNat))
      then Vesper.«$block_slots_apart_25$fuel» (m := Option) (f + 2) a
      else Vesper.«$block_slots_apart_7$fuel» (m := Option) f (y + 4) x a b := by
    unfold Vesper.«$block_slots_apart_11$fuel»
    simp only [hsame, hwa]
    cases hs : (a.getD x.toNat 0 == b.getD y.toNat 0) <;>
    cases ha : (a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.true_and,
      Bool.false_and,
      Vesper.«$block_slots_apart_13$fuel», Vesper.«$block_slots_apart_14$fuel»,
      Vesper.«$block_slots_apart_15$fuel», hwb, ho1] <;>
    cases hb : (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore) <;>
    cases h1 : decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
                       (b.getD (y.toNat + touchOffsetHi) 0).toNat) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.true_and,
      Bool.false_and,
      Vesper.«$block_slots_apart_16$fuel», Vesper.«$block_slots_apart_17$fuel»,
      Vesper.«$block_slots_apart_18$fuel», ho2] <;>
    cases h2 : decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
                       (a.getD (x.toNat + touchOffsetHi) 0).toNat) <;>
    simp [Vesper.«$block_slots_apart_19$fuel», Vesper.«$block_slots_apart_20$fuel»,
      Vesper.«$block_slots_apart_21$fuel», Vesper.«$block_slots_apart_22$fuel»,
      Vesper.«$block_slots_apart_23$fuel», Vesper.«$block_slots_apart_24$fuel»,
      Vesper.«$block_slots_apart_26$fuel», Vesper.«$block_slots_apart_27$fuel»]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 11 := ⟨fuel - 11, by dsimp [slotInnerStepFuel] at hfuel; omega⟩
  have hcond_iff :
      ((a.getD x.toNat 0 == b.getD y.toNat 0) &&
       ((a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) ||
        (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore)) &&
       (decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
                (b.getD (y.toNat + touchOffsetHi) 0).toNat) &&
        decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
                (a.getD (x.toNat + touchOffsetHi) 0).toNat))) = true ↔
      touchConflict a x.toNat b y.toNat := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, touchConflict,
      and_assoc]
  constructor
  · intro hc
    rw [eval_block f, ite_eq_left (hcond_iff.mpr hc)]
    simp [Vesper.«$block_slots_apart_25$fuel»]
  · intro hnc
    refine ⟨f, rfl, ?_⟩
    rw [eval_block f]
    have hf : ((a.getD x.toNat 0 == b.getD y.toNat 0) &&
       ((a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) ||
        (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore)) &&
       (decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
                (b.getD (y.toNat + touchOffsetHi) 0).toNat) &&
        decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
                (a.getD (x.toNat + touchOffsetHi) 0).toNat))) = false := by
      cases hb : ((a.getD x.toNat 0 == b.getD y.toNat 0) &&
       ((a.getD (x.toNat + touchOffsetKind) 0 == Vesper.w touchStore) ||
        (b.getD (y.toNat + touchOffsetKind) 0 == Vesper.w touchStore)) &&
       (decide ((a.getD (x.toNat + touchOffsetLo) 0).toNat <
                (b.getD (y.toNat + touchOffsetHi) 0).toNat) &&
        decide ((b.getD (y.toNat + touchOffsetLo) 0).toNat <
                (a.getD (x.toNat + touchOffsetHi) 0).toNat)))
      · rfl
      · exact False.elim (hnc (hcond_iff.mp hb))
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem slots_apart_mutual (a b : Array UInt64)
    (hsa : a.size + 3 < UInt64.size) (hsb : b.size + 3 < UInt64.size) :
    let outerStep := slotOuterBaseFuel + slotInnerBaseFuel + slotInnerStepFuel * (b.size / touchWords + 1)
    (∀ (fuel : Nat) (x : UInt64),
      outerStep * ((a.size - x.toNat) / touchWords + 1) + 4 ≤ fuel →
      ∃ r : Bool,
        Vesper.«$block_slots_apart_1$fuel» (m := Option) fuel x a b = some r ∧
        (r = true ↔ NoTouchConflictFrom a x.toNat b 0)) ∧
    (∀ (fuel : Nat) (x y : UInt64),
      x.toNat < a.size →
      slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) +
        outerStep * ((a.size - x.toNat) / touchWords) + slotOuterBaseFuel + 4 ≤ fuel →
      ∃ r : Bool,
        Vesper.«$block_slots_apart_7$fuel» (m := Option) fuel y x a b = some r ∧
        (r = true ↔
          (∀ q, y.toNat + touchWords * q < b.size →
            ¬ touchConflict a x.toNat b (y.toNat + touchWords * q)) ∧
          NoTouchConflictFrom a (x.toNat + touchWords) b 0)) := by
  intro outerStep
  have hsaN : a.size + 3 < 18446744073709551616 := hsa
  have hsbN : b.size + 3 < 18446744073709551616 := hsb
  have go : ∀ (n : Nat),
      (∀ (fuel : Nat) (x : UInt64),
        (a.size - x.toNat) / touchWords + 1 ≤ n →
        outerStep * ((a.size - x.toNat) / touchWords + 1) + 4 ≤ fuel →
        ∃ r : Bool,
          Vesper.«$block_slots_apart_1$fuel» (m := Option) fuel x a b = some r ∧
          (r = true ↔ NoTouchConflictFrom a x.toNat b 0)) ∧
      (∀ (m fuel : Nat) (x y : UInt64),
        x.toNat < a.size →
        (a.size - x.toNat) / touchWords + 1 ≤ n →
        (b.size - y.toNat) / touchWords + 1 ≤ m →
        slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) +
          outerStep * ((a.size - x.toNat) / touchWords) + slotOuterBaseFuel + 4 ≤ fuel →
        ∃ r : Bool,
          Vesper.«$block_slots_apart_7$fuel» (m := Option) fuel y x a b = some r ∧
          (r = true ↔
            (∀ q, y.toNat + touchWords * q < b.size →
              ¬ touchConflict a x.toNat b (y.toNat + touchWords * q)) ∧
            NoTouchConflictFrom a (x.toNat + touchWords) b 0)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ _ h => (Nat.not_succ_le_zero _ h).elim,
        fun _ _ _ _ _ h => (Nat.not_succ_le_zero _ h).elim⟩
    | succ n ih =>
      have hinner : ∀ (m fuel : Nat) (x y : UInt64),
          x.toNat < a.size →
          (a.size - x.toNat) / touchWords + 1 ≤ n + 1 →
          (b.size - y.toNat) / touchWords + 1 ≤ m →
          slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) +
            outerStep * ((a.size - x.toNat) / touchWords) + slotOuterBaseFuel + 4 ≤ fuel →
          ∃ r : Bool,
            Vesper.«$block_slots_apart_7$fuel» (m := Option) fuel y x a b = some r ∧
            (r = true ↔
              (∀ q, y.toNat + touchWords * q < b.size →
                ¬ touchConflict a x.toNat b (y.toNat + touchWords * q)) ∧
              NoTouchConflictFrom a (x.toNat + touchWords) b 0) := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _ h; exact (Nat.not_succ_le_zero _ h).elim
        | succ m ihm =>
          intro fuel x y hx hxn hmy hfuel
          by_cases hgy : y.toNat ≥ b.size
          · have hgyU : y ≥ Nat.toUInt64 b.size := by
              rw [ge_iff_le, UInt64.le_iff_toNat_le,
                nat_toUInt64_toNat_lt (show b.size < 18446744073709551616 by omega)]
              exact hgy
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := by
              refine ⟨fuel - 3, ?_⟩
              dsimp only [slotOuterBaseFuel] at hfuel; omega
            have hx4 : (x + 4).toNat = x.toNat + touchWords :=
              u64_add_toNat_lt (show x.toNat + 4 < 18446744073709551616 by omega)
            unfold Vesper.«$block_slots_apart_7$fuel»
            simp only [show decide (y ≥ Nat.toUInt64 b.size) = true from decide_eq_true hgyU,
              ↓reduceIte, Vesper.«$block_slots_apart_9$fuel», Vesper.«$block_slots_apart_8$fuel»
              ]
            -- Handle x + 4 ≥ a.size directly so no excess outerStep is required.
            by_cases hmore : x.toNat + touchWords < a.size
            · obtain ⟨r, hr, hiff⟩ := ih.1 f (x + 4) (by
                rw [hx4]; dsimp only [touchWords] at hmore hxn ⊢; omega) (by
                rw [hx4]
                have hdiv_eq : (a.size - (x.toNat + touchWords)) / touchWords + 1 =
                    (a.size - x.toNat) / touchWords := by
                  dsimp only [touchWords] at hmore ⊢; omega
                rw [hdiv_eq]
                dsimp only [slotOuterBaseFuel] at hfuel; omega)
              refine ⟨r, hr, ?_⟩
              rw [hiff, hx4]
              exact ⟨fun h => ⟨fun _ hq => by omega, h⟩, fun h => h.2⟩
            · have hgeU' : x + 4 ≥ Nat.toUInt64 a.size := by
                rw [ge_iff_le, UInt64.le_iff_toNat_le,
                  nat_toUInt64_toNat_lt (show a.size < 18446744073709551616 by omega), hx4]
                omega
              obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := by
                refine ⟨f - 3, ?_⟩
                dsimp only [slotOuterBaseFuel] at hfuel; omega
              refine ⟨true, ?_, ?_⟩
              · unfold Vesper.«$block_slots_apart_1$fuel»
                simp [show decide (x + 4 ≥ Nat.toUInt64 a.size) = true from decide_eq_true hgeU',
                  Vesper.«$block_slots_apart_3$fuel», Vesper.«$block_slots_apart_2$fuel»]
              · constructor
                · intro _
                  exact ⟨fun _ hq => by omega, fun _ _ hp _ => by omega⟩
                · intro _; rfl
          · have hltY : y.toNat < b.size := Nat.lt_of_not_ge hgy
            have hltYU : ¬ (y ≥ Nat.toUInt64 b.size) := by
              rw [ge_iff_le, UInt64.le_iff_toNat_le,
                nat_toUInt64_toNat_lt (show b.size < 18446744073709551616 by omega)]
              exact hgy
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := by
              refine ⟨fuel - 2, ?_⟩
              dsimp only [slotOuterBaseFuel] at hfuel; omega
            unfold Vesper.«$block_slots_apart_7$fuel»
            simp only [show decide (y ≥ Nat.toUInt64 b.size) = false from decide_eq_false hltYU,
              Bool.false_eq_true, ↓reduceIte, Vesper.«$block_slots_apart_10$fuel»
              ]
            have hps := slots_pair_step f x y a b
              (show x.toNat + 3 < 18446744073709551616 by omega)
              (show y.toNat + 3 < 18446744073709551616 by omega) (by
                have : 1 ≤ (b.size - y.toNat) / touchWords + 1 := Nat.succ_le_succ (Nat.zero_le _)
                have hmul : slotInnerStepFuel * 1 ≤
                    slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) :=
                  Nat.mul_le_mul_left _ this
                dsimp only [slotInnerStepFuel, slotOuterBaseFuel] at hfuel hmul ⊢; omega)
            by_cases hc : touchConflict a x.toNat b y.toNat
            · refine ⟨false, hps.1 hc, ?_⟩
              constructor
              · intro h; cases h
              · rintro ⟨hrow, _⟩
                exact False.elim (hrow 0 (by simpa using hltY) (by simpa using hc))
            · obtain ⟨g, rfl, hstep_eq⟩ := hps.2 hc
              rw [hstep_eq]
              have hy4 : (y + 4).toNat = y.toNat + touchWords :=
                u64_add_toNat_lt (show y.toNat + 4 < 18446744073709551616 by omega)
              by_cases hmoreY : y.toNat + touchWords < b.size
              · have hdiv_y : (b.size - (y + 4).toNat) / touchWords + 1 ≤ (b.size - y.toNat) / touchWords := by
                  rw [hy4]; dsimp only [touchWords] at hmoreY ⊢; omega
                obtain ⟨r, hr, hiff⟩ := ihm g x (y + 4) hx hxn (by omega) (by
                  have hmul : slotInnerStepFuel * ((b.size - (y + 4).toNat) / touchWords + 1) ≤
                      slotInnerStepFuel * ((b.size - y.toNat) / touchWords) :=
                    Nat.mul_le_mul_left _ hdiv_y
                  have hsplit : slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) =
                      slotInnerStepFuel * ((b.size - y.toNat) / touchWords) + slotInnerStepFuel :=
                    Nat.mul_succ _ _
                  rw [hsplit] at hfuel
                  dsimp only [slotInnerStepFuel] at hfuel hmul ⊢; omega)
                refine ⟨r, hr, ?_⟩
                rw [hiff, hy4]
                constructor
                · rintro ⟨hrow, hrest⟩
                  refine ⟨fun q hq => ?_, hrest⟩
                  cases q with
                  | zero => simpa using hc
                  | succ q =>
                    simpa [show y.toNat + touchWords * (q + 1) = y.toNat + touchWords + touchWords * q by
                      dsimp only [touchWords]; omega] using
                      hrow q (by dsimp only [touchWords] at hq ⊢; omega)
                · rintro ⟨hrow, hrest⟩
                  refine ⟨fun q hq => ?_, hrest⟩
                  simpa [show y.toNat + touchWords + touchWords * q = y.toNat + touchWords * (q + 1) by
                    dsimp only [touchWords]; omega] using
                    hrow (q + 1) (by dsimp only [touchWords] at hq ⊢; omega)
              · -- y + 4 ≥ b.size: next iteration exits the inner loop immediately in 3 steps.
                have hgyU' : y + 4 ≥ Nat.toUInt64 b.size := by
                  rw [ge_iff_le, UInt64.le_iff_toNat_le,
                    nat_toUInt64_toNat_lt (show b.size < 18446744073709551616 by omega), hy4]
                  omega
                have h1mul : slotInnerStepFuel * 1 ≤
                    slotInnerStepFuel * ((b.size - y.toNat) / touchWords + 1) :=
                  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
                obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := by
                  refine ⟨g - 3, ?_⟩
                  dsimp only [slotInnerStepFuel, slotOuterBaseFuel] at hfuel h1mul; omega
                have hx4 : (x + 4).toNat = x.toNat + touchWords :=
                  u64_add_toNat_lt (show x.toNat + 4 < 18446744073709551616 by omega)
                unfold Vesper.«$block_slots_apart_7$fuel»
                simp only [show decide (y + 4 ≥ Nat.toUInt64 b.size) = true from decide_eq_true hgyU',
                  ↓reduceIte, Vesper.«$block_slots_apart_9$fuel», Vesper.«$block_slots_apart_8$fuel»
                  ]
                by_cases hmore : x.toNat + touchWords < a.size
                · obtain ⟨r, hr, hiff⟩ := ih.1 g' (x + 4) (by
                    rw [hx4]; dsimp only [touchWords] at hmore hxn ⊢; omega) (by
                    rw [hx4]
                    have hdiv_eq : (a.size - (x.toNat + touchWords)) / touchWords + 1 =
                        (a.size - x.toNat) / touchWords := by
                      dsimp only [touchWords] at hmore ⊢; omega
                    rw [hdiv_eq]
                    dsimp only [slotInnerStepFuel, slotOuterBaseFuel] at hfuel h1mul; omega)
                  refine ⟨r, hr, ?_⟩
                  rw [hiff, hx4]
                  constructor
                  · intro hrest
                    refine ⟨fun q hq => ?_, hrest⟩
                    cases q with
                    | zero => simpa using hc
                    | succ q => dsimp only [touchWords] at hmoreY hq; omega
                  · exact fun h => h.2
                · have hgeU' : x + 4 ≥ Nat.toUInt64 a.size := by
                    rw [ge_iff_le, UInt64.le_iff_toNat_le,
                      nat_toUInt64_toNat_lt (show a.size < 18446744073709551616 by omega), hx4]
                    omega
                  obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 3 := by
                    refine ⟨g' - 3, ?_⟩
                    dsimp only [slotInnerStepFuel, slotOuterBaseFuel] at hfuel h1mul; omega
                  refine ⟨true, ?_, ?_⟩
                  · unfold Vesper.«$block_slots_apart_1$fuel»
                    simp [show decide (x + 4 ≥ Nat.toUInt64 a.size) = true from decide_eq_true hgeU',
                      Vesper.«$block_slots_apart_3$fuel», Vesper.«$block_slots_apart_2$fuel»]
                  · constructor
                    · intro _
                      refine ⟨fun q hq => ?_, fun _ _ hp _ => by omega⟩
                      cases q with
                      | zero => simpa using hc
                      | succ q => dsimp only [touchWords] at hmoreY hq; omega
                    · intro _; rfl
      have houter : ∀ (fuel : Nat) (x : UInt64),
          (a.size - x.toNat) / touchWords + 1 ≤ n + 1 →
          outerStep * ((a.size - x.toNat) / touchWords + 1) + 4 ≤ fuel →
          ∃ r : Bool,
            Vesper.«$block_slots_apart_1$fuel» (m := Option) fuel x a b = some r ∧
            (r = true ↔ NoTouchConflictFrom a x.toNat b 0) := by
        intro fuel x hle hfuel
        by_cases hge : x.toNat ≥ a.size
        · have hgeU : x ≥ Nat.toUInt64 a.size := by
            rw [ge_iff_le, UInt64.le_iff_toNat_le,
              nat_toUInt64_toNat_lt (show a.size < 18446744073709551616 by omega)]
            exact hge
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
          refine ⟨true, ?_, ?_⟩
          · unfold Vesper.«$block_slots_apart_1$fuel»
            simp [show decide (x ≥ Nat.toUInt64 a.size) = true from decide_eq_true hgeU,
              Vesper.«$block_slots_apart_3$fuel», Vesper.«$block_slots_apart_2$fuel»]
          · constructor
            · intro _ p q hp _; omega
            · intro _; rfl
        · have hlt : x.toNat < a.size := Nat.lt_of_not_ge hge
          have hltU : ¬ (x ≥ Nat.toUInt64 a.size) := by
            rw [ge_iff_le, UInt64.le_iff_toNat_le,
              nat_toUInt64_toNat_lt (show a.size < 18446744073709551616 by omega)]
            exact hge
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
          unfold Vesper.«$block_slots_apart_1$fuel»
          simp only [show decide (x ≥ Nat.toUInt64 a.size) = false from decide_eq_false hltU,
            Bool.false_eq_true, ↓reduceIte, Vesper.«$block_slots_apart_4$fuel»,
            Vesper.«$block_slots_apart_5$fuel», ]
          have hstep_b :
              slotInnerStepFuel * ((b.size - (0 : UInt64).toNat) / touchWords + 1) +
              outerStep * ((a.size - x.toNat) / touchWords) + slotOuterBaseFuel + 4 ≤ f := by
            simp only [UInt64.toNat_zero, Nat.sub_zero]
            have heq : outerStep * ((a.size - x.toNat) / touchWords + 1) =
                outerStep * ((a.size - x.toNat) / touchWords) +
                (slotOuterBaseFuel + slotInnerBaseFuel + slotInnerStepFuel * (b.size / touchWords + 1)) :=
              Nat.mul_succ _ _
            rw [heq] at hfuel
            dsimp only [slotOuterBaseFuel, slotInnerBaseFuel] at hfuel ⊢
            omega
          obtain ⟨r, hr, hiff⟩ := hinner (b.size / touchWords + 1) f x 0 hlt hle (by simp) hstep_b
          refine ⟨r, hr, ?_⟩
          rw [hiff]
          constructor
          · rintro ⟨hrow, hrest⟩ p q hp hq
            cases p with
            | zero =>
              have := hrow q (by simpa using hq)
              simpa using this
            | succ p =>
              have := hrest p q (by dsimp only [touchWords] at hp ⊢; omega) (by simpa using hq)
              simpa [show x.toNat + touchWords * (p + 1) = x.toNat + touchWords + touchWords * p by
                dsimp only [touchWords]; omega] using this
          · intro hall
            refine ⟨fun q hq => ?_, fun p q hp hq => ?_⟩
            · simpa using hall 0 q (by simpa using hlt) (by simpa using hq)
            · have := hall (p + 1) q (by dsimp only [touchWords] at hp ⊢; omega) (by simpa using hq)
              simpa [show x.toNat + touchWords + touchWords * p = x.toNat + touchWords * (p + 1) by
                dsimp only [touchWords]; omega] using this
      exact ⟨houter, hinner⟩
  exact ⟨fun fuel x hfuel => (go (a.size / touchWords + 1)).1 fuel x (by dsimp only [touchWords]; omega) hfuel,
    fun fuel x y hx hfuel => (go (a.size / touchWords + 1)).2 (b.size / touchWords + 1) fuel x y hx
      (by dsimp only [touchWords]; omega) (by dsimp only [touchWords]; omega) hfuel⟩

/-- `slots_apart$fuel` terminates and decides pairwise conflict-freedom across all 4-word
touch records `(slot, lo, hi, kind)` when `a.size + 3 < UInt64.size` and `b.size + 3 < UInt64.size`. -/
theorem slots_apart_iff (a b : Array UInt64) (fuel : Nat)
    (hsa : a.size + 3 < UInt64.size) (hsb : b.size + 3 < UInt64.size)
    (hfuel : slotsApartFuel a.size b.size ≤ fuel) :
    ∃ r : Bool,
      Vesper.«slots_apart$fuel» (m := Option) fuel a b = some r ∧
      (r = true ↔ NoTouchConflictFrom a 0 b 0) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by dsimp only [slotsApartFuel] at hfuel; omega⟩
  unfold Vesper.«slots_apart$fuel» Vesper.«$block_slots_apart_0$fuel»
  have h := (slots_apart_mutual a b hsa hsb).1 f 0 (by
    simp only [UInt64.toNat_zero, Nat.sub_zero]
    have hc := Nat.mul_comm (a.size / touchWords + 1)
      (slotOuterBaseFuel + slotInnerBaseFuel + slotInnerStepFuel * (b.size / touchWords + 1))
    dsimp only [slotsApartFuel] at hfuel
    rw [← hc]
    omega)
  simpa using h

/-- When `NoTouchConflictFrom` holds across touch slices `a` and `b`, any two loans corresponding
to records in `a` and `b` are `ScopedMemory.Separate`. -/
theorem slots_apart_separate (slotBase : UInt64 → Nat × Nat)
    (hslots : ∀ x y, x ≠ y → (slotBase x).2 ≤ (slotBase y).1 ∨ (slotBase y).2 ≤ (slotBase x).1)
    (hfit : ∀ s (lo hi : UInt64), lo.toNat ≤ hi.toNat → (slotBase s).1 + hi.toNat ≤ (slotBase s).2)
    (a b : Array UInt64) (p q : Nat)
    (hp : touchWords * p + touchOffsetKind < a.size)
    (hq : touchWords * q + touchOffsetKind < b.size)
    (hno : NoTouchConflictFrom a 0 b 0)
    (hla : (a.getD (touchWords * p + touchOffsetLo) 0).toNat ≤
      (a.getD (touchWords * p + touchOffsetHi) 0).toNat)
    (hlb : (b.getD (touchWords * q + touchOffsetLo) 0).toNat ≤
      (b.getD (touchWords * q + touchOffsetHi) 0).toNat) :
    Separate
      ⟨(slotBase (a.getD (touchWords * p) 0)).1 + (a.getD (touchWords * p + touchOffsetLo) 0).toNat,
       (slotBase (a.getD (touchWords * p) 0)).1 + (a.getD (touchWords * p + touchOffsetHi) 0).toNat,
       a.getD (touchWords * p + touchOffsetKind) 0 == Vesper.w touchStore⟩
      ⟨(slotBase (b.getD (touchWords * q) 0)).1 + (b.getD (touchWords * q + touchOffsetLo) 0).toNat,
       (slotBase (b.getD (touchWords * q) 0)).1 + (b.getD (touchWords * q + touchOffsetHi) 0).toNat,
       b.getD (touchWords * q + touchOffsetKind) 0 == Vesper.w touchStore⟩ := by
  by_cases hs : a.getD (touchWords * p) 0 = b.getD (touchWords * q) 0
  · have hnc := hno p q (by dsimp [touchOffsetKind] at hp; omega) (by dsimp [touchOffsetKind] at hq; omega)
    simp only [Nat.zero_add] at hnc
    by_cases hwr : a.getD (touchWords * p + touchOffsetKind) 0 = Vesper.w touchStore ∨
        b.getD (touchWords * q + touchOffsetKind) 0 = Vesper.w touchStore
    · have hnot : ¬ ((a.getD (touchWords * p + touchOffsetLo) 0).toNat <
            (b.getD (touchWords * q + touchOffsetHi) 0).toNat ∧
          (b.getD (touchWords * q + touchOffsetLo) 0).toNat <
            (a.getD (touchWords * p + touchOffsetHi) 0).toNat) :=
        fun hov => hnc ⟨hs, hwr, hov⟩
      have hdisj : (a.getD (touchWords * p + touchOffsetHi) 0).toNat ≤
            (b.getD (touchWords * q + touchOffsetLo) 0).toNat ∨
          (b.getD (touchWords * q + touchOffsetHi) 0).toNat ≤
            (a.getD (touchWords * p + touchOffsetLo) 0).toNat := by omega
      rcases hdisj with h | h
      · exact .inl (by dsimp only; rw [hs]; omega)
      · exact .inr (.inl (by dsimp only; rw [hs]; omega))
    · have ha_ro : (a.getD (touchWords * p + touchOffsetKind) 0 == Vesper.w touchStore) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hwr (Or.inl h))
      have hb_ro : (b.getD (touchWords * q + touchOffsetKind) 0 == Vesper.w touchStore) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hwr (Or.inr h))
      exact .inr (.inr ⟨ha_ro, hb_ro⟩)
  · have hdisj := hslots (a.getD (touchWords * p) 0) (b.getD (touchWords * q) 0) hs
    have ha_hi := hfit (a.getD (touchWords * p) 0) _ _ hla
    have hb_hi := hfit (b.getD (touchWords * q) 0) _ _ hlb
    rcases hdisj with h | h
    · exact .inl (by dsimp only; omega)
    · exact .inr (.inl (by dsimp only; omega))

/-- Parallel fork traces whose arms pass `slots_apart` serialize to the exact same post-join
memory and observation state as both `FORK_SERIAL_MARK` / `handle = 0` inline fallback and
unsplit sequential execution (`ScopedMemory.covered` + `ScopedMemory.serializable`). -/
theorem fork_serializable (slotBase : UInt64 → Nat × Nat)
    (hslots : ∀ x y, x ≠ y → (slotBase x).2 ≤ (slotBase y).1 ∨ (slotBase y).2 ≤ (slotBase x).1)
    (hfit : ∀ s (lo hi : UInt64), lo.toNat ≤ hi.toNat → (slotBase s).1 + hi.toNat ≤ (slotBase s).2)
    (a b : Array UInt64) (fuel : Nat)
    (hsa : a.size + 3 < UInt64.size) (hsb : b.size + 3 < UInt64.size)
    (hfuel : slotsApartFuel a.size b.size ≤ fuel)
    (hapart : Vesper.«slots_apart$fuel» (m := Option) fuel a b = some true)
    (xs ys : List Op) (s t : State)
    (hleft : ∀ x ∈ xs, ∃ p, touchWords * p + touchOffsetKind < a.size ∧
      (a.getD (touchWords * p + touchOffsetLo) 0).toNat ≤
        (a.getD (touchWords * p + touchOffsetHi) 0).toNat ∧
      Allows ⟨(slotBase (a.getD (touchWords * p) 0)).1 + (a.getD (touchWords * p + touchOffsetLo) 0).toNat,
              (slotBase (a.getD (touchWords * p) 0)).1 + (a.getD (touchWords * p + touchOffsetHi) 0).toNat,
              a.getD (touchWords * p + touchOffsetKind) 0 == Vesper.w touchStore⟩ x)
    (hright : ∀ y ∈ ys, ∃ q, touchWords * q + touchOffsetKind < b.size ∧
      (b.getD (touchWords * q + touchOffsetLo) 0).toNat ≤
        (b.getD (touchWords * q + touchOffsetHi) 0).toNat ∧
      Allows ⟨(slotBase (b.getD (touchWords * q) 0)).1 + (b.getD (touchWords * q + touchOffsetLo) 0).toNat,
              (slotBase (b.getD (touchWords * q) 0)).1 + (b.getD (touchWords * q + touchOffsetHi) 0).toNat,
              b.getD (touchWords * q + touchOffsetKind) 0 == Vesper.w touchStore⟩ y)
    (trace : Schedule xs ys s t) :
    t = run false ys (run true xs s) := by
  obtain ⟨r, hr, hiff⟩ := slots_apart_iff a b fuel hsa hsb hfuel
  rw [hr] at hapart
  have hno : NoTouchConflictFrom a 0 b 0 := hiff.mp (Option.some.inj hapart)
  apply serializable trace
  intro x hx y hy
  obtain ⟨p, hp, hla, hal⟩ := hleft x hx
  obtain ⟨q, hq, hlb, har⟩ := hright y hy
  exact separate_bytes (slots_apart_separate slotBase hslots hfit a b p q hp hq hno hla hlb) hal har

end ScopeFork

end Vesper.WorkerScheduleCorrespondence
