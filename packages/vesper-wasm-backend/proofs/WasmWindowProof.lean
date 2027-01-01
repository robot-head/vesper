import WasmWindowExtract
open Vesper
namespace WasmWindowProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem global_state (b : Builder) (init : Int64) :
    («Builder::global» b init).2 = {b with globals := b.globals.push {ty := 126, init := init}} := by rfl

theorem global_index (b : Builder) (init : Int64) :
    («Builder::global» b init).1 =
      UInt32.ofInt (Int.ofNat (((b.globals.push {ty := 126, init := init}).size.toUInt64 - 1).toNat)) := by rfl

theorem end_address (b : Builder) :
    «Builder::data_end» b = (b.data_start + aligned_data_len b.data.size.toUInt64) + b.gap := by rfl

theorem packed_address (b : Builder) :
    «Builder::packed_data_address» b = (b.data_start + b.data.size.toUInt64) + b.gap := by rfl

theorem gap_after_align (n : Nat) (b aligned : Builder) (bytes : UInt64)
    (ha : «Builder::align_data$fuel» (m := Option) n b = some ((),aligned)) :
    «Builder::reserve_gap$fuel» (m := Option) (n+1) b bytes =
      some («Builder::data_end» {b with data := aligned.data},
        {b with data := aligned.data, gap_at := aligned.data.size.toUInt64, gap := bytes}) := by
  simp only [«Builder::reserve_gap$fuel», ha, option_bind_some]
  rfl

theorem ret_global_step (n : Nat) (b : Builder) (h : Host) (workers : UInt64) (wide : Bool) :
    «$block_abi_window_1$fuel» (m := Option) (n+1) workers b h wide =
      «$block_abi_window_3$fuel» (m := Option) n workers
        («Builder::global» b (Int64.ofInt (Int.ofNat h.ret_area.toNat))).2
        {h with ret_global := («Builder::global» b (Int64.ofInt (Int.ofNat h.ret_area.toNat))).1} wide := by
  rw [global_state]
  rfl

theorem no_wide_gap (n : Nat) (b : Builder) (h : Host) (workers : UInt64) :
    «$block_abi_window_3$fuel» (m := Option) (n+2) workers b h false = some ((),h,b) := by rfl

theorem wide_gap (n : Nat) (b after : Builder) (h : Host) (workers base : UInt64)
    (hr : «Builder::reserve_gap$fuel» (m := Option) n b (workers*112) = some (base,after)) :
    «$block_abi_window_6$fuel» (m := Option) (n+1) workers b h =
      let appended := «Builder::global» after (Int64.ofInt (Int.ofNat (base+workers*112).toNat))
      let host := {h with worker_returns := base, abi_base := base+workers*112, abi_top := appended.1}
      if workers ≠ 0 then
        «$block_abi_window_8$fuel» (m := Option) n appended.2 host
      else «$block_abi_window_9$fuel» (m := Option) n appended.2 host := by
  simp only [«$block_abi_window_6$fuel», hr, option_bind_some]
  rw [global_state]
  by_cases hu : workers = 0 <;> simp [hu]

theorem worker_globals (n : Nat) (b : Builder) (h : Host) :
    «$block_abi_window_8$fuel» (m := Option) (n+2) b h =
      let lo := «Builder::global» b 4096
      let hi := «Builder::global» lo.2 (Int64.ofInt (Int.ofNat h.worker_returns.toNat))
      some ((), {h with abi_lo_global := lo.1, mirror_end_global := hi.1}, hi.2) := by
  rfl

theorem single_narrow (n : Nat) (b : Builder) (h : Host) (hw : b.workers = 0) :
    «abi_window$fuel» (m := Option) (n+5) h b false = some ((),h,b) := by
  simp [«abi_window$fuel», «Builder::worker_count», hw]

theorem worker_records_disjoint (base workers i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ workers) :
    base+(i-1)*112+112 ≤ base+(j-1)*112 ∧
      base+(j-1)*112+112 ≤ base+workers*112 := by omega

theorem worker_record_inside (base workers i : Nat) (hi : 1 ≤ i) (hw : i ≤ workers) :
    base ≤ base+(i-1)*112 ∧ base+(i-1)*112+112 ≤ base+workers*112 := by omega
#print axioms global_state
#print axioms global_index
#print axioms end_address
#print axioms packed_address
#print axioms gap_after_align
#print axioms ret_global_step
#print axioms no_wide_gap
#print axioms wide_gap
#print axioms worker_globals
#print axioms single_narrow
#print axioms worker_records_disjoint
#print axioms worker_record_inside
end WasmWindowProof
