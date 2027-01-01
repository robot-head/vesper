import NativeTrailerExtract
open Vesper
namespace NativeTrailerProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem word_valid (r : Reader) (req : Array UInt8)
    (nowrap : ¬r.pos + 8 < r.pos) (bounds : ¬r.pos + 8 > req.size.toUInt64) :
    «Reader::word» r req = («le_word_at» req r.pos, {r with pos := r.pos+8}) := by
  simp [«Reader::word», nowrap, bounds]

theorem word_wrap (r : Reader) (req : Array UInt8) (wrap : r.pos + 8 < r.pos) :
    «Reader::word» r req = (0, {r with bad := true}) := by
  simp [«Reader::word», wrap]

theorem word_short (r : Reader) (req : Array UInt8)
    (nowrap : ¬r.pos + 8 < r.pos) (bounds : r.pos + 8 > req.size.toUInt64) :
    «Reader::word» r req = (0, {r with bad := true}) := by
  simp [«Reader::word», nowrap, bounds]

theorem le_word_valid (req : Array UInt8) (pos : UInt64)
    (h : pos.toNat + 8 ≤ req.size) :
    «le_word_at» req pos = (ByteArray.mk (req.extract pos.toNat (pos.toNat+8))).toUInt64LE! := by
  simp [«le_word_at», h]

theorem span_valid (r after : Reader) (req : Array UInt8) (len : UInt64)
    (hword : «Reader::word» r req = (len, after))
    (nowrap : ¬after.pos + len < after.pos)
    (bounds : ¬after.pos + len > req.size.toUInt64) :
    «Reader::span» r req = ((after.pos, after.pos+len), {after with pos := after.pos+len}) := by
  simp [«Reader::span», hword, nowrap, bounds]

theorem span_wrap (r after : Reader) (req : Array UInt8) (len : UInt64)
    (hword : «Reader::word» r req = (len, after))
    (wrap : after.pos + len < after.pos) :
    «Reader::span» r req = ((0,0), {after with bad := true}) := by
  simp [«Reader::span», hword, wrap]

theorem span_short (r after : Reader) (req : Array UInt8) (len : UInt64)
    (hword : «Reader::word» r req = (len, after))
    (nowrap : ¬after.pos + len < after.pos)
    (bounds : after.pos + len > req.size.toUInt64) :
    «Reader::span» r req = ((0,0), {after with bad := true}) := by
  simp [«Reader::span», hword, nowrap, bounds]

theorem wide_entry_prefix (n : Nat) (i bound a b c count lo hi : UInt64)
    (r r1 r2 r3 r4 r5 : Reader) (req : Array UInt8)
    (hs : «Reader::span» r req = ((lo,hi),r1))
    (ha : «Reader::word» r1 req = (a,r2))
    (hb : «Reader::word» r2 req = (b,r3))
    (hc : «Reader::word» r3 req = (c,r4))
    (hp : «Reader::word» r4 req = (count,r5)) :
    «$block_skip_wide_entries_2$fuel» (m := Option) (n+1) i bound r req =
      «$block_skip_wide_entries_4$fuel» (m := Option) n 0 count i bound r5 req := by
  simp only [«$block_skip_wide_entries_2$fuel», hs, ha, hb, hc, hp]

theorem stats_publish (n : Nat) (r : Reader) (found : Trailers) (req : Array UInt8) :
    «$block_trailers_24$fuel» (m := Option) (n+1) r found req =
      «$block_trailers_26$fuel» (m := Option) n r {found with alloc_stats := true} req := by rfl

theorem layout_publish (n : Nat) (r after : Reader) (found : Trailers) (req : Array UInt8)
    (lo hi : UInt64) (hs : «Reader::span» r req = ((lo,hi),after)) :
    «$block_trailers_27$fuel» (m := Option) (n+1) r found req =
      «$block_trailers_29$fuel» (m := Option) n after {found with layout_start := lo, layout_end := hi} req := by
  simp only [«$block_trailers_27$fuel», hs]

theorem assembly_publish (n : Nat) (r after : Reader) (found : Trailers) (req : Array UInt8)
    (lo hi : UInt64) (hs : «Reader::span» r req = ((lo,hi),after)) :
    «$block_trailers_30$fuel» (m := Option) (n+1) r found req =
      «$block_trailers_32$fuel» (m := Option) n after {found with assembly_start := lo, assembly_end := hi} req := by
  simp only [«$block_trailers_30$fuel», hs]

theorem verifier_publish (n : Nat) (r after : Reader) (found : Trailers) (req : Array UInt8)
    (lo hi : UInt64) (hs : «Reader::span» r req = ((lo,hi),after)) :
    «$block_trailers_33$fuel» (m := Option) (n+1) r found req =
      «$block_trailers_35$fuel» (m := Option) n after {found with verifier_start := lo, verifier_end := hi} req := by
  simp only [«$block_trailers_33$fuel», hs]

theorem wide_param_success (n : Nat) (j limit i bound ptr load : UInt64)
    (r r1 r2 : Reader) (req : Array UInt8)
    (hp : «Reader::word» r req = (ptr,r1))
    (hl : «Reader::word» r1 req = (load,r2))
    (good : r2.bad = false) :
    «$block_skip_wide_entries_5$fuel» (m := Option) (n+4) j limit i bound r req =
      «$block_skip_wide_entries_4$fuel» (m := Option) n (j+1) limit i bound r2 req := by
  simp only [«$block_skip_wide_entries_5$fuel», hp, hl, good, Bool.false_eq_true, ite_false,
    «$block_skip_wide_entries_8$fuel», «$block_skip_wide_entries_9$fuel», «$block_skip_wide_entries_11$fuel»]

theorem wide_param_bad (n : Nat) (j limit i bound ptr load : UInt64)
    (r r1 r2 : Reader) (req : Array UInt8)
    (hp : «Reader::word» r req = (ptr,r1))
    (hl : «Reader::word» r1 req = (load,r2))
    (bad : r2.bad = true) :
    «$block_skip_wide_entries_5$fuel» (m := Option) (n+2) j limit i bound r req =
      some (false,r2) := by
  simp only [«$block_skip_wide_entries_5$fuel», hp, hl, bad, ite_true, «$block_skip_wide_entries_7$fuel»]
  rfl

theorem unknown_tag_retains (n : Nat) (found : Trailers) (req : Array UInt8) :
    «$block_trailers_34$fuel» (m := Option) (n+2) found req = some found := by rfl
#print axioms word_valid
#print axioms word_wrap
#print axioms word_short
#print axioms le_word_valid
#print axioms span_valid
#print axioms span_wrap
#print axioms span_short
#print axioms wide_entry_prefix
#print axioms stats_publish
#print axioms layout_publish
#print axioms assembly_publish
#print axioms verifier_publish
#print axioms wide_param_success
#print axioms wide_param_bad
#print axioms unknown_tag_retains
end NativeTrailerProof
