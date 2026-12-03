namespace FlatTableInsert
open Vesper
private def tombstone : UInt64 := 18446744073709551615

-- Once probing chooses its slot, lookup follows the encoded dense index.
-- The empty and tombstone words never address the dense arrays.
def bindingAt (keys : Array K) (vals : Array V) (hashes slots : Array UInt64)
    (probe : Nat) : Option (K × V × UInt64) := do
  let encoded ← slots[probe]?
  if encoded = 0 ∨ encoded = tombstone then none else
    let e := (decode_entry encoded).toNat
    return (← keys[e]?, ← vals[e]?, ← hashes[e]?)

-- On the existing-key branch the receiver is the cell selected by try_get_mut.
-- The affine swap returns the pre-state binding and leaves the input in the cell.
theorem replace_readback (oldValue value : V) :
    replace_value oldValue value = (some oldValue, value) := by rfl

-- These two operations are taken from the production insertion path. Each
-- pre-existing live slot retains its binding; the chosen probe reads back
-- the new key, its owned value and hash. No comparison on V is required.
theorem insert_readback (keys : Array K) (vals : Array V) (hashes slots : Array UInt64)
    (key : K) (val : V) (hash probe : UInt64)
    (alignedValues : vals.size = keys.size) (alignedHashes : hashes.size = keys.size)
    (room : keys.size + 2 < UInt64.size) (valid : probe.toNat < slots.size) :
    let (e, keys', vals', hashes') := append_entry keys vals hashes key val hash
    let (_, slots') := write_slot slots probe (encode_entry e)
    bindingAt keys' vals' hashes' slots' probe.toNat = some (key, val, hash) ∧
      ∀ j id, j ≠ probe.toNat → slots[j]? = some id → (id - 1).toNat < keys.size →
        bindingAt keys' vals' hashes' slots' j = bindingAt keys vals hashes slots j := by
  have entry : keys.size.toUInt64.toNat = keys.size := Nat.mod_eq_of_lt (by change keys.size < UInt64.size; omega)
  have encoded : (keys.size.toUInt64 + 1).toNat = keys.size + 1 := by
    simp [UInt64.toNat_add, entry, Nat.mod_eq_of_lt (by omega : keys.size + 1 < UInt64.size)]
  have nonempty : keys.size.toUInt64 + 1 ≠ 0 := by
    intro h; rw [h] at encoded; simp at encoded
  have live : keys.size.toUInt64 + 1 ≠ tombstone := by
    intro h; rw [h] at encoded; simp [tombstone, UInt64.size] at encoded room; omega
  dsimp only [append_entry, write_slot, encode_entry]
  constructor
  · have newValue : (vals.push val)[keys.size]? = some val :=
      alignedValues ▸ Array.getElem?_push_size
    have newHash : (hashes.push hash)[keys.size]? = some hash :=
      alignedHashes ▸ Array.getElem?_push_size
    simp [bindingAt, decode_entry, Array.getElem?_setIfInBounds_self_of_lt valid, nonempty, live,
      entry, newValue, newHash]
  · intro j id apart before allocated
    have keyFrame : (keys.push key)[(id - 1).toNat]? = keys[(id - 1).toNat]? := by
      simp [Array.getElem?_push, Nat.ne_of_lt allocated]
    have valueFrame : (vals.push val)[(id - 1).toNat]? = vals[(id - 1).toNat]? := by
      simp [Array.getElem?_push, alignedValues, Nat.ne_of_lt allocated]
    have hashFrame : (hashes.push hash)[(id - 1).toNat]? = hashes[(id - 1).toNat]? := by
      simp [Array.getElem?_push, alignedHashes, Nat.ne_of_lt allocated]
    simp [bindingAt, decode_entry, Array.getElem?_setIfInBounds_ne (Ne.symm apart), before,
      keyFrame, valueFrame, hashFrame]

end FlatTableInsert
