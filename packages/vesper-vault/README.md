# Vault

`@vesper/vault` handles secret data: opaque secret scalars, key slots that are
wiped, nonce tickets for AEAD sealing, a constant-time tag comparison and
hybrid X25519MLKEM768 key establishment. Chapter 30 of the manuscript is the
design. The cipher and key-exchange primitives are those of
`@vesper/crypto` (`vesper-crypto-sys`), and their timing is that library's.

## Secret scalars

`SecU8`, `SecU32`, `SecU64` and `SecMask64` hold secret values. In an
`eff [ConstTime]` function, the compiler refuses these:

| Use of a secret | Diagnostic |
| --- | --- |
| A branch, `match` or loop bound that depends on it | `E0702` |
| A `/` or `%` on it | `E0703` |
| An index that depends on it | `E0704` |
| A public result that depends on it | `E0706` |
| A call to a function that is not `ConstTime` | `E0700` |

Outside `ConstTime`, reading a payload is `E0707`. A comparison (`ct_eq`,
`ct_lt`, `ct_is_zero`) gives a `SecMask64`, which selects with `ct_select`.
`declassify_bool` turns a mask into a `bool`; any function can call it, so it
marks where a secret becomes public rather than guarding it.

A native build also runs a verifier over each `ConstTime` function it emits. It
works on the compiler's intermediate code and refuses a branch, a memory address
or a division that depends on a secret.

A `ConstTime` function cannot read a slice, so `load_sec_u64le` and
`slot_load_sec_u64le` load words before entering one.

## Timing

`ConstTime::scope(in input, body)` runs `body` with `PSTATE.DIT` set on an
AArch64 processor with FEAT_DIT, and restores the old value. `body` cannot
suspend, raise or yield, so the mode never reaches another fiber.
`ConstTime::timing()` reports whether the mode is set.

On x86-64, the matching mode (`DOITM`) is a kernel register: the scope runs
`body` as it is, and timing is the processor's default.

## Key slots

A `SecretSlot` keeps key bytes in pages of its own, locked in RAM and left out
of core dumps where the system allows (`slot_protection` reports which). A slot
is linear: `Vault::shred` is its one exit. A shred does this, in order:

1. Zeroes the whole mapping with volatile stores and a fence.
2. Reads it back and reports the result in `ShredReceipt`.
3. Unlocks and unmaps it.
4. Zeroes the 8 KiB of stack below the call and the caller-saved registers.

The stack scrub needs 8 KiB of free stack under the caller.

## Slabs

A `SecretSlab` holds many keys of one size in one locked mapping, so that a
table of connection keys costs one mapping rather than one per key.
`slab_insert` moves a key in and gives a linear `SlabKey`. `Vault::shred_slot`
zeroes the key's place, reads it back, frees the place for the next key and
scrubs the stack and registers. `Vault::shred_slab` zeroes and unmaps the whole
slab.

A `SlabKey` is good only for the slab that gave it: `slab_read` and
`slab_load_sec_u64le` refuse it elsewhere, and `shred_slot` on another slab
uses it up, zeroes nothing and says so in the receipt. The key it named stays
until its slab is shredded. `sealer_new_from_slab` makes a sealer from a slab's
key; the sealer keeps its own locked copy, which retiring it shreds.

## Nonce tickets

`sealer_new` takes a key slot and returns an `AeadSealer`. `mint_nonce` gives
a linear `NonceTicket`, which `seal_in_place` or `burn` uses up, and stops at
the algorithm's record limit. A sealer refuses a ticket that another sealer
minted. Each sealer counts from 0, so two sealers of the same key bytes need
different epochs.

The AES-256-GCM limit is 2^24.5 records under one key (RFC 8446 §5.5), counted
for records of 2^14 bytes. The sealer refuses an AES-256-GCM record whose
associated data and plaintext are longer than that.

## Opening

`open_in_place` consumes a `CiphertextFrame` and returns a `VerifiedPlaintext`,
or an error with the unverified plaintext zeroed. `VerifiedPlaintext::release`
wipes it. `opener_open_frame` does the same in a buffer the caller owns.

## What is not guaranteed

- **No proof of constant time.** The checks above are taint rules over the
  source and the compiler's intermediate code. Nothing checks the final machine
  code or measures it on hardware, a processor may take data-dependent time for
  an instruction, and the cipher library is not checked at all.
- **Fields are not private.** The compiler lets another package read and write
  the fields of `AeadSealer`, or build a `NonceTicket` directly. The tickets
  stop accidental nonce reuse through this API, not deliberate reuse.
  `aead_seal` of `@vesper/crypto` takes any nonce.
- **Secrets are recognized by type name.** A value is secret while it is in one
  of the types above. A word loaded into a plain integer is public to the
  compiler.
- **Copies can survive a shred.** The scrub covers 8 KiB of the current stack.
  It does not cover deeper frames, other threads' or fibers' stacks,
  callee-saved or AArch64 vector registers, swap taken before a failed `mlock`,
  or hibernation images.
- **The key schedule is not in locked pages.** A sealer's expanded key is in
  the library's heap. It is zeroed when the sealer retires.
- **`VerifiedPlaintext` is not proof of verification.** Fields are not private,
  so another package can build one.
- **`SecVec` does not exist.** A slot and a slab hold bytes, and the algorithm
  is chosen at run time (`AeadKind`).

## Tests

- `tests/executable/vault-wipe` searches the process's writable memory for a
  key, before and after it is wiped, in an optimized build on Linux.
- `tests/executable/vault-ct` checks the secret operations, the tag
  comparison, the scope, the slot, the slab and the tickets.
- `tests/fixtures/vault_secrets` holds packages the compiler refuses, such as a
  branch or an index on a secret.
