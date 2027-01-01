# Chapter 1 item 24: reference guest scalar Hash word semantics

Part of [the Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof covers the actual `hash_word` leaf in
`tools/ddc-path-b/guest/src/word.ves`, whose operation is
(offset+word)·prime modulo 2^64. The exact constants are
14695981039346656037 and 1099511628211.

The odd multiplier has modular inverse 14886173955864302971;
the additive offset has inverse 3750763034362895579.
The proof constructs the mathematical inverse, verifies both
word round-trip directions and shows every output word has one
unique input word. Hashing an input increment changes the result
by that increment times the prime in UInt64 arithmetic.

For every k≤64 the low-k-bit residues of the actual emitted
hashes are equal if and only if the original low-k-bit residues
are equal. This is an exact mathematical property of this affine
word permutation, not a cryptographic property. In particular,
it does not guarantee distinct hashes for truncated buckets,
multiword or converted inputs, randomness, mixing quality,
collision resistance or security.

## Actual source boundary

The current reference translator's `core/src/abi.ves` delegates
`v_hash` to `word::hash_word` and `core/src/methods.ves` selects
that hook for scalar `hash` methods. The primary prelude
`packages/vesper-std/core/preludes/builtin_traits.ves` defines
the identical modular mix, and the u64 scalar conformance
generator invokes it with the offset. The actual typed primary
probe checks the u64 trait function and method; it does not
establish arbitrary typed-source extraction or generated C ABI
equivalence.

## Replay inputs and expected results

Use the official Vesper `bootstrap-vesper-4` x86_64 Linux executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input includes the complete original declarations
of HASH_OFFSET, HASH_PRIME and `pub fn hash_word` from
`tools/ddc-path-b/guest/src/word.ves`, without the other functions.
Expected source diagnostics are empty, optimized/nonoptimized Lean
output byte-identical. Compile module `GuestWordHashExtract`
on the same module path as `DdcGuestWordHashProof.lean`.
The theorem and concrete suite expects kernel acceptance with
only standard Lean axioms.

The actual primary probe `DdcGuestWordHashControl.probe` is appended
verbatim to that source. For 16 boundary words and a fixed sequence
of 4,096 xorshift values it checks the emitted-source leaf against
independently widened u128 arithmetic, primary typed
`Hash::hash`, primary typed `x.hash()`, and modular inverse
round-trip. Evaluator and native expect 42 with 16448 comparisons.
The concrete emitted suite also checks low-bit residue equality
and distinctness across every k from 0 to64.

Independent source mutations change the offset, odd multiplier,
even multiplier, XOR instead of addition, subtraction, or omit
multiplication of the input. Each changed source expects check,
emission and Lean compile; the unchanged matching concrete actual
witness expects rejection.
