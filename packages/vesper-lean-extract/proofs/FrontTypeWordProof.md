# Chapter 1: front-end type word and cast admission classifiers

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns the actual pure type token classifiers
in `packages/vesper-front/src/words.ves`.

For every u8 word rank, `is_primitive_word` admits exactly 30..44;
`is_float_kind_word` admits 40 and 41; `is_argument_word`
admits the primitive range plus the wire-type rank 56.
For every u8 rank and lossless flag, the actual cast target
classifier admits exactly integer ranks 30..39 and 43/44,
plus float ranks 40/41 only when lossless. Thus an admitted
nonlossless target is also admitted for lossless casts, and
the additional lossless targets are exactly the two floats.
Every admitted cast target is primitive. Boolean rank 42 and
wire rank 56 are argument words but not cast target words;
u128/i128 ranks 43/44 are admitted for both flag values.

The actual `wire_spelling` test on arbitrary u64 packed words
equals membership in the six exact little-endian five-byte
spellings u16le, u32le, u64le, u16be, u32be, u64be. The
arithmetic specification packs literal ASCII byte ranks with
powers of 256. Every matching word is less than 2^40, and
actual `lower_word_of` routes it to wire rank 56 (argument
word, not cast target). The theorem for lower_word_of is
only the positive wire route; the independent typed controls
also test nonwire words. No general lexing, caller length
admission, full identifier table, parser cast expression,
type correctness or conversion safety theorem is asserted.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch source comprises the exact original definitions
of is_float_kind_word, is_primitive_word, is_argument_word,
is_cast_target_word, the six U16LE_WORD/U32LE_WORD/U64LE_WORD/
U16BE_WORD/U32BE_WORD/U64BE_WORD constants, w_wire_type,
wire_spelling, w_mod, w_sys and lower_word_of. The emitted module
FrontTypeWordExtract is imported by FrontTypeWordProof.
Source checking expects empty diagnostics. Kernel acceptance
and standard axioms are expected.

Append FrontTypeWordControl.probe to the exact source.
All 256 word ranks are compared for both cast flags and three
other classifiers. Actual wire recognition and wire tag routing
are compared to independently decoded packed ASCII bytes, with
all six spellings, single-bit mutations, and deterministic
full-width and low-five-byte words. Evaluator and native expect42
after 18156 component comparisons.

Eight independent source substitutions omit a float/wide/ wire
word, admit an inadmissible boolean or float cast, omit a wire
spelling, change its token rank or break its lower-word route.
Each changed source expects empty diagnostics, changed emission,
kernel module compilation and rejection of an unchanged concrete
witness. No symbolic mutant replay or actual cast runtime claim.
