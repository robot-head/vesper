# DWARF frame-size encoding and decoding

The native backend emits unsigned LEB128 operands for call-frame
instructions in `packages/vesper-native-backend/src/dwarf.ves`.
The `frame_size` reader recognizes the initial CFA allocation in
the generated program. The x86-64 initial CFA accounts for the
caller's eight-byte return address, while AArch64 uses zero.

## Scope

The source correspondence checks the actual compiler-emitted
fuelled definitions, with no replacements for source functions.

- `low_nat`, `cont_nat`, and `shr_nat` establish the numerical
  low-seven-bit payload, continuation-bit byte, and divide-by-128
  shift, including the actual rotate-and-mask shift implementation.
- `emit_loop` and `encoded_exact` relate the compiler-emitted loop
  and full entry to a finite digit model. The full entry uses fuel
  `extra + 31`; it preserves the entire input byte buffer and
  appends the digit array for any unsigned 64-bit value.
- `digits_value`, `encoded_value`, and `digits_length` give
  exact numeric reconstruction and a nonempty array of at most ten
  bytes for that full entry.
- `read_loop` relates the emitted decoder loop to its finite
  per-byte transition model for natural equation
  `index.toNat + remaining = bound.toNat` at fuel
  `extra + 11 + 9 * remaining`. Its model accounts for the
  continuation bit, shifted payload accumulation, the final-byte
  admissibility check, and the ABI-dependent terminal result.
- `entry_scan` covers the emitted entry through one valid initial
  advance instruction and a direct CFA-offset opcode, at fuel
  `extra + 24 + 9 * remaining`, under the stated bound and opcode
  premises. `advance_lengths` classifies every first advance byte.
- `frame_one_byte` connects the full reader to the encoder's
  low byte for arbitrary CFA values below 128, with a primary
  advance byte 65 and the CFA-offset opcode. `terminal_arm`,
  `terminal_x86`, and `rejects_too_large` characterize both ABI
  terminal cases and reject a final-byte value above one at shift
  63.

The decoder model uses actual machine-width shift and bitwise
transitions. This is not a mathematical all-input, multi-byte
encoder/decoder round-trip theorem. A direct initial allocation
without the probing register prelude is the premise of the general
entry theorem. Concrete controls cover a multi-byte value, maximum
64-bit CFA, a register prelude, a truncated program, and an
overlarge tenth byte. The proof does not establish complete
unwind, emitted switch-image, object-layout or memory safety.

## Replay

Use the repository-pinned Vesper and Lean 4.37.1. Copy the complete
declarations below from `packages/vesper-native-backend/src/dwarf.ves`
into `frameSize.ves` in a scratch directory. No imports or alternate
implementations are required.

```vesper
const DW_CFA_ADVANCE_LOC: u8 = 0x40;

const DW_CFA_OFFSET: u8 = 0x80;

const DW_CFA_ADVANCE_LOC1: u8 = 0x02;

const DW_CFA_ADVANCE_LOC2: u8 = 0x03;

const DW_CFA_ADVANCE_LOC4: u8 = 0x04;

const DW_CFA_DEF_CFA_REGISTER: u8 = 0x0d;

const DW_CFA_DEF_CFA_OFFSET: u8 = 0x0e;

const CFA_REGISTER_RULE_BYTES: u64 = 2;

const RETURN_ADDRESS_BYTES: u64 = 8;

const ULEB_PAYLOAD_SHIFT: u32 = 7;

const ULEB_PAYLOAD_MASK: u64 = 0x7f;

const ULEB_CONTINUE: u8 = 0x80;

const ADVANCE_LOC2_BYTES: u64 = 2;

const ADVANCE_LOC4_BYTES: u64 = 4;

const LAST_ULEB_SHIFT: u32 = 63;

fn push_uleb(inout buf: ChunkSeq[u8], value: u64) {
    let mut rest = value;
    loop {
        let low = wrapping_u8(rest & ULEB_PAYLOAD_MASK);
        rest = wrapping_shr_u64(rest, ULEB_PAYLOAD_SHIFT);
        if rest == 0 {
            buf.push(low);
            return;
        }
        buf.push(low | ULEB_CONTINUE);
    }
}

fn advance_bytes(advance: u8) -> Option[u64] {
    if advance > DW_CFA_ADVANCE_LOC && advance < DW_CFA_OFFSET {
        return Option::Some(1);
    }
    match advance {
        DW_CFA_ADVANCE_LOC1 => Option::Some(1 +% 1),
        DW_CFA_ADVANCE_LOC2 => Option::Some(1 +% ADVANCE_LOC2_BYTES),
        DW_CFA_ADVANCE_LOC4 => Option::Some(1 +% ADVANCE_LOC4_BYTES),
        _ => Option::None,
    }
}

pub fn frame_size(in program: Slice[u8], aarch64: bool) -> Option[u64] {
    if program.is_empty() {
        return Option::Some(0);
    }
    // A probed x86-64 frame first names the register that holds the CFA while
    // RSP walks the pages, then RSP again, ahead of the allocation.
    let mut at: u64 = 0;
    let mut opcode = match advance_bytes(byte_at(in program, at)) {
        Option::Some(bytes) => bytes,
        Option::None => return Option::None,
    };
    while opcode < program.len()
        && byte_at(in program, opcode) == DW_CFA_DEF_CFA_REGISTER decreases program.len() -% opcode
    {
        at = opcode +% CFA_REGISTER_RULE_BYTES;
        opcode = match advance_bytes(byte_at(in program, at)) {
            Option::Some(bytes) => at +% bytes,
            Option::None => return Option::None,
        };
    }
    if byte_at(in program, opcode) != DW_CFA_DEF_CFA_OFFSET {
        return Option::None;
    }
    let mut cfa: u64 = 0;
    let mut shift: u32 = 0;
    for i in (opcode +% 1)..program.len() {
        let byte = byte_at(in program, i);
        if shift == LAST_ULEB_SHIFT && byte > 1 {
            return Option::None;
        }
        cfa = cfa | wrapping_shl_u64(widen_u64(byte) & ULEB_PAYLOAD_MASK, shift);
        if (byte & ULEB_CONTINUE) == 0 {
            let initial = if aarch64 { 0 } else { RETURN_ADDRESS_BYTES };
            if cfa < initial {
                return Option::None;
            }
            return Option::Some(cfa -% initial);
        }
        shift = shift +% ULEB_PAYLOAD_SHIFT;
    }
    Option::None
}

fn byte_at(in bytes: Slice[u8], at: u64) -> u8 {
    match bytes.try_get(at) {
        Option::Some(byte) => byte,
        Option::None => 0,
    }
}
```

Run from that directory:

```text
vesper check frameSize.ves
vesper emit frameSize.ves --emit lean -o FrameSizeExtract.lean
vesper emit frameSize.ves --emit lean --no-opt -o FrameNoOpt.lean
lean -o FrameSizeExtract.olean FrameSizeExtract.lean
```

The two emitted files must be byte-identical. Copy
`DwarfFrameSize.lean` into the scratch directory, set
`LEAN_PATH` to that directory, and run `lean DwarfFrameSize.lean`.
The fourteen theorem axiom reports must contain only the standard
axioms `propext`, `Classical.choice` and `Quot.sound` (or a subset),
and never `sorryAx` or generated native-check assumptions.

The following concrete controls independently check the actual
fuelled emitted definitions in the kernel:

```lean
import FrameSizeExtract
open Vesper
theorem encode128 :
    «push_uleb$fuel» (m := Option) 31 #[9] 128 = some ((),#[9,128,1]) := by decide
theorem frame128_arm :
    «frame_size$fuel» (m := Option) 200 #[65,14,128,1] true = some (some 128) := by decide
theorem frame128_x86 :
    «frame_size$fuel» (m := Option) 200 #[65,14,128,1] false = some (some 120) := by decide
theorem frame_small_x86 :
    «frame_size$fuel» (m := Option) 200 #[65,14,7] false = some Option.none := by decide
theorem frame_probe :
    «frame_size$fuel» (m := Option) 200 #[65,13,7,65,14,16] false = some (some 8) := by decide
theorem frame_max :
    «frame_size$fuel» (m := Option) 200 #[65,14,255,255,255,255,255,255,255,255,255,1] true = some (some 18446744073709551615) := by decide
theorem bad_tenth :
    «frame_size$fuel» (m := Option) 200 #[65,14,128,128,128,128,128,128,128,128,128,2] true = some Option.none := by decide
theorem truncated :
    «frame_size$fuel» (m := Option) 200 #[65,14,128] true = some Option.none := by decide
theorem advance3 : advance_bytes 3 = some 3 := by decide
```

For negative controls, check and emit each independently altered
source and compile its own emitted Lean module. The unchanged
general proof must reject each altered module. In a separate
witness file, check the changed expected result with `decide`.

| Source mutation | Altered result |
| --- | --- |
| Emit `low` instead of `low \| ULEB_CONTINUE` in the continuation branch | Encoding 128 with prefix 9 yields bytes 9, 0, 1 |
| Shift encoder rest by 8 rather than 7 | Encoding 128 with prefix 9 yields bytes 9, 0 |
| Change `RETURN_ADDRESS_BYTES` from 8 to 0 | x86 frame 128 result is 128 instead of 120 |
| Reject byte greater than 2 rather than 1 at shift 63 | The bad tenth-byte fixture returns 0 instead of rejection |
| Change `ADVANCE_LOC2_BYTES` from 2 to 1 | Advance byte 3 has length 2 instead of 3 |
