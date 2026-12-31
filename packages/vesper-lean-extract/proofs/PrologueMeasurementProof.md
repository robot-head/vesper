# Actual machine prologue accounting: x86-64 and AArch64

The proof connects the production prologue measurement to machine objects emitted from a checked Vesper source. This is a Chapter 1 frame/accounting boundary ([tracking issue](https://github.com/robot-head/vesper/issues/7802)), not arbitrary ISA execution, unwind decoding or foreign stack lifetime.

## Source and premises

- `packages/vesper-prologue/src/lib.ves` is the shared prologue measurer used by backend verification and documentation. The extraction retains the entire source prefix before the RISC-V implementation, unchanged. It includes actual byte packing and bounded reads, x86-64 stack/record/store/probe recognition, AArch64 word/record/clobber/subtraction and x16 tracking.
- `packages/vesper-backend-checks/src/stack.ves` imports these functions, selects the target, computes `frame_bytes` as the sum of the four measured fields and refuses a measured total below the supplied minimum. The caller is not extracted; the native fixture computes the same four-field sum over actual complete machine function bodies.

Interpretation requires correct function boundaries, code word pool and length, nonwrapping indices, a valid backing and an actual machine ABI. Unrecognized stack changes are outside the measured prologue. The proof does not derive these premises from arbitrary compiler lowering. The AArch64 symbolic scan covers a finite sublanguage of the actual implementation rather than general decoder completeness.

## Kernel statements

- `byte_shape`, `byte_outside`: actual packed word read, little-endian offset/mask and rejection outside supplied function length. Missing raw words follow the actual zero default.
- `sat32_nat`: actual saturation equals the minimum of the natural sum and 2^32-1 when unsigned addition does not wrap.
- `arm_stop`, `arm_record`, `arm_records`, `arm_all_records`: actual finite scan advances one word on each decoded FP/LR preindex frame record, accumulates 16 bytes by saturating update and terminates at word count. Covers arbitrary finite runs of the specified decoded records under the word-read premise, including zero words. `arm_all_records` uses the actual extracted entry and its initial state and word bound.
- `arm_movz5000`, `arm_x16_commit`, `arm_x16_stale`, `arm_x16_too_big`: actual states for MOVZ #5000, recognized register-mediated subtraction with known unsigned 32-bit value, clearing the authorization to reuse x16, and stop unchanged if unknown or too large.
- `x86_sub8`, `x86_negative8`, `x86_sub32`, `x86_negative32`: exact finite transitions for the subtraction prefix when enough bytes remain, sign guard and correct next byte position for accepted immediate, unchanged measured accumulator on sign-bit rejection. Takes actual byte/word reads as premises and preserves continuation fuel.

The concrete statements cover the actual emitted pack and decoder, six machine-code prefixes, framing/clobber accounting, signed and truncated immediates, looped probe recognition and corruption, saturated totals, x16 stale/unknown/MOVK, shifted immediate, partial word and nonmatching instruction. The concrete fuel is named `replayFuel` and reductions use `decide +kernel`. The axiom audit admits only standard axioms.

## Native replay

The dedicated AXL task `aspect manuscript prologue-replay -- LEAN VESPER READELF` extracts the actual source prefix, invokes the Vesper emitter and Lean kernel, checks the axiom reports, generates the stack sample and emits x86-64/AArch64 ELF objects. For the bootstrap-4 compiler and Lean 4.37.1, use GNU readelf on Linux x86-64. The task verifies the expected exact prefixes at named symbol addresses, parses the complete function bytes from the ELF section, collects independent first CFA offsets and measures all six complete bodies in one packed word pool with distinct offsets. AArch64 object code is measured by the decoder on x86-64, not executed.

The source fixture computes the sum of eight words in a local `ChunkSeq`. Its expected native return is 42. The machine decoder expects the following first CFA offsets for the pinned compiler:

| Architecture | Function | Four-field stack charge |
|---|---|---:|
| x86-64 | generated Option.unwrap_or helper | 48 |
| x86-64 | main | 32 |
| x86-64 | stack_sample | 1136 |
| AArch64 | generated Option.unwrap_or helper | 32 |
| AArch64 | main | 144 |
| AArch64 | stack_sample | 1216 |

The x86-64 immediate subtracts 40, 24 and 1128 bytes respectively; the return address contributes another 8 bytes. The AArch64 first instruction words encode immediate subtraction 32, 144 and 1216 with no stack return-address push. The separate DWARF CFA offset provides an independent measurement for these concrete functions; this is not a proof of arbitrary unwind plans or debug metadata.

The task independently checks the concrete decoder fixtures in evaluator, JIT and native executions. Expected returned value is 42. It also compiles each isolated decoder source variation and checks that its actual kernel observation differs from the intended vector and equals the altered witness. The identical native fixture must reject the variation at the specified control:

| Variation | Named control | Original four fields | Changed four fields | Fixture return |
|---|---|---|---|---:|
| Accept negative imm8 sign boundary | x_imm8_negative | 8,0,0,0 | 8,0,0,128 | 9 |
| Accept negative imm32 sign boundary | x_imm32_negative | 8,0,0,0 | 8,0,0,2147483648 | 12 |
| Alter probe fixed head | x_loop_probe | 8,0,0,32 | 8,0,0,0 | 14 |
| Retain stale x16 after subtraction | a_x16_stale | 0,0,0,5000 | 0,0,0,10000 | 20 |
| Halve preindex pair scale | a_frame | 0,16,32,64 | 0,16,24,64 | 17 |
| Lose unaffected MOVK bits | a_x16_movk | 0,0,0,43981 | 0,0,0,0 | 23 |

The task is standalone evidence; the manuscript gate, production implementation and CI remain separate. These statements certify the indicated concrete and finite projected pieces only.
