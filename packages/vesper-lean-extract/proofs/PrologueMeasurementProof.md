# Actual machine prologue accounting: x86-64 and AArch64

Chapter 1 gaps 5 and 10, refs #7802. This source-backed evidence ties the production prologue measurement to actual machine objects generated from a checked Vesper source. It does not prove arbitrary ISA execution, unwind decoding or foreign stack lifetime.

## Source and scope

Base `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.
- `packages/vesper-prologue/src/lib.ves` blob `6af4757044e5335ee86c588aa5120c778cc51ea5`: actual shared prologue measurer used by backend verifier and docs. Keep the complete prefix before RISC-V, unchanged; this includes actual byte packing and bounded reads, x86-64 stack/record/store/probe recognition, AArch64 word/record/clobber/subtraction and x16 tracking.
- `packages/vesper-backend-checks/src/stack.ves` blob `ddb54b66e617c41dbdcff06bf6f1c1400977072e`: actual caller imports these functions, selects target, computes `frame_bytes` as the sum of four measured fields and rejects measured total below its supplied minimum. The caller is not extracted here; the native check below computes that same four-field sum on actual symbol bodies.

Interpretation requires correct function boundaries, code word pool and length, nonwrapping indices, correct underlying code, no unknown or unrecognized stack changes before/after the recognized prefix, and an actual machine ABI. No proof of these premises from arbitrary compiler lowering is claimed. AArch64 symbolic scan below is a finite sublanguage of the production loop, not a general decoder completeness result. AArch64 object code is measured on x86-64 and not executed.

## Kernel proof

15 symbolic statements, all ordinary standard axioms:
- `byte_shape`, `byte_outside`: exact actual packed word read, little-endian offset/mask and rejection outside supplied function length. Missing raw pool words follow actual zero default; valid backing is a premise.
- `sat32_nat`: actual saturation equals min of natural sum and 2^32-1 when unsigned addition does not wrap.
- `arm_stop`, `arm_record`, `arm_records`, `arm_all_records`: actual finite scan advances one word on each decoded FP/LR preindex frame record, accumulates 16 bytes by saturating update and terminates at word count. Covers arbitrary finite run of the specified decoded records under explicit word-read premise, including zero words. `arm_all_records` uses the actual extracted entry and its initial state/word bound.
- `arm_movz5000`, `arm_x16_commit`, `arm_x16_stale`, `arm_x16_too_big`: actual finite states for MOVZ #5000, recognized register-mediated subtraction with known unsigned 32-bit value, clearing the authorization to reuse x16, and stop unchanged if unknown or too large.
- `x86_sub8`, `x86_negative8`, `x86_sub32`, `x86_negative32`: actual finite transitions for exact subtraction prefix and enough bytes, sign guard and correct next byte position for accepted immediate, unchanged measured accumulator on sign-bit rejection. The proof takes the actual byte or word read values as premises and preserves the continuation fuel. Does not independently establish every immediate encoding or arbitrary mixed prefix.

25 concrete statements use the actual emitted pack and decoder through `m := Option` finite fuel, including six real compiler-emitted prefixes, framing and clobber accounting, signed and truncated immediates, looped probe recognition and corruption, saturated totals, AArch64 x16 stale/unknown/MOVK, shifted immediate, partial word and nonmatching instruction. `decide +kernel`, not native proof axioms. All 40 statements print only `propext`, `Classical.choice`, `Quot.sound`.

## Exact replay

Official bootstrap-4 Vesper source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`; Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`. From the pinned base:
```python
from pathlib import Path
s = Path("packages/vesper-prologue/src/lib.ves").read_text()
Path("prologue.ves").write_text(s[:s.index("// riscv64 encodings")])
```
Source SHA-256 `fd30e8ce24ded529f0b17f0a4f076d2592f76e0d81243ce618cedf04355b1a3b`, generated Lean SHA-256 `1a82ff43d653d8900cb49bb35d02fee928c898c4ce519ec9f4e756ffe6d8c68e`. Actual check `[]`, normal emit succeeded, emitted module compiled.
```sh
vesper check prologue.ves --json
vesper emit prologue.ves --emit lean -o PrologueExtract.lean
lean -o PrologueExtract.olean PrologueExtract.lean
LEAN_PATH=. lean PrologueMeasurementProof.lean
```

## Source to actual emitted machine bytes

Save the exact source below as `machine.ves` (SHA-256 `06c83b69ddd3407ee058b7f2e7a743bfa3833fb425b5bd488b1c7c3e39484430`).
```vesper
pub fn stack_sample(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> u64 {
    let mut cells: ChunkSeq[u64] = ChunkSeq::new[u64]();
    cells.push(a); cells.push(b); cells.push(c); cells.push(d);
    cells.push(e); cells.push(f); cells.push(g); cells.push(h);
    let mut sum: u64 = 0;
    for i in 0..cells.len() {
        sum = sum +% cells.try_get(i).unwrap_or(0);
    }
    sum
}
pub fn main() -> u64 { stack_sample(1,2,3,4,5,6,7,14) }
```
```sh
vesper check machine.ves --json
vesper build machine.ves --no-opt -o machine.bin
./machine.bin
vesper emit machine.ves --emit object --no-opt -o machine.o
vesper emit machine.ves --emit object --target aarch64-unknown-linux-gnu --no-opt -o machine-arm.o
readelf -sW machine.o
readelf -sW machine-arm.o
readelf -SW machine.o
readelf -SW machine-arm.o
readelf --debug-dump=frames machine.o
readelf --debug-dump=frames machine-arm.o
objdump -d machine.o
```
Observed check `[]`, Linux native executable exit 42; both ELF object emissions succeeded. Exact hashes:
- x86-64 relocatable object `adac110902bf6f8b1d1601e069a2afc24a59f8863ae310d100d764124550124f`
- AArch64 relocatable object `5243836f78c6b80a90e32e6673c703840ed1108d03da265fb28a4dbda10ca402`
- native executable `81389439dfe84449b3db0be9122e5f9feaaef233f71d06aba69af29a9fd7a001`

Both objects' `.text` file offset is 0x40. The following rows are actual ELF symbol addresses and sizes, measured totals and the independently decoded DWARF CFA offsets immediately following the stack decrement (GNU readelf 2.44):

| Architecture | Symbol | Text offset | Byte length | Measured bytes | CFA offset |
|---|---|---:|---:|---:|---:|
| x86-64 | Option.unwrap_or generated helper | 0x0 | 203 | 48 | 48 |
| x86-64 | main | 0xd0 | 78 | 32 | 32 |
| x86-64 | vesper_function_2_stack_sample | 0x120 | 6302 | 1136 | 1136 |
| AArch64 | Option.unwrap_or generated helper | 0x0 | 196 | 32 | 32 |
| AArch64 | main | 0xc4 | 56 | 144 | 144 |
| AArch64 | vesper_function_2_stack_sample | 0xfc | 3464 | 1216 | 1216 |

x86-64 disassembly additionally shows `sub rsp,0x28`, `sub rsp,0x18` and `sub rsp,0x468` respectively; add the 8-byte return address. The AArch64 first instruction words `0xd10083ff`, `0xd10243ff`, `0xd11303ff` encode immediate subtraction 32,144,1216, respectively. This matches the independent CFA report without constructing a new oracle for arbitrary instructions.

The actual production decoder was also tested on the complete six symbol bodies, combined into a 1289-word pool with different offsets (not just prefix copies). The following exact generator uses the observed offsets and sizes only for the pinned objects; compare the symbol and section tables above before use. For the pinned files it generates `full-symbols.ves` SHA-256 `765a845b4a2ae4b04048edbb250291928e00a73bcf88807df792e7020ff40b95`:

```python
import re, subprocess
from pathlib import Path
cases=[('machine.o',False,[(0,203,48),(0xd0,78,32),(0x120,6302,1136)]),
       ('machine-arm.o',True,[(0,196,32),(0xc4,56,144),(0xfc,3464,1216)])]
out=Path('prologue.ves').read_text()
out+='pub fn main() -> u64 {\n'
pool=[]
rows=[]
for file,arm,entries in cases:
    data=Path(file).read_bytes()
    for start,size,expected in entries:
        code=data[0x40+start:0x40+start+size]
        assert len(code)==size
        at=len(pool)
        pool.extend(int.from_bytes(code[k:k+8],'little') for k in range(0,len(code),8))
        rows.append((at,size,arm,expected))
out+='    let pool: [u64; '+str(len(pool))+'] = ['+', '.join(map(str,pool))+'];\n'
for i,(at,size,arm,expected) in enumerate(rows):
    fn='measure_aarch64' if arm else 'measure_x86_64'
    out+=f'    let m{i} = {fn}(in pool[0..pool.len()], {at}, {size});\n'
    out+=f'    if m{i}.call_push +% m{i}.frame_record +% m{i}.clobber +% m{i}.sp_sub != {expected} {{ return {i+1}; }}\n'
out+='    42\n}\n'
Path('full-symbols.ves').write_text(out)
print(rows,len(pool))
```
```sh
vesper check full-symbols.ves --json
vesper run full-symbols.ves
vesper jit full-symbols.ves
vesper build full-symbols.ves -o full-symbols.bin
./full-symbols.bin
```
All actual full symbol measurements matched the CFA expectations: check `[]`, evaluator 42, JIT 42, native exit 42. The six exact prefixes (through first nonrecognized instruction, or bytes needed to determine the stop) are also tested independently in the kernel with actual generated pack. This does not verify arbitrary DWARF or the correctness of CFA as an unwind plan.

## Concrete actual decoder harness

Append to exact `prologue.ves` as `concrete.ves`, SHA-256 `9e5d2d62a9e8b5c7d0d5445e2e650d5f6073b49e73796155d8fc7da2d35bbafe`.
```vesper
fn expect(in bs: Slice[u8], arm: bool, call: u64, frame: u64, clobber: u64, sub: u64) -> bool {
    let words = pack(in bs);
    let m = if arm { measure_aarch64(in words.as_slice(), 0, bs.len()) }
        else { measure_x86_64(in words.as_slice(), 0, bs.len()) };
    m.call_push == call && m.frame_record == frame && m.clobber == clobber && m.sp_sub == sub
}
pub fn main() -> u64 {
    let xelf_leaf: [u8; 6] = [0x48, 0x83, 0xec, 0x28, 0x31, 0xc0];
    if !expect(in xelf_leaf[0..xelf_leaf.len()], false, 8, 0, 0, 40) { return 1; }
    let xelf_main: [u8; 9] = [0x48, 0x83, 0xec, 0x18, 0xb8, 0x01, 0x00, 0x00, 0x00];
    if !expect(in xelf_main[0..xelf_main.len()], false, 8, 0, 0, 24) { return 2; }
    let xelf_stack: [u8; 52] = [0x48, 0x81, 0xec, 0x68, 0x04, 0x00, 0x00, 0x48, 0x89, 0x9c, 0x24, 0x38, 0x04, 0x00, 0x00, 0x4c, 0x89, 0xa4, 0x24, 0x40, 0x04, 0x00, 0x00, 0x4c, 0x89, 0xac, 0x24, 0x48, 0x04, 0x00, 0x00, 0x4c, 0x89, 0xb4, 0x24, 0x50, 0x04, 0x00, 0x00, 0x4c, 0x89, 0xbc, 0x24, 0x58, 0x04, 0x00, 0x00, 0x48, 0x8d, 0x44, 0x24, 0x30];
    if !expect(in xelf_stack[0..xelf_stack.len()], false, 8, 0, 0, 1128) { return 3; }
    let aelf_leaf: [u8; 8] = [0xff, 0x83, 0x00, 0xd1, 0x02, 0x00, 0x80, 0xd2];
    if !expect(in aelf_leaf[0..aelf_leaf.len()], true, 0, 0, 0, 32) { return 4; }
    let aelf_main: [u8; 8] = [0xff, 0x43, 0x02, 0xd1, 0xfe, 0x03, 0x00, 0xf9];
    if !expect(in aelf_main[0..aelf_main.len()], true, 0, 0, 0, 144) { return 5; }
    let aelf_stack: [u8; 8] = [0xff, 0x03, 0x13, 0xd1, 0xfe, 0x8b, 0x01, 0xf9];
    if !expect(in aelf_stack[0..aelf_stack.len()], true, 0, 0, 0, 1216) { return 6; }
    let x_frame: [u8; 17] = [0xf3, 0x0f, 0x1e, 0xfa, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x5c, 0x24, 0x08, 0x48, 0x83, 0xec, 0x20];
    if !expect(in x_frame[0..x_frame.len()], false, 8, 8, 0, 32) { return 7; }
    let x_imm8_max: [u8; 4] = [0x48, 0x83, 0xec, 0x7f];
    if !expect(in x_imm8_max[0..x_imm8_max.len()], false, 8, 0, 0, 127) { return 8; }
    let x_imm8_negative: [u8; 4] = [0x48, 0x83, 0xec, 0x80];
    if !expect(in x_imm8_negative[0..x_imm8_negative.len()], false, 8, 0, 0, 0) { return 9; }
    let x_imm8_cut: [u8; 3] = [0x48, 0x83, 0xec];
    if !expect(in x_imm8_cut[0..x_imm8_cut.len()], false, 8, 0, 0, 0) { return 10; }
    let x_imm32: [u8; 7] = [0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00];
    if !expect(in x_imm32[0..x_imm32.len()], false, 8, 0, 0, 4096) { return 11; }
    let x_imm32_negative: [u8; 7] = [0x48, 0x81, 0xec, 0x00, 0x00, 0x00, 0x80];
    if !expect(in x_imm32_negative[0..x_imm32_negative.len()], false, 8, 0, 0, 0) { return 12; }
    let x_imm32_cut: [u8; 5] = [0x48, 0x81, 0xec, 0x00, 0x10];
    if !expect(in x_imm32_cut[0..x_imm32_cut.len()], false, 8, 0, 0, 0) { return 13; }
    let x_loop_probe: [u8; 29] = [0x49, 0x89, 0xe3, 0x41, 0xba, 0x09, 0x00, 0x00, 0x00, 0x49, 0x81, 0xeb, 0x00, 0x10, 0x00, 0x00, 0x49, 0x89, 0x03, 0x49, 0x83, 0xea, 0x01, 0x75, 0xf0, 0x48, 0x83, 0xec, 0x20];
    if !expect(in x_loop_probe[0..x_loop_probe.len()], false, 8, 0, 0, 32) { return 14; }
    let x_probe_bad: [u8; 29] = [0x49, 0x89, 0xe3, 0x41, 0xba, 0x09, 0x00, 0x00, 0x00, 0x49, 0x81, 0xeb, 0x00, 0x10, 0x00, 0x00, 0x49, 0x89, 0x03, 0x49, 0x83, 0xea, 0x01, 0x75, 0xf1, 0x48, 0x83, 0xec, 0x20];
    if !expect(in x_probe_bad[0..x_probe_bad.len()], false, 8, 0, 0, 0) { return 15; }
    let x_saturate: [u8; 18] = [0x48, 0x81, 0xec, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x81, 0xec, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x83, 0xec, 0x7f];
    if !expect(in x_saturate[0..x_saturate.len()], false, 8, 0, 0, 4294967295) { return 16; }
    let a_frame: [u8; 20] = [0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xf3, 0x53, 0xbf, 0xa9, 0xf3, 0x0f, 0x1f, 0xf8, 0xff, 0x03, 0x01, 0xd1];
    if !expect(in a_frame[0..a_frame.len()], true, 0, 16, 32, 64) { return 17; }
    let a_shift: [u8; 4] = [0xff, 0x07, 0x40, 0xd1];
    if !expect(in a_shift[0..a_shift.len()], true, 0, 0, 0, 4096) { return 18; }
    let a_x16: [u8; 8] = [0x10, 0x71, 0x82, 0xd2, 0xff, 0x63, 0x30, 0xcb];
    if !expect(in a_x16[0..a_x16.len()], true, 0, 0, 0, 5000) { return 19; }
    let a_x16_stale: [u8; 12] = [0x10, 0x71, 0x82, 0xd2, 0xff, 0x63, 0x30, 0xcb, 0xff, 0x63, 0x30, 0xcb];
    if !expect(in a_x16_stale[0..a_x16_stale.len()], true, 0, 0, 0, 5000) { return 20; }
    let a_x16_unknown: [u8; 4] = [0xff, 0x63, 0x30, 0xcb];
    if !expect(in a_x16_unknown[0..a_x16_unknown.len()], true, 0, 0, 0, 0) { return 21; }
    let a_x16_movk_unknown: [u8; 8] = [0x10, 0x00, 0xa0, 0xf2, 0xff, 0x63, 0x30, 0xcb];
    if !expect(in a_x16_movk_unknown[0..a_x16_movk_unknown.len()], true, 0, 0, 0, 0) { return 22; }
    let a_x16_movk: [u8; 12] = [0xb0, 0x79, 0x95, 0xd2, 0x10, 0x00, 0xa0, 0xf2, 0xff, 0x63, 0x30, 0xcb];
    if !expect(in a_x16_movk[0..a_x16_movk.len()], true, 0, 0, 0, 43981) { return 23; }
    let a_truncated: [u8; 3] = [0xff, 0x07, 0x40];
    if !expect(in a_truncated[0..a_truncated.len()], true, 0, 0, 0, 0) { return 24; }
    let a_nonsp: [u8; 8] = [0xf3, 0x53, 0xbf, 0xa8, 0xff, 0x03, 0x01, 0xd1];
    if !expect(in a_nonsp[0..a_nonsp.len()], true, 0, 0, 0, 0) { return 25; }
    42
}
```
```sh
vesper check concrete.ves --json
vesper run concrete.ves
vesper jit concrete.ves
vesper build concrete.ves -o concrete.bin
./concrete.bin
```
Observed check `[]`, evaluator42, JIT42, native42.

## Actual source mutations

Each independently changes a unique exact production occurrence before check/emit. Every mutant Vesper check returned `[]`, emitted Lean compiled and both actual observation ≠ original and actual observation = changed vector were proved by `decide +kernel`. All 12 mutant statements audited with only ordinary standard axioms. Building the identical mutated Vesper concrete harness separately produced non42 native exits below. The full symbolic theorem suite was not replayed against mutants.

| Mutation | Named control | Original four fields | Changed four fields | Native exit |
|---|---|---|---|---:|
| Accept negative imm8 sign boundary | x_imm8_negative | 8,0,0,0 | 8,0,0,128 | 9 |
| Accept negative imm32 sign boundary | x_imm32_negative | 8,0,0,0 | 8,0,0,2147483648 | 12 |
| Alter probe fixed head | x_loop_probe | 8,0,0,32 | 8,0,0,0 | 14 |
| Retain stale x16 after subtraction | a_x16_stale | 0,0,0,5000 | 0,0,0,10000 | 20 |
| Halve preindex pair scale | a_frame | 0,16,32,64 | 0,16,24,64 | 17 |
| Lose unaffected MOVK bits | a_x16_movk | 0,0,0,43981 | 0,0,0,0 | 23 |

Exact substitutions and observations:
```json
[
  [
    "sign8",
    "if imm >= SIGN_BIT_8 {",
    "if imm > SIGN_BIT_8 {",
    "x_imm8_negative",
    [
      8,
      0,
      0,
      0
    ],
    [
      8,
      0,
      0,
      128
    ]
  ],
  [
    "sign32",
    "if imm >= SIGN_BIT_32 {",
    "if imm > SIGN_BIT_32 {",
    "x_imm32_negative",
    [
      8,
      0,
      0,
      0
    ],
    [
      8,
      0,
      0,
      2147483648
    ]
  ],
  [
    "probe",
    "[0x49, 0x89, 0xe3, 0x41, 0xba]",
    "[0x49, 0x89, 0xe4, 0x41, 0xba]",
    "x_loop_probe",
    [
      8,
      0,
      0,
      32
    ],
    [
      8,
      0,
      0,
      0
    ]
  ],
  [
    "stale",
    "            has_x16 = false;\n            if x16 > U32_MAX",
    "            has_x16 = true;\n            if x16 > U32_MAX",
    "a_x16_stale",
    [
      0,
      0,
      0,
      5000
    ],
    [
      0,
      0,
      0,
      10000
    ]
  ],
  [
    "clobber",
    "const IMM7_SCALE: u64 = 8;",
    "const IMM7_SCALE: u64 = 4;",
    "a_frame",
    [
      0,
      16,
      32,
      64
    ],
    [
      0,
      16,
      24,
      64
    ]
  ],
  [
    "movk",
    "x16 = (x16 & mask)",
    "x16 = (0 & mask)",
    "a_x16_movk",
    [
      0,
      0,
      0,
      43981
    ],
    [
      0,
      0,
      0,
      0
    ]
  ]
]
```
For each mutant, import the mutant-emitted module in a fresh Lean file and copy the definitions `measuredWords`, `observe`, and the named observation from the proof. Check `theorem rejected : observation ≠ some original := by decide +kernel` and `theorem changed : observation = some changedVector := by decide +kernel` and print both axiom sets. No gate, CI or production implementation edits.
