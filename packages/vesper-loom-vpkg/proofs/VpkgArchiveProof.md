# Canonical Loom archive byte and path evidence

Chapter 1 item 24, [tracking issue #7802](https://github.com/robot-head/vesper/issues/7802).

## Scope

The full standalone Vesper replay uses the actual portable path and file-table code from `vesper-loom-vpkg` and its actual UTF-8/name policy from `vesper-loom-cas-codec`. It calls the production canonical ustar header, stable folded/raw order, path collision check, `check_paths`, `tar_of`, `untar` and `check_order`, using the real `VpkgError` type and exact fault/path values. The independently encoded external tar streams exercise both successful decode and malformed cases. The actual `holds_below` and `file_named` helpers from `vesper-loom-verify` additionally test decoded-name containment and search. Module imports are projected into one standalone file; the two identical `byte` helpers have one common exact definition.

The pure replay observes the same actual name, path, order, search, and complete ustar header bytes, without the failure-effect archive round-trip. A smaller kernel replay retains the actual name/portable policy and header functions, no order/host/search adapters or alternative implementation. Its expected arrays are independently projected from the same controls. No production function is rewritten.

The replay supplies finite valid file table boundaries, byte strings, independent ustar model bytes and bounded archive sizes. It checks ASCII case-folding, actual UTF-8 policy, portable components and the declared no-conflicting-package-path contract, not Unicode filesystem normalization. Direct header construction is a lower-level operation; it can construct a header for a nonportable name or low 33 bits of an oversized word, while `check_paths` and the archive size cap are separate. Arithmetic examples include explicit wrapping behavior outside actual archive size bounds. No FFI, zstd compression, BLAKE3 digest binding, host filesystem operations, trust/signature verification, actual target build equivalence, release inventory completeness or full bootstrap theorem is claimed. In particular, `holds_below` is a finite byte-prefix query, not host path containment or symlink safety.

Production source locks (Git blob IDs):

- `packages/vesper-loom-vpkg/src/archive.ves`: `1c6fa115db872eb3029120f867c15856153a6692`
- `packages/vesper-loom-vpkg/src/files.ves`: `def69c3eb3d9f296e8a1f2415cf42d81988cd36e`
- `packages/vesper-loom-vpkg/src/fault.ves`: `74c8123fc4b34de2322aca01607fdd49a5a76298`
- `packages/vesper-loom-vpkg/src/tar.ves`: `a07d0c9ebd67f8793a8f548555adbfa26fc61604`
- `packages/vesper-loom-cas-codec/src/name.ves`: `1b6a114081072ef41e0a71e4f4c360a06c20b63d`
- `packages/vesper-std/io/src/lib.ves`: `776f612163a2253fec21eee1908a5c198d252fd2`
- `packages/vesper-std/sugar/src/lib.ves`: `4be55e0ce7e933fdab4a4c3a222dbde60529a975`
- `packages/vesper-loom-verify/src/verify.ves`: `f677c488f69462bc6782c4c2ede673e88da13571`

## Replay

Concatenate the Vesper blocks in `VpkgFullReplayA.md` through `D.md` into `Full.ves`, those in `VpkgPureReplayA.md` and `B.md` into `Pure.ves`, or those in `VpkgKernelReplayA.md` and `B.md` into `Kernel.ves`, preserving their exact newlines. The official bootstrap compiler source is `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`. The complete full fixture expects check without diagnostics and a native return status of 42. For evaluator/JIT bounded fuel, retain the exact complete source prefix before `// case 0:`, successive groups of ten unchanged case functions (final group seven), and an entry returning 42 if all group controls pass, otherwise that case's existing failure status. All eight groups expect 42. The two 59-case pure and kernel fixtures expect check without diagnostic, evaluator/JIT/native status 42 without splitting.

The full and pure-composite normal Lean extraction may decline the pure-CFG/tail-return restriction. The narrower kernel replay normally emits `Extract.lean` which imports unmodified. Compile it with Lean 4.37.1 as `Extract.olean`; check `VpkgNameHeaderA.lean` through `E.lean` with this module in Lean's search path. These 98 finite theorems evaluate actual emitted functions with a named fuel of 6,000 where required: 35 name/portable pairs, 35 prefix equations, 11 padding/entry-byte arithmetic pairs, 14 path/size decoder pairs on independently constructed header bytes and three refused header constructions. The actual complete-byte positive generation controls are executable evidence; reducing their composite `observe$fuel` arrays can exceed available kernel memory, and no successful header-construction or whole archive kernel theorem is asserted.

## Finite byte controls

- 0. single portable relative path and zero size
- 1. one byte size and short file name
- 2. padding before exact block boundary
- 3. exact 512 byte size
- 4. cross-block size
- 5. largest eleven octal digits
- 6. size truncation to low octal digits
- 7. u64 max low-size digits and wrapping entry arithmetic
- 8. exactly 100-byte name field
- 9. 101 byte unsplittable path
- 10. shortest fitting ustar split at first slash
- 11. choose later separator when early suffix exceeds name
- 12. exact 155-byte prefix and 100-byte name
- 13. 156-byte prefix refuses despite name fit
- 14. long path with trailing slash refuses split
- 15. empty name rejected by naming policy, raw header allowed
- 16. dot segment rejected
- 17. dot dot segment rejected
- 18. empty internal component rejected
- 19. leading slash rejected
- 20. trailing slash rejected
- 21. backslash separator rejected
- 22. reserved punctuation rejected
- 23. Windows CON device name with extension
- 24. Windows LPT0 stem rejected
- 25. Windows COM9 stem rejected
- 26. Windows COM without digit permitted
- 27. trailing space rejected
- 28. trailing period rejected
- 29. casefolded VCS directory rejected
- 30. non-ASCII Unicode valid name
- 31. Latin supplementary control rejected
- 32. DEL control rejected
- 33. embedded NUL first bad control and header read truncation
- 34. invalid UTF8 overlong sequence
- 35. invalid UTF8 surrogate
- 36. invalid UTF8 above U+10FFFF
- 37. truncated UTF8 suffix
- 38. invalid UTF8 takes precedence over ASCII bad byte
- 39. length over 255 precedes reserved punctuation
- 40. valid multibyte length exact UTF8 boundary
- 41. canonical multi-file archive sorts raw input order
- 42. root manifest only and empty data
- 43. manifest and binary file with embedded zero
- 44. case-sensitive order vs folded stable equality and manifest
- 45. duplicate exact file path clash
- 46. case-only leaf collision
- 47. directory spelling collision across different children
- 48. file and directory conflict
- 49. component prefix not path prefix
- 50. no manifest even with case variant
- 51. bad path precedence over missing manifest
- 52. git hooks directory not portable
- 53. portable name too long for ustar no split
- 54. portable exact maximum prefix split archive
- 55. directory search respects slash boundary and starting offset
- 56. directory itself is not below directory
- 57. empty directory prefix no root separator
- 58. folded slash before punctuation sorts path neighbors
- 59. independently encoded canonical external tar
- 60. external empty canonical end blocks lacks manifest
- 61. external one end block missing
- 62. external extra zero block after terminal pair
- 63. external nonzero byte in terminal blocks
- 64. external nonzero padding after file
- 65. external invalid size octal digit
- 66. external checksum corrupted
- 67. external mode changed and checksum recomputed
- 68. external file type not regular despite valid checksum
- 69. external size declares data beyond remaining bytes
- 70. external header incomplete
- 71. external data truncated with canonical header
- 72. external valid rows in noncanonical input order
- 73. external case collision in canonical raw order
- 74. external traversal path after canonical header parse
- 75. external missing root manifest
- 76. external data complete but zero padding truncated

## Genuine source mutation controls

Replace a single exact occurrence within the indicated production helper. Original controls expect 42; changed programs should reject the independent expected state. The first 39 also apply to the pure composite projection, and the 25 mutations whose helpers occur in the smaller kernel replay can be tested there as well. A faulty truncated padding guard can lead to an actual native slice bounds fault rather than a returned state.

### Mutation 0: `seq_len` (both)

Original:

```vesper
if b0 < 194 {
```

Changed:

```vesper
if b0 < 192 {
```

### Mutation 1: `seq_len` (both)

Original:

```vesper
if b0 == 237 && b1 >= 160
```

Changed:

```vesper
if b0 == 237 && b1 > 160
```

### Mutation 2: `seq_len` (both)

Original:

```vesper
if b0 == 244 && b1 >= 144
```

Changed:

```vesper
if b0 == 244 && b1 > 144
```

### Mutation 3: `is_control_at` (both)

Original:

```vesper
if n == 2 && b0 == 194
```

Changed:

```vesper
if n == 2 && b0 == 195
```

### Mutation 4: `name_code` (both)

Original:

```vesper
if n == 0 {
```

Changed:

```vesper
if n == 1 {
```

### Mutation 5: `name_code` (both)

Original:

```vesper
if n > 255 {
```

Changed:

```vesper
if n >= 255 {
```

### Mutation 6: `name_code` (both)

Original:

```vesper
if (n == 1 && byte(in s, 0) == 46) || (n == 2 && byte(in s, 0) == 46 && byte(in s, 1) == 46) {
```

Changed:

```vesper
if n == 1 && byte(in s, 0) == 46 {
```

### Mutation 7: `name_code` (both)

Original:

```vesper
if last == 46 || last == 32 {
```

Changed:

```vesper
if last == 46 && last == 32 {
```

### Mutation 8: `name_code` (both)

Original:

```vesper
if reserved(in s) {
```

Changed:

```vesper
if !reserved(in s) {
```

### Mutation 9: `reserved` (both)

Original:

```vesper
d >= 48 && d <= 57
```

Changed:

```vesper
d > 48 && d < 57
```

### Mutation 10: `portable_path` (both)

Original:

```vesper
name_code(in name) != 0 || same_folded(in name, in VCS_DIRECTORY.as_bytes())
```

Changed:

```vesper
name_code(in name) != 0
```

### Mutation 11: `portable_path` (both)

Original:

```vesper
if i == path.len() || byte(in path, i) == SEPARATOR
```

Changed:

```vesper
if i == path.len()
```

### Mutation 12: `same_folded` (both)

Original:

```vesper
lower(byte(in a, i)) != lower(byte(in b, i))
```

Changed:

```vesper
byte(in a, i) != byte(in b, i)
```

### Mutation 13: `key` (both)

Original:

```vesper
} else if b == SEPARATOR {
        0
```

Changed:

```vesper
} else if b == SEPARATOR {
        b
```

### Mutation 14: `key` (both)

Original:

```vesper
lower(b)
    }
```

Changed:

```vesper
b
    }
```

### Mutation 15: `before` (both)

Original:

```vesper
return p < q;
```

Changed:

```vesper
return p > q;
```

### Mutation 16: `before` (both)

Original:

```vesper
m < n
}
```

Changed:

```vesper
m > n
}
```

### Mutation 17: `order` (both)

Original:

```vesper
!before(in files, right, left, folded)
```

Changed:

```vesper
before(in files, left, right, folded)
```

### Mutation 18: `order` (both)

Original:

```vesper
width = width +% width;
```

Changed:

```vesper
width = width +% width +% width;
```

### Mutation 19: `clash` (both)

Original:

```vesper
if !same_text(in p[start..i], in q[start..i])
```

Changed:

```vesper
if false
```

### Mutation 20: `clash` (both)

Original:

```vesper
if i == p.len() || i == q.len()
```

Changed:

```vesper
if i == p.len() && i == q.len()
```

### Mutation 21: `clash` (both)

Original:

```vesper
lower(byte(in p, i)) != lower(byte(in q, i))
```

Changed:

```vesper
byte(in p, i) != byte(in q, i)
```

### Mutation 22: `path_start` (both)

Original:

```vesper
i -% 1
```

Changed:

```vesper
i
```

### Mutation 23: `data_start` (both)

Original:

```vesper
i -% 1
```

Changed:

```vesper
i
```

### Mutation 24: `prefix_length` (both)

Original:

```vesper
if n <= NAME_BYTES
```

Changed:

```vesper
if n < NAME_BYTES
```

### Mutation 25: `prefix_length` (both)

Original:

```vesper
i > PREFIX_BYTES
```

Changed:

```vesper
i >= PREFIX_BYTES
```

### Mutation 26: `prefix_length` (both)

Original:

```vesper
n -% i -% 1 <= NAME_BYTES
```

Changed:

```vesper
n -% i -% 1 < NAME_BYTES
```

### Mutation 27: `push_header` (both)

Original:

```vesper
r#out.extend(in MODE.as_bytes());
```

Changed:

```vesper
r#out.extend(in ZERO_NUMBER.as_bytes());
```

### Mutation 28: `push_header` (both)

Original:

```vesper
let name_at = if split == 0 { 0 } else { split +% 1 };
```

Changed:

```vesper
let name_at = if split == 0 { 0 } else { split };
```

### Mutation 29: `push_header` (both)

Original:

```vesper
for i in start..r#out.len()
```

Changed:

```vesper
for i in 0..r#out.len()
```

### Mutation 30: `push_header` (both)

Original:

```vesper
let _ = r#out.try_set(checksum_at +% CHECKSUM_DIGITS +% 1, SPACE);
```

Changed:

```vesper
let _ = r#out.try_set(checksum_at +% CHECKSUM_DIGITS +% 1, 0);
```

### Mutation 31: `octal_digit` (both)

Original:

```vesper
(digits -% 1 -% i) *% OCTAL_BITS
```

Changed:

```vesper
i *% OCTAL_BITS
```

### Mutation 32: `size_of` (both)

Original:

```vesper
digit > DIGIT_ZERO +% wrapping_u8(OCTAL_MASK)
```

Changed:

```vesper
digit >= DIGIT_ZERO +% wrapping_u8(OCTAL_MASK)
```

### Mutation 33: `path_of` (both)

Original:

```vesper
path.push(SEPARATOR);
```

Changed:

```vesper
path.push(0);
```

### Mutation 34: `padding` (both)

Original:

```vesper
(BLOCK_BYTES -% (size & BLOCK_MASK)) & BLOCK_MASK
```

Changed:

```vesper
BLOCK_BYTES -% (size & BLOCK_MASK)
```

### Mutation 35: `entry_bytes` (both)

Original:

```vesper
BLOCK_BYTES +% size +% padding(size)
```

Changed:

```vesper
size +% padding(size)
```

### Mutation 36: `holds_below` (both)

Original:

```vesper
for k in first..file_count(in files)
```

Changed:

```vesper
for k in 0..file_count(in files)
```

### Mutation 37: `holds_below` (both)

Original:

```vesper
path.try_get(directory.len()) == Option::Some(SEPARATOR)
```

Changed:

```vesper
true
```

### Mutation 38: `file_named` (both)

Original:

```vesper
return Option::Some(k);
```

Changed:

```vesper
return Option::Some(0);
```

### Mutation 39: `check_paths` (full)

Original:

```vesper
if !portable_path(in path) {
```

Changed:

```vesper
if false {
```

### Mutation 40: `check_paths` (full)

Original:

```vesper
if !manifest {
```

Changed:

```vesper
if false {
```

### Mutation 41: `check_paths` (full)

Original:

```vesper
if clash(in last, in path)
```

Changed:

```vesper
if false
```

### Mutation 42: `tar_of` (full)

Original:

```vesper
let sorted = order(in files, false);
```

Changed:

```vesper
let sorted = order(in files, true);
```

### Mutation 43: `tar_of` (full)

Original:

```vesper
let total = tar.len() +% end;
```

Changed:

```vesper
let total = tar.len() +% BLOCK_BYTES;
```

### Mutation 44: `untar` (full)

Original:

```vesper
tar.len() -% at != BLOCK_BYTES *% END_BLOCKS || !all_zero(in tar[at..tar.len()])
```

Changed:

```vesper
tar.len() -% at < BLOCK_BYTES
```

### Mutation 45: `untar` (full)

Original:

```vesper
if !same_text(in header_of(in path.as_slice(), size).as_slice(), in block)
```

Changed:

```vesper
if false
```

### Mutation 46: `untar` (full)

Original:

```vesper
if !all_zero(in tar[data_after..data_after +% padding(size)])
```

Changed:

```vesper
if false
```

### Mutation 47: `untar` (full)

Original:

```vesper
if size > left || padding(size) > left -% size
```

Changed:

```vesper
if size > left
```

### Mutation 48: `check_order` (full)

Original:

```vesper
if sorted.try_get(k).unwrap_or(0) != k
```

Changed:

```vesper
if false
```


For the six selected kernel mutation controls retain the exact complete smaller `Kernel.ves` source prefix before `// case 0:`, the indicated unchanged case function, and an entry returning 42 for a passing case, otherwise 100. Apply the exact listed actual source mutation and emit normally. Compile each module as `M<i>` using Lean 4.37.1 (where `i` is the mutation index); check `VpkgMutant<i>Proof.lean`. The selected mutation/case pairs are (0,34), (3,31), (10,29), (25,12), (32,2), (34,0). Their narrow actual returned or changed-value equations and inequalities to the original values use the same source boundary as the corresponding direct theorems. Other distinct mutants are native-only.
