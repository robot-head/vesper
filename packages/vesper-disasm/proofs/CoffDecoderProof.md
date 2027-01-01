# Source-linked COFF symbol decoding (Chapter 1 item 23)

These proof files import the normal Lean output of the unchanged
COFF branch of the production disassembly reader in
`packages/vesper-disasm/src/object.ves`: `coff_symbols`, `read`,
`name_end`, the span/table guards, `push_row`, `object_format`,
`selected`, `object_field`, and their constants. Architecture
constants come from `packages/vesper-disasm/src/listing.ves`. The
test-only hexadecimal-byte helper comes from
`packages/vesper-disasm/src/text.ves`. The fixture's `decode_coff`
dispatches only the COFF prefix to the actual reader, corresponding
to that branch of `object_symbols`; the other readers are deliberately
omitted.

## Proof scope and premises

`CoffDecoderProof.lean` states actual emitted finite-fuel block
equations for the outer cursor increment including the auxiliary
count, selected scan initialization from the actual header/raw-size
and symbol-value reads, one raw next-symbol iteration (same section,
strictly greater than the current value and lower than the saved
candidate), scan exhaustion, raw range gate, name branch from the
actual four-byte read, long offset and short limit, and complete
name/range admission and append for both kinds of names under the
actual name scan completion premise.

The production reader uses the raw symbol table for the listing's
next-bound scan: it does not filter every inspected entry by public
visibility, function type, or auxiliary-record status. The outer
publication loop skips auxiliary entries using the recorded count.
The fixture expressly distinguishes these two operations. In
non-listing selections, the range ends at the section's raw end.
The short-name read is bounded by the lesser of eight bytes and the
object end; the long-name read starts at the computed string-table
offset and is bounded by the object end, not by the declared COFF
string-table-size word. An empty name/range at an admitted endpoint
can appear in a row. This describes actual decoder behavior, not a
claim of all-COFF conformance or permission to invoke a
zero-length symbol.

The symbolic equations use actual modular arithmetic and supplied
successful finite-fuel read/name outcomes. To interpret them as
valid byte intervals requires the existing table and raw range guards,
valid supplied object/section/record bounds and nonwrapping indexing
and cursor arithmetic; the proofs do not independently derive every
initial parse invariant or certify arbitrary whole traversal
termination. Neither the previous generic guard/selection proofs
nor the separate ELF decoder proof is replaced. There is no proof
of all object formats, actual platform calling convention, metadata
provenance, cryptographic authenticity, relocation semantics, or
execution of foreign machine instructions.

`CoffDirectProof.lean` asserts exact complete row arrays for 37
synthetic byte inputs and the four selection arrays over an actual
Windows-target object. Its input constants are exact raw bytes,
with the same explicit patches and truncations as the native Vesper
fixture. Direct Lean fixture data is independent of runtime
construction by the test-only hex utility; the production
decoder functions are identical and are not replaced by a model.

## Synthetic replay

Use the pinned Vesper compiler to check the following standalone
source as `main.ves`, then emit the actual Lean module
(`vesper emit main.ves --emit lean -o CoffDecoderExtract.lean`).
Compile that module with Lean 4.37.1
(`lean -o CoffDecoderExtract.olean CoffDecoderExtract.lean`), and
load both proof files with the module on Lean's search path.
The source entry should return 42 using the evaluator, JIT, and native
execution. The direct proof uses a named replay fuel; the symbolic
equations are over arbitrary remaining fuel. The axiom reports should
contain only ordinary Lean axioms.

The synthetic image uses a 20-byte file header, two 40-byte section
records, raw code at byte112 (size20), data at136 (size12), ten
18-byte symbol/auxiliary records at160, and the string table at340.
It is a fixture for the admitted decoder subset, not a claim that
all such bytes form complete valid COFF objects.

```vesper
pub const ARCH_X86_64: u64 = 0;
pub const ARCH_AARCH64: u64 = 1;
pub const OBJECT_FIELDS: u64 = 5;
pub const OBJECT_ARCH: u64 = 0;
pub const OBJECT_NAME_START: u64 = 1;
pub const OBJECT_NAME_END: u64 = 2;
pub const OBJECT_CODE_START: u64 = 3;
pub const OBJECT_CODE_END: u64 = 4;
const BYTE_BITS: u64 = 8;
const ELF_MAGIC: u64 = 0x464c457f;
const MACHO_MAGIC: u64 = 0xfeedfacf;
const COFF_MACHINE_AMD64: u64 = 0x8664;
const COFF_MACHINE_ARM64: u64 = 0xaa64;
const COFF_SECTION_COUNT: u64 = 2;
const COFF_SYMBOL_TABLE: u64 = 8;
const COFF_SYMBOL_COUNT: u64 = 0xc;
const COFF_OPTIONAL_SIZE: u64 = 0x10;
const COFF_HEADER_BYTES: u64 = 0x14;
const COFF_SECTION_BYTES: u64 = 0x28;
const COFF_SECTION_RAW_SIZE: u64 = 0x10;
const COFF_SECTION_RAW_OFFSET: u64 = 0x14;
const COFF_SECTION_FLAGS: u64 = 0x24;
const COFF_CODE: u64 = 0x20;
const COFF_SYMBOL_BYTES: u64 = 0x12;
const COFF_SHORT_NAME_BYTES: u64 = 8;
const COFF_LONG_NAME: u64 = 4;
const COFF_SYMBOL_VALUE: u64 = 8;
const COFF_SYMBOL_SECTION: u64 = 0xc;
const COFF_SYMBOL_TYPE: u64 = 0xe;
const COFF_SYMBOL_AUX: u64 = 0x11;
const COFF_TYPE_FUNCTION: u64 = 0x20;
const COFF_STORAGE_CLASS: u64 = 0x10;
const COFF_EXTERNAL: u64 = 2;
pub const OBJECT_PREFIX_BYTES: u64 = 4;
const MACHINE_BYTES: u64 = 2;

fn span_in_bounds(start: u64, len: u64, size: u64) -> bool {
    start <= size && len <= (size -% start)
}

fn table_in_bounds(start: u64, count: u64, entry_size: u64, size: u64) -> bool {
    if entry_size == 0 || start > size {
        return false;
    }
    count <= ((size -% start) / entry_size)
}

fn read(in bytes: Slice[u8], at: u64, count: u64) -> u64 {
    let mut value: u64 = 0;
    let mut k = count;
    while k > 0 {
        k = k -% 1;
        let b = widen_u64(bytes.try_get(at +% k).unwrap_or(0));
        value = (value << BYTE_BITS) | b;
    }
    value
}

fn name_end(in bytes: Slice[u8], start: u64, limit: u64) -> u64 {
    let mut at = start;
    while at < limit && bytes.try_get(at).unwrap_or(0) != 0 {
        at = at +% 1;
    }
    at
}

fn push_row(
    inout rows: ChunkSeq[u64],
    arch: u64,
    name_start: u64,
    name_stop: u64,
    code_start: u64,
    code_end: u64,
) {
    rows.push(arch);
    rows.push(name_start);
    rows.push(name_stop);
    rows.push(code_start);
    rows.push(code_end);
}

pub copy enum Symbols {
    ObjectFunctions,
    ObjectExportedCode,
    ObjectExportedData,
    ObjectLocalData,
}

pub copy enum ObjectFormat {
    Elf64,
    MachO64,
    Coff,
    Unrecognized,
}

pub fn object_format(in prefix: Slice[u8]) -> ObjectFormat {
    let magic = read(in prefix, 0, OBJECT_PREFIX_BYTES);
    if magic == ELF_MAGIC {
        return ObjectFormat::Elf64;
    }
    if magic == MACHO_MAGIC {
        return ObjectFormat::MachO64;
    }
    let machine = read(in prefix, 0, MACHINE_BYTES);
    if machine == COFF_MACHINE_AMD64 || machine == COFF_MACHINE_ARM64 {
        return ObjectFormat::Coff;
    }
    ObjectFormat::Unrecognized
}

fn selected(selection: Symbols, code: bool, external: bool) -> bool {
    match selection {
        Symbols::ObjectFunctions => code,
        Symbols::ObjectExportedCode => code && external,
        Symbols::ObjectExportedData => !code && external,
        Symbols::ObjectLocalData => !code && !external,
    }
}

pub fn object_field(in rows: Slice[u64], row: u64, column: u64) -> u64 {
    rows.try_get((row *% OBJECT_FIELDS) +% column).unwrap_or(0)
}

fn coff_symbols(in object: Slice[u8], selection: Symbols) -> ChunkSeq[u64] {
    let mut rows = ChunkSeq::new[u64]();
    let size = object.len();
    if size < COFF_HEADER_BYTES {
        return rows;
    }
    let arch = if read(in object, 0, MACHINE_BYTES) == COFF_MACHINE_AMD64 {
        ARCH_X86_64
    } else {
        ARCH_AARCH64
    };
    let section_count = read(in object, COFF_SECTION_COUNT, 2);
    let sections = COFF_HEADER_BYTES +% read(in object, COFF_OPTIONAL_SIZE, 2);
    let table = read(in object, COFF_SYMBOL_TABLE, 4);
    let count = read(in object, COFF_SYMBOL_COUNT, 4);
    if !table_in_bounds(sections, section_count, COFF_SECTION_BYTES, size)
        || !table_in_bounds(table, count, COFF_SYMBOL_BYTES, size)
    {
        return rows;
    }
    let strings = table +% (count *% COFF_SYMBOL_BYTES);
    let mut k: u64 = 0;
    while k < count {
        let symbol = table +% (k *% COFF_SYMBOL_BYTES);
        let aux = read(in object, symbol +% COFF_SYMBOL_AUX, 1);
        let number = read(in object, symbol +% COFF_SYMBOL_SECTION, 2);
        let function = read(in object, symbol +% COFF_SYMBOL_TYPE, 2) == COFF_TYPE_FUNCTION;
        let external = read(in object, symbol +% COFF_STORAGE_CLASS, 1) == COFF_EXTERNAL;
        if selected(selection, function, external) && number != 0 && number <= section_count {
            let header = sections +% ((number -% 1) *% COFF_SECTION_BYTES);
            let code = (read(in object, header +% COFF_SECTION_FLAGS, 4) & COFF_CODE) != 0;
            if function == code {
                let raw = read(in object, header +% COFF_SECTION_RAW_OFFSET, 4);
                let raw_size = read(in object, header +% COFF_SECTION_RAW_SIZE, 4);
                let value = read(in object, symbol +% COFF_SYMBOL_VALUE, 4);
                // The code runs to the next symbol in the section.
                let mut next = raw_size;
                let scan = if selection == Symbols::ObjectFunctions {
                    count
                } else {
                    0
                };
                for j in 0..scan {
                    let other = table +% (j *% COFF_SYMBOL_BYTES);
                    let other_value = read(in object, other +% COFF_SYMBOL_VALUE, 4);
                    if read(in object, other +% COFF_SYMBOL_SECTION, 2) == number
                        && other_value > value
                        && other_value < next
                    {
                        next = other_value;
                    }
                }
                if raw <= size && value <= next && next <= (size -% raw) {
                    let start = raw +% value;
                    let end = raw +% next;
                    if read(in object, symbol, COFF_LONG_NAME) == 0 {
                        let name_off = read(in object, symbol +% COFF_LONG_NAME, 4);
                        if span_in_bounds(strings, name_off, size) {
                            let name = strings +% name_off;
                            let stop = name_end(in object, name, size);
                            if name <= stop && stop <= size && start <= end && end <= size {
                                push_row(inout rows, arch, name, stop, start, end);
                            }
                        }
                    } else {
                        let limit = if (size -% symbol) < COFF_SHORT_NAME_BYTES {
                            size
                        } else {
                            symbol +% COFF_SHORT_NAME_BYTES
                        };
                        let stop = name_end(in object, symbol, limit);
                        if symbol <= stop && stop <= size && start <= end && end <= size {
                            push_row(inout rows, arch, symbol, stop, start, end);
                        }
                    }
                }
            }
        }
        k = k +% (1 +% aux);
    }
    rows
}
pub fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn image()->ChunkSeq[u8] {bytes_from_hex(in "6486020000000000a00000000a0000000000000000000000000000000000000000000000140000007000000000000000000000000000000020000000000000000000000000000000000000000c0000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000666f6f00000000000200000001002000020070726976000000000800000001002000030100000000000000000000000000000000000000000000040000000f0000000100200002007265636f726400000100000002000000030000000000120000000500000002000000020077726f6e6700000002000000020020000200756e646566000000010000000000200002006261640000000000020000000300200002006e6f74666e000000120000000100000002003c0000006c6f6e675f66756e6374696f6e006c6f6e675f64617461000000000000000000000000000000000000000000000000000000000000000000")}
fn decode_coff(in bytes:Slice[u8],kind:Symbols)->ChunkSeq[u64] {
    if object_format(in bytes)!=ObjectFormat::Coff {return ChunkSeq::new[u64]();}
    coff_symbols(in bytes,kind)
}
fn row_is(in rows:Slice[u64],i:u64,arch:u64,name:u64,stop:u64,start:u64,end:u64)->bool {
    object_field(in rows,i,OBJECT_ARCH)==arch && object_field(in rows,i,OBJECT_NAME_START)==name &&
    object_field(in rows,i,OBJECT_NAME_END)==stop && object_field(in rows,i,OBJECT_CODE_START)==start &&
    object_field(in rows,i,OBJECT_CODE_END)==end
}
// AMD64 code rows
fn header_case_0()->bool {
    let mut bytes=image();
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==15&&row_is(in rows.as_slice(),0,0,160,163,114,120)&&row_is(in rows.as_slice(),1,0,178,182,120,127)&&row_is(in rows.as_slice(),2,0,344,357,127,130)
}

// ARM64 machine discriminator
fn header_case_1()->bool {
    let mut bytes=image();
    let _=bytes.try_set(1,170u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==15&&row_is(in rows.as_slice(),0,1,160,163,114,120)&&row_is(in rows.as_slice(),1,1,178,182,120,127)&&row_is(in rows.as_slice(),2,1,344,357,127,130)
}

// unrecognized machine
fn header_case_2()->bool {
    let mut bytes=image();
    let _=bytes.try_set(0,0u8);
    let _=bytes.try_set(1,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// truncated header
fn header_case_3()->bool {
    let mut bytes=image();
    bytes.truncate(19);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// optional header pushes sections out of file
fn header_case_4()->bool {
    let mut bytes=image();
    let _=bytes.try_set(16,144u8);
    let _=bytes.try_set(17,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// section table overrun
fn header_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(2,10u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// symbol table starts beyond file
fn header_case_6()->bool {
    let mut bytes=image();
    let _=bytes.try_set(8,145u8);
    let _=bytes.try_set(9,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// symbol table overrun
fn header_case_7()->bool {
    let mut bytes=image();
    let _=bytes.try_set(12,14u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// empty symbol table
fn header_case_8()->bool {
    let mut bytes=image();
    let _=bytes.try_set(12,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// no sections
fn header_case_9()->bool {
    let mut bytes=image();
    let _=bytes.try_set(2,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// single symbol entry
fn header_case_10()->bool {
    let mut bytes=image();
    let _=bytes.try_set(12,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,160,163,114,132)
}

// prefix only
fn header_case_11()->bool {
    let mut bytes=image();
    bytes.truncate(2);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.is_empty()
}

// public code uses section end not next symbol
fn rows_case_0()->bool {
    let mut bytes=image();
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}

// public data row
fn rows_case_1()->bool {
    let mut bytes=image();
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedData);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,358,367,141,148)
}

// local data row
fn rows_case_2()->bool {
    let mut bytes=image();
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectLocalData);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,232,238,137,148)
}

// first symbol becomes local
fn rows_case_3()->bool {
    let mut bytes=image();
    let _=bytes.try_set(176,3u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,344,357,127,132)
}

// first symbol section zero
fn rows_case_4()->bool {
    let mut bytes=image();
    let _=bytes.try_set(172,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,178,182,120,127)&&row_is(in rows.as_slice(),1,0,344,357,127,130)
}

// first symbol section beyond count
fn rows_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(172,3u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,178,182,120,127)&&row_is(in rows.as_slice(),1,0,344,357,127,130)
}

// function flag withheld in code section
fn rows_case_6()->bool {
    let mut bytes=image();
    let _=bytes.try_set(174,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,178,182,120,127)&&row_is(in rows.as_slice(),1,0,344,357,127,130)
}

// code-section flag withheld
fn rows_case_7()->bool {
    let mut bytes=image();
    let _=bytes.try_set(56,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.is_empty()
}

// first value beyond raw extent
fn rows_case_8()->bool {
    let mut bytes=image();
    let _=bytes.try_set(168,21u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,344,357,127,132)
}

// first value exactly raw extent
fn rows_case_9()->bool {
    let mut bytes=image();
    let _=bytes.try_set(168,20u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,132,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}

// text start beyond file
fn rows_case_10()->bool {
    let mut bytes=image();
    let _=bytes.try_set(40,145u8);
    let _=bytes.try_set(41,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.is_empty()
}

// text end beyond file
fn rows_case_11()->bool {
    let mut bytes=image();
    let _=bytes.try_set(36,33u8);
    let _=bytes.try_set(37,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.is_empty()
}

// auxiliary entry not published
fn rows_case_12()->bool {
    let mut bytes=image();
    let _=bytes.try_set(196,103u8);
    let _=bytes.try_set(197,104u8);
    let _=bytes.try_set(198,111u8);
    let _=bytes.try_set(199,115u8);
    let _=bytes.try_set(200,116u8);
    let _=bytes.try_set(204,6u8);
    let _=bytes.try_set(208,1u8);
    let _=bytes.try_set(210,32u8);
    let _=bytes.try_set(212,2u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}

// auxiliary entry still contributes to listing's raw next scan
fn rows_case_13()->bool {
    let mut bytes=image();
    let _=bytes.try_set(196,103u8);
    let _=bytes.try_set(197,104u8);
    let _=bytes.try_set(198,111u8);
    let _=bytes.try_set(199,115u8);
    let _=bytes.try_set(200,116u8);
    let _=bytes.try_set(204,6u8);
    let _=bytes.try_set(208,1u8);
    let _=bytes.try_set(210,32u8);
    let _=bytes.try_set(212,2u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==15&&row_is(in rows.as_slice(),0,0,160,163,114,118)&&row_is(in rows.as_slice(),1,0,178,182,120,127)&&row_is(in rows.as_slice(),2,0,344,357,127,130)
}

// aux count advances beyond table
fn rows_case_14()->bool {
    let mut bytes=image();
    let _=bytes.try_set(177,10u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,160,163,114,132)
}

// same next value is not strictly greater
fn rows_case_15()->bool {
    let mut bytes=image();
    let _=bytes.try_set(186,2u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==15&&row_is(in rows.as_slice(),0,0,160,163,114,127)&&row_is(in rows.as_slice(),1,0,178,182,114,127)&&row_is(in rows.as_slice(),2,0,344,357,127,130)
}

// other section never supplies next bound
fn rows_case_16()->bool {
    let mut bytes=image();
    let _=bytes.try_set(190,2u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,127)&&row_is(in rows.as_slice(),1,0,344,357,127,130)
}

// text range reaches exactly file end
fn rows_case_17()->bool {
    let mut bytes=image();
    let _=bytes.try_set(36,32u8);
    let _=bytes.try_set(37,1u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,400)&&row_is(in rows.as_slice(),1,0,344,357,127,400)
}

// short name exactly eight non-NUL bytes
fn names_case_0()->bool {
    let mut bytes=image();
    let _=bytes.try_set(163,65u8);
    let _=bytes.try_set(164,66u8);
    let _=bytes.try_set(165,67u8);
    let _=bytes.try_set(166,68u8);
    let _=bytes.try_set(167,69u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,168,114,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}

// short name stops at first NUL
fn names_case_1()->bool {
    let mut bytes=image();
    let _=bytes.try_set(161,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,161,114,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}

// long name offset outside object
fn names_case_2()->bool {
    let mut bytes=image();
    let _=bytes.try_set(218,61u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==5&&row_is(in rows.as_slice(),0,0,160,163,114,132)
}

// long name empty at object end
fn names_case_3()->bool {
    let mut bytes=image();
    let _=bytes.try_set(218,60u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,132)&&row_is(in rows.as_slice(),1,0,400,400,127,132)
}

// long name bound at object end without NUL
fn names_case_4()->bool {
    let mut bytes=image();
    let _=bytes.try_set(218,59u8);
    let _=bytes.try_set(399,90u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,132)&&row_is(in rows.as_slice(),1,0,399,400,127,132)
}

// long name offset zero allowed by decoder
fn names_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(218,0u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,163,114,132)&&row_is(in rows.as_slice(),1,0,340,341,127,132)
}

// short name last byte NUL
fn names_case_6()->bool {
    let mut bytes=image();
    let _=bytes.try_set(163,65u8);
    let _=bytes.try_set(164,66u8);
    let _=bytes.try_set(165,67u8);
    let _=bytes.try_set(166,68u8);
    let rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    rows.len()==10&&row_is(in rows.as_slice(),0,0,160,167,114,132)&&row_is(in rows.as_slice(),1,0,344,357,127,132)
}
fn main()->i32 {
    if !header_case_0(){return 1;}
    if !header_case_1(){return 2;}
    if !header_case_2(){return 3;}
    if !header_case_3(){return 4;}
    if !header_case_4(){return 5;}
    if !header_case_5(){return 6;}
    if !header_case_6(){return 7;}
    if !header_case_7(){return 8;}
    if !header_case_8(){return 9;}
    if !header_case_9(){return 10;}
    if !header_case_10(){return 11;}
    if !header_case_11(){return 12;}
    if !rows_case_0(){return 13;}
    if !rows_case_1(){return 14;}
    if !rows_case_2(){return 15;}
    if !rows_case_3(){return 16;}
    if !rows_case_4(){return 17;}
    if !rows_case_5(){return 18;}
    if !rows_case_6(){return 19;}
    if !rows_case_7(){return 20;}
    if !rows_case_8(){return 21;}
    if !rows_case_9(){return 22;}
    if !rows_case_10(){return 23;}
    if !rows_case_11(){return 24;}
    if !rows_case_12(){return 25;}
    if !rows_case_13(){return 26;}
    if !rows_case_14(){return 27;}
    if !rows_case_15(){return 28;}
    if !rows_case_16(){return 29;}
    if !rows_case_17(){return 30;}
    if !names_case_0(){return 31;}
    if !names_case_1(){return 32;}
    if !names_case_2(){return 33;}
    if !names_case_3(){return 34;}
    if !names_case_4(){return 35;}
    if !names_case_5(){return 36;}
    if !names_case_6(){return 37;}
    42
}
```

## Real emitted object replay

Use this small library source:

```vesper
fn square(x:u64)->u64 {x*%x}
pub fn total(x:u64)->u64 {square(x)+%7}
```

Build with `vesper build lib.ves --lib --lib-name chapter_coff
--simple --target x86_64-pc-windows-msvc -o win.o`. Independently
inspect `objdump -h -t win.o`: the code section begins at file
offset60 with size28, private `vesper_function_0_square` has section
value0 and local class, and public `vesper_chapter_coff_total` has
section value16 and external class. In these exact pinned bytes,
the file's symbol table begins at88, has two 18-byte records, and
the computed string table begins at124; the names use offsets4 and29.
The two expected rows are therefore:

| Function | Name bytes | Code bytes |
| --- | --- | --- |
| private square | 128..152 | 60..76 |
| exported total | 153..178 | 76..88 |

The listing selection returns the two complete rows in symbol-table
order; the exported-code selection returns just the latter row.
There are no eligible local or exported data rows. The real object
is data input to the actual decoder, not a Windows executable run.
The direct Lean proof embeds the exact raw bytes of this object.
The following Vesper replay uses the same actual production closure
as above; append the fixture support and entry point below instead
of the synthetic fixture.

```vesper
pub fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;

fn decode_coff(in bytes:Slice[u8],kind:Symbols)->ChunkSeq[u64] {
    if object_format(in bytes)!=ObjectFormat::Coff {return ChunkSeq::new[u64]();}
    coff_symbols(in bytes,kind)
}
fn row_is(in rows:Slice[u64],i:u64,arch:u64,name:u64,stop:u64,start:u64,end:u64)->bool {
    object_field(in rows,i,OBJECT_ARCH)==arch && object_field(in rows,i,OBJECT_NAME_START)==name &&
    object_field(in rows,i,OBJECT_NAME_END)==stop && object_field(in rows,i,OBJECT_CODE_START)==start &&
    object_field(in rows,i,OBJECT_CODE_END)==end
}
fn main()->i32 {
    let bytes=bytes_from_hex(in "64860100000000005800000002000000000000002e7465787400000000000000000000001c0000003c00000000000000000000000000000020005060480fafc94889c8c30000000000000000480fafc94883c1074889c8c3000000000400000000000000010020000300000000001d00000010000000010020000200370000007665737065725f66756e6374696f6e5f305f737175617265007665737065725f636861707465725f636f66665f746f74616c00");
    let all=decode_coff(in bytes.as_slice(),Symbols::ObjectFunctions);
    let public_rows=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedCode);
    let pub_data=decode_coff(in bytes.as_slice(),Symbols::ObjectExportedData);
    let local_data=decode_coff(in bytes.as_slice(),Symbols::ObjectLocalData);
    if all.len()!=10||!row_is(in all.as_slice(),0,0,128,152,60,76)||!row_is(in all.as_slice(),1,0,153,178,76,88) {return 1;}
    if public_rows.len()!=5||!row_is(in public_rows.as_slice(),0,0,153,178,76,88)||!pub_data.is_empty()||!local_data.is_empty(){return 2;}
    42
}
```

## Source mutation controls

Apply each independent production-source substitution to a fresh
copy of the closure. Check, build and emit the mutated Vesper source
itself rather than editing a Lean extraction. The named synthetic
source observer should be false. For the corresponding raw
`*_bytes_N` input and selection from the direct proof, the original
row equality should be rejected and the following concrete changed
row array equality should hold with the same named replay fuel.

- `skip_arm_prefix`: `header_case_1()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  machine == COFF_MACHINE_AMD64 || machine == COFF_MACHINE_ARM64
  ```
  Mutant:
  ```vesper
  machine == COFF_MACHINE_AMD64
  ```
  Changed row array: `#[]`.

- `wrong_arm`: `header_case_1()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  } else {
          ARCH_AARCH64
      };
      let section_count
  ```
  Mutant:
  ```vesper
  } else {
          ARCH_X86_64
      };
      let section_count
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127, 0, 344, 357, 127, 130]`.

- `ignore_optional`: `header_case_4()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  let sections = COFF_HEADER_BYTES +% read(in object, COFF_OPTIONAL_SIZE, 2);
  ```
  Mutant:
  ```vesper
  let sections = COFF_HEADER_BYTES;
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127, 0, 344, 357, 127, 130]`.

- `ignore_section_bounds`: `header_case_5()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  if !table_in_bounds(sections, section_count, COFF_SECTION_BYTES, size)
          ||
  ```
  Mutant:
  ```vesper
  if false
          ||
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127, 0, 344, 357, 127, 130]`.

- `ignore_symbol_bounds`: `header_case_7()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  || !table_in_bounds(table, count, COFF_SYMBOL_BYTES, size)
  ```
  Mutant:
  ```vesper
  || false
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127]`.

- `wrong_strings`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  let strings = table +% (count *% COFF_SYMBOL_BYTES);
  ```
  Mutant:
  ```vesper
  let strings = table +% count;
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127, 0, 174, 175, 127, 130]`.

- `aux_skip`: `rows_case_12()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  k = k +% (1 +% aux);
  ```
  Mutant:
  ```vesper
  k = k +% 1;
  ```
  Changed row array: `#[0, 160, 163, 114, 132, 0, 196, 201, 118, 132, 0, 344, 357, 127, 132]`.

- `aux_stride`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  k = k +% (1 +% aux);
  ```
  Mutant:
  ```vesper
  k = k +% (2 +% aux);
  ```
  Changed row array: `#[0, 160, 163, 114, 120]`.

- `external_selection`: `rows_case_3()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  selected(selection, function, external)
  ```
  Mutant:
  ```vesper
  selected(selection, function, true)
  ```
  Changed row array: `#[0, 160, 163, 114, 132, 0, 178, 182, 120, 132, 0, 344, 357, 127, 132]`.

- `strict_section`: `rows_case_1()` (selection `ObjectExportedData`).
  Original fragment:
  ```vesper
  number <= section_count
  ```
  Mutant:
  ```vesper
  number < section_count
  ```
  Changed row array: `#[]`.

- `section_code_agreement`: `rows_case_7()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  if function == code {
  ```
  Mutant:
  ```vesper
  if true {
  ```
  Changed row array: `#[0, 160, 163, 114, 132, 0, 344, 357, 127, 132, 0, 268, 273, 138, 148]`.

- `wrong_function`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  let function = read(in object, symbol +% COFF_SYMBOL_TYPE, 2) == COFF_TYPE_FUNCTION;
  ```
  Mutant:
  ```vesper
  let function = read(in object, symbol +% COFF_SYMBOL_TYPE, 2) != COFF_TYPE_FUNCTION;
  ```
  Changed row array: `#[0, 322, 327, 130, 132]`.

- `wrong_external`: `rows_case_0()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  let external = read(in object, symbol +% COFF_STORAGE_CLASS, 1) == COFF_EXTERNAL;
  ```
  Mutant:
  ```vesper
  let external = read(in object, symbol +% COFF_STORAGE_CLASS, 1) != COFF_EXTERNAL;
  ```
  Changed row array: `#[0, 178, 182, 120, 132]`.

- `always_next`: `rows_case_0()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  let scan = if selection == Symbols::ObjectFunctions {
                      count
  ```
  Mutant:
  ```vesper
  let scan = if true {
                      count
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 344, 357, 127, 130]`.

- `never_next`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  let scan = if selection == Symbols::ObjectFunctions {
                      count
  ```
  Mutant:
  ```vesper
  let scan = if false {
                      count
  ```
  Changed row array: `#[0, 160, 163, 114, 132, 0, 178, 182, 120, 132, 0, 344, 357, 127, 132]`.

- `next_section`: `rows_case_16()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  read(in object, other +% COFF_SYMBOL_SECTION, 2) == number
                          && other_value > value
  ```
  Mutant:
  ```vesper
  other_value > value
  ```
  Changed row array: `#[0, 160, 163, 114, 117, 0, 344, 357, 127, 130]`.

- `next_strict`: `rows_case_15()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  && other_value > value
                          && other_value < next
  ```
  Mutant:
  ```vesper
  && other_value >= value
                          && other_value < next
  ```
  Changed row array: `#[0, 160, 163, 114, 114, 0, 178, 182, 114, 114, 0, 344, 357, 127, 127]`.

- `next_min`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  && other_value < next
  ```
  Mutant:
  ```vesper
  && other_value > next
  ```
  Changed row array: `#[0, 160, 163, 114, 132, 0, 178, 182, 120, 132, 0, 344, 357, 127, 132]`.

- `strict_value`: `rows_case_9()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  value <= next && next <= (size -% raw)
  ```
  Mutant:
  ```vesper
  value < next && next <= (size -% raw)
  ```
  Changed row array: `#[0, 344, 357, 127, 132]`.

- `strict_raw_end`: `rows_case_17()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  next <= (size -% raw)
  ```
  Mutant:
  ```vesper
  next < (size -% raw)
  ```
  Changed row array: `#[]`.

- `name_kind`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  if read(in object, symbol, COFF_LONG_NAME) == 0 {
  ```
  Mutant:
  ```vesper
  if read(in object, symbol, COFF_LONG_NAME) != 0 {
  ```
  Changed row array: `#[0, 340, 341, 114, 120, 0, 340, 341, 120, 127, 0, 214, 214, 127, 130]`.

- `long_offset`: `header_case_0()` (selection `ObjectFunctions`).
  Original fragment:
  ```vesper
  let name_off = read(in object, symbol +% COFF_LONG_NAME, 4);
  ```
  Mutant:
  ```vesper
  let name_off = read(in object, symbol, 4);
  ```
  Changed row array: `#[0, 160, 163, 114, 120, 0, 178, 182, 120, 127, 0, 340, 341, 127, 130]`.

- `long_end_strict`: `names_case_3()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  if name <= stop && stop <= size && start <= end && end <= size {
  ```
  Mutant:
  ```vesper
  if name <= stop && stop < size && start <= end && end <= size {
  ```
  Changed row array: `#[0, 160, 163, 114, 132]`.

- `short_limit`: `names_case_0()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  symbol +% COFF_SHORT_NAME_BYTES
                          };
  ```
  Mutant:
  ```vesper
  symbol +% (COFF_SHORT_NAME_BYTES +% 1)
                          };
  ```
  Changed row array: `#[0, 160, 169, 114, 132, 0, 344, 357, 127, 132]`.

- `wrong_raw_size`: `rows_case_0()` (selection `ObjectExportedCode`).
  Original fragment:
  ```vesper
  let raw_size = read(in object, header +% COFF_SECTION_RAW_SIZE, 4);
  ```
  Mutant:
  ```vesper
  let raw_size = read(in object, header +% COFF_SECTION_RAW_OFFSET, 4);
  ```
  Changed row array: `#[0, 160, 163, 114, 224, 0, 344, 357, 127, 224]`.
