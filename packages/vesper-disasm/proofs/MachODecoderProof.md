# Source-linked Mach-O symbol decoding (Chapter 1 item 23)

These proof files import the normal Lean output of the unchanged Mach-O
branch of the production disassembly reader in
`packages/vesper-disasm/src/object.ves`: `macho_symbols`, `read`,
`name_end`, span/table guards, `push_row`, `object_format`,
`selected`, `object_field`, and their constants. Architecture constants
come from `packages/vesper-disasm/src/listing.ves`; the test-only hex-byte
utility comes from `packages/vesper-disasm/src/text.ves`. The fixture's
`decode_macho` dispatches only the Mach-O64 prefix to that branch of
`object_symbols`; the other formats and `symbol_named` are omitted.

## Proof scope and premises

`MachODecoderProof.lean` gives finite-fuel continuation equations for
section scan initialization, its 255-section cap, appending an exact
section-header offset and advancing the cursor, the strict minimum
update after the preceding same-section and greater-than-current-value
tests, forward compaction's source/destination write and cursor advance,
and truncation. The equations hold over arbitrary remaining finite fuel
and actual UInt64 operations. Interpreting the modular arithmetic as
valid object byte intervals requires the existing span and table guards,
valid supplied section/header/cursor bounds and nonwrapping addressing;
the individual block equations do not derive all initial parse invariants
or prove arbitrary traversal termination.

The decoder retains earlier discovered tables when a later command is
malformed; the last admitted symbol-table command supplies the table.
Section rows occupy a prefix until function/data rows are compacted.
Symbols with STAB bits or non-section kind are excluded from publication;
the listing's raw next-value scan can still use an unselected or STAB
record in the same section. Non-listing selections extend to section end.
The name is bounded by the object size, not the declared string-table
size; decorated names remain raw bytes. Empty ranges and names may be
admitted; this does not certify callable functions. The proof is not a
complete Mach-O conformance, all-format decoding, relocation, metadata
provenance, ABI, or macOS instruction-execution theorem.

`MachODirectProof.lean` states exact full five-word arrays for 42
synthetic byte inputs and all four selections for each of two actual
Mach-O relocatables. Its raw arrays are independent of the test hex
utility; the production decoder remains unchanged. It complements, not
replaces, the separate generic guard/selection, ELF and COFF proofs.

## Synthetic replay

Save the exact source below as `main.ves`. The pinned Vesper CLI should
check it, and the evaluator, JIT and native binary should each return
42. Emit `vesper emit main.ves --emit lean -o MachODecoderExtract.lean`.
Compile the emitted module with Lean 4.37.1
(`lean -o MachODecoderExtract.olean MachODecoderExtract.lean`); load
both proof files with the module on Lean's search path. The named replay
fuel bounds the concrete evaluator; axiom reports should contain only
ordinary Lean axioms.

The synthetic 640-byte image has a 32-byte header, segment command at
32 (232 bytes, two section headers at104 and184), symbol-table command
at264, code at320 (24 bytes), data at352 (16 bytes), nine 16-byte
nlist records at384 and strings at544. This deliberately covers
admitted malformed byte subsets, not only fully valid objects.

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
const MACHO_CPU: u64 = 4;
const MACHO_CPU_X86_64: u64 = 0x01000007;
const MACHO_CPU_ARM64: u64 = 0x0100000c;
const MACHO_COMMAND_COUNT: u64 = 0x10;
const MACHO_HEADER_BYTES: u64 = 0x20;
const MACHO_COMMAND_SIZE: u64 = 4;
const MACHO_SEGMENT_64: u64 = 0x19;
const MACHO_SYMTAB: u64 = 2;
const MACHO_SEGMENT_SECTION_COUNT: u64 = 0x40;
const MACHO_SEGMENT_HEADER_BYTES: u64 = 0x48;
const MACHO_SECTION_BYTES: u64 = 0x50;
const MACHO_SECTION_ADDRESS: u64 = 0x20;
const MACHO_SECTION_SIZE: u64 = 0x28;
const MACHO_SECTION_OFFSET: u64 = 0x30;
const MACHO_SECTION_FLAGS: u64 = 0x40;
const MACHO_CODE_FLAGS: u64 = 0x80000400;
const MACHO_SYMBOL_OFFSET: u64 = 8;
const MACHO_SYMBOL_COUNT: u64 = 0xc;
const MACHO_STRING_OFFSET: u64 = 0x10;
const MACHO_NLIST_BYTES: u64 = 0x10;
const MACHO_N_TYPE: u64 = 4;
const MACHO_N_SECT: u64 = 5;
const MACHO_N_VALUE: u64 = 8;
const MACHO_STAB_MASK: u64 = 0xe0;
const MACHO_TYPE_MASK: u64 = 0x0e;
const MACHO_TYPE_SECTION: u64 = 0x0e;
const MACHO_EXTERNAL: u64 = 1;
const MACHO_MAX_SECTIONS: u64 = 0xff;
const COFF_MACHINE_AMD64: u64 = 0x8664;
const COFF_MACHINE_ARM64: u64 = 0xaa64;
const MACHO_COMMAND_HEADER_BYTES: u64 = 8;
const MACHO_SYMTAB_BYTES: u64 = 0x18;
const U64_MAX: u64 = 0xffffffffffffffff;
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

fn macho_symbols(in object: Slice[u8], selection: Symbols) -> ChunkSeq[u64] {
    let mut rows = ChunkSeq::new[u64]();
    let size = object.len();
    if size < MACHO_HEADER_BYTES {
        return rows;
    }
    let cpu = read(in object, MACHO_CPU, 4);
    let arch = if cpu == MACHO_CPU_X86_64 {
        ARCH_X86_64
    } else if cpu == MACHO_CPU_ARM64 {
        ARCH_AARCH64
    } else {
        return rows;
    };
    // Prefix the result with the section offsets, then compact the function
    // rows once. Only the first 255 sections have one-byte symbol indices.
    let mut symbol_table: u64 = 0;
    let mut symbol_count: u64 = 0;
    let mut strings: u64 = 0;
    let mut command = MACHO_HEADER_BYTES;
    let commands = read(in object, MACHO_COMMAND_COUNT, 4);
    for _c in 0..commands {
        if !span_in_bounds(command, MACHO_COMMAND_HEADER_BYTES, size) {
            break;
        }
        let kind = read(in object, command, 4);
        let command_size = read(in object, command +% MACHO_COMMAND_SIZE, 4);
        if command_size < MACHO_COMMAND_HEADER_BYTES
            || !span_in_bounds(command, command_size, size)
        {
            break;
        }
        if kind == MACHO_SEGMENT_64 && command_size >= MACHO_SEGMENT_HEADER_BYTES {
            let count = read(in object, command +% MACHO_SEGMENT_SECTION_COUNT, 4);
            let max_sec = (command_size -% MACHO_SEGMENT_HEADER_BYTES) / MACHO_SECTION_BYTES;
            let sec_n = if count < max_sec { count } else { max_sec };
            for k in 0..sec_n {
                if rows.len() >= MACHO_MAX_SECTIONS {
                    break;
                }
                rows.push((command +% MACHO_SEGMENT_HEADER_BYTES) +% (k *% MACHO_SECTION_BYTES));
            }
        } else if kind == MACHO_SYMTAB && command_size >= MACHO_SYMTAB_BYTES {
            symbol_table = read(in object, command +% MACHO_SYMBOL_OFFSET, 4);
            symbol_count = read(in object, command +% MACHO_SYMBOL_COUNT, 4);
            strings = read(in object, command +% MACHO_STRING_OFFSET, 4);
        }
        command = command +% command_size;
    }
    let sections = rows.len();
    if !table_in_bounds(symbol_table, symbol_count, MACHO_NLIST_BYTES, size) {
        symbol_count = 0;
    }
    for k in 0..symbol_count {
        let symbol = symbol_table +% (k *% MACHO_NLIST_BYTES);
        let kind = read(in object, symbol +% MACHO_N_TYPE, 1);
        if (kind & MACHO_STAB_MASK) != 0 || (kind & MACHO_TYPE_MASK) != MACHO_TYPE_SECTION {
            continue;
        }
        let number = read(in object, symbol +% MACHO_N_SECT, 1);
        if number == 0 || number > sections {
            continue;
        }
        let header = rows.try_get(number -% 1).unwrap_or(0);
        let code = (read(in object, header +% MACHO_SECTION_FLAGS, 4) & MACHO_CODE_FLAGS) != 0;
        if !selected(selection, code, (kind & MACHO_EXTERNAL) != 0) {
            continue;
        }
        let address = read(in object, header +% MACHO_SECTION_ADDRESS, 8);
        let section_size = read(in object, header +% MACHO_SECTION_SIZE, 8);
        if section_size > (U64_MAX -% address) {
            continue;
        }
        let section_end = address +% section_size;
        let value = read(in object, symbol +% MACHO_N_VALUE, 8);
        // The code runs to the next symbol in the section.
        let mut next = section_end;
        let scan = if selection == Symbols::ObjectFunctions {
            symbol_count
        } else {
            0
        };
        for j in 0..scan {
            let other = symbol_table +% (j *% MACHO_NLIST_BYTES);
            let other_value = read(in object, other +% MACHO_N_VALUE, 8);
            if read(in object, other +% MACHO_N_SECT, 1) == number
                && other_value > value
                && other_value < next
            {
                next = other_value;
            }
        }
        let offset = read(in object, header +% MACHO_SECTION_OFFSET, 4);
        if value < address || value > next || offset > size {
            continue;
        }
        let rel_start = value -% address;
        let rel_end = next -% address;
        if rel_end > (size -% offset) {
            continue;
        }
        let start = offset +% rel_start;
        let end = offset +% rel_end;
        let name_off = read(in object, symbol, 4);
        if !span_in_bounds(strings, name_off, size) || (strings +% name_off) >= size {
            continue;
        }
        let name = strings +% name_off;
        push_row(inout rows, arch, name, name_end(in object, name, size), start, end);
    }
    let end = rows.len();
    let result_len = end -% sections;
    for i in 0..result_len {
        let value = rows.try_get(sections +% i).unwrap_or(0);
        let _ = rows.try_set(i, value);
    }
    rows.truncate(result_len);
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
fn image()->ChunkSeq[u8] {bytes_from_hex(in "cffaedfe0700000100000000010000000200000000010000000000000000000019000000e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000180000000000000040010000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000010000000000000006001000000000000000000000000000000000000000000000000000000000000020000001800000080010000090000002002000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000f0100000210000000000000080000000e0100000810000000000000100000000f0100001010000000000000180000000e0200000120000000000000200000000f020000062000000000000028000000ef010000141000000000000030000000010000000110000000000000380000000f03000003100000000000004000000001010000171000000000000000000000000000000000000000000000005f666f6f0000005f707269760000005f6c6f6e670000005f6c6f63616c00005f646174610000005f737461620000005f756e64656600005f626164000000005f6f746865720000000000000000000000000000000000000000000000000000")}
fn decode_macho(in bytes:Slice[u8],kind:Symbols)->ChunkSeq[u64] {
    if object_format(in bytes)!=ObjectFormat::MachO64 {return ChunkSeq::new[u64]();}
    macho_symbols(in bytes,kind)
}
fn row_is(in rows:Slice[u64],i:u64,arch:u64,name:u64,stop:u64,start:u64,end:u64)->bool {
    object_field(in rows,i,OBJECT_ARCH)==arch && object_field(in rows,i,OBJECT_NAME_START)==name &&
    object_field(in rows,i,OBJECT_NAME_END)==stop && object_field(in rows,i,OBJECT_CODE_START)==start &&
    object_field(in rows,i,OBJECT_CODE_END)==end
}
// exact code rows
fn header_case_0()->bool {
    let bytes=image();
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// ARM64 rows
fn header_case_1()->bool {
    let mut bytes=image();
    let _=bytes.try_set(4,12);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,1,545,549,322,328) && row_is(in rows,1,1,552,557,328,336) && row_is(in rows,2,1,560,565,336,340)
}
// bad magic
fn header_case_2()->bool {
    let mut bytes=image();
    let _=bytes.try_set(0,0);
    let _=bytes.try_set(1,0);
    let _=bytes.try_set(2,0);
    let _=bytes.try_set(3,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// unknown CPU
fn header_case_3()->bool {
    let mut bytes=image();
    let _=bytes.try_set(7,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// short header
fn header_case_4()->bool {
    let mut bytes=image();
    bytes.truncate(31);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// command count zero
fn header_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(16,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// segment command below header
fn header_case_6()->bool {
    let mut bytes=image();
    let _=bytes.try_set(36,7);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// segment command exceeds file
fn header_case_7()->bool {
    let mut bytes=image();
    let _=bytes.try_set(36,231);
    let _=bytes.try_set(37,3);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// section count limited by command
fn header_case_8()->bool {
    let mut bytes=image();
    let _=bytes.try_set(96,100);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// one declared section
fn header_case_9()->bool {
    let mut bytes=image();
    let _=bytes.try_set(96,1);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// one section no data
fn header_case_10()->bool {
    let mut bytes=image();
    let _=bytes.try_set(96,1);
    let rows=decode_macho(in bytes,Symbols::ObjectExportedData);
    rows.len()==0
}
// short symtab command
fn header_case_11()->bool {
    let mut bytes=image();
    let _=bytes.try_set(268,23);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// unknown symtab command
fn header_case_12()->bool {
    let mut bytes=image();
    let _=bytes.try_set(264,3);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// symbol table exceeds object
fn header_case_13()->bool {
    let mut bytes=image();
    let _=bytes.try_set(276,100);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// malformed third command preserves prior tables
fn header_case_14()->bool {
    let mut bytes=image();
    let _=bytes.try_set(16,3);
    let _=bytes.try_set(288,9);
    let _=bytes.try_set(292,7);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// later symtab wins
fn header_case_15()->bool {
    let mut bytes=image();
    let _=bytes.try_set(16,3);
    let _=bytes.try_set(288,2);
    let _=bytes.try_set(292,24);
    let _=bytes.try_set(296,128);
    let _=bytes.try_set(297,1);
    let _=bytes.try_set(300,1);
    let _=bytes.try_set(304,32);
    let _=bytes.try_set(305,2);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==5 && row_is(in rows,0,0,545,549,322,344)
}
// exported code clips section end
fn rows_case_0()->bool {
    let bytes=image();
    let rows=decode_macho(in bytes,Symbols::ObjectExportedCode);
    rows.len()==10 && row_is(in rows,0,0,545,549,322,344) && row_is(in rows,1,0,560,565,336,344)
}
// exported data
fn rows_case_1()->bool {
    let bytes=image();
    let rows=decode_macho(in bytes,Symbols::ObjectExportedData);
    rows.len()==5 && row_is(in rows,0,0,576,581,358,368)
}
// local data
fn rows_case_2()->bool {
    let bytes=image();
    let rows=decode_macho(in bytes,Symbols::ObjectLocalData);
    rows.len()==5 && row_is(in rows,0,0,568,574,353,368)
}
// STAB not published but bounds listing
fn rows_case_3()->bool {
    let mut bytes=image();
    let _=bytes.try_set(468,15);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==20 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340) && row_is(in rows,3,0,584,589,340,343)
}
// raw STAB another section no longer bounds
fn rows_case_4()->bool {
    let mut bytes=image();
    let _=bytes.try_set(469,2);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,343)
}
// raw nonsection may bound
fn rows_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(472,25);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,343)
}
// equal next value ignored
fn rows_case_6()->bool {
    let mut bytes=image();
    let _=bytes.try_set(472,16);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,343)
}
// before address rejected
fn rows_case_7()->bool {
    let mut bytes=image();
    let _=bytes.try_set(392,255);
    let _=bytes.try_set(393,15);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// past section end rejected
fn rows_case_8()->bool {
    let mut bytes=image();
    let _=bytes.try_set(424,25);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,340)
}
// section end exact empty row
fn rows_case_9()->bool {
    let mut bytes=image();
    let _=bytes.try_set(424,24);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,340) && row_is(in rows,2,0,560,565,344,344)
}
// zero section index refuses
fn rows_case_10()->bool {
    let mut bytes=image();
    let _=bytes.try_set(389,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// out-of-range section index refuses
fn rows_case_11()->bool {
    let mut bytes=image();
    let _=bytes.try_set(389,3);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// unknown type not published
fn rows_case_12()->bool {
    let mut bytes=image();
    let _=bytes.try_set(388,1);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// section flags mark data not code
fn rows_case_13()->bool {
    let mut bytes=image();
    let _=bytes.try_set(169,0);
    let _=bytes.try_set(171,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// alternate instruction flag accepted
fn rows_case_14()->bool {
    let mut bytes=image();
    let _=bytes.try_set(171,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// section address overflow refuses
fn rows_case_15()->bool {
    let mut bytes=image();
    let _=bytes.try_set(136,240);
    let _=bytes.try_set(137,255);
    let _=bytes.try_set(138,255);
    let _=bytes.try_set(139,255);
    let _=bytes.try_set(140,255);
    let _=bytes.try_set(141,255);
    let _=bytes.try_set(142,255);
    let _=bytes.try_set(143,255);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// section file offset beyond object
fn rows_case_16()->bool {
    let mut bytes=image();
    let _=bytes.try_set(152,129);
    let _=bytes.try_set(153,2);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// section relative bound on object
fn rows_case_17()->bool {
    let mut bytes=image();
    let _=bytes.try_set(152,123);
    let _=bytes.try_set(153,2);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// section range exact file end for exported
fn rows_case_18()->bool {
    let mut bytes=image();
    let _=bytes.try_set(152,104);
    let _=bytes.try_set(153,2);
    let rows=decode_macho(in bytes,Symbols::ObjectExportedCode);
    rows.len()==10 && row_is(in rows,0,0,545,549,618,640) && row_is(in rows,1,0,560,565,632,640)
}
// name offset object-end equality refuses
fn names_case_0()->bool {
    let mut bytes=image();
    let _=bytes.try_set(384,96);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// name offset beyond object refuses
fn names_case_1()->bool {
    let mut bytes=image();
    let _=bytes.try_set(384,97);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==10 && row_is(in rows,0,0,552,557,328,336) && row_is(in rows,1,0,560,565,336,340)
}
// string start exceeds object
fn names_case_2()->bool {
    let mut bytes=image();
    let _=bytes.try_set(280,129);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==0
}
// zero string offset admits empty name
fn names_case_3()->bool {
    let mut bytes=image();
    let _=bytes.try_set(384,0);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,544,544,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// unterminated name stops at object end
fn names_case_4()->bool {
    let mut bytes=image();
    let _=bytes.try_set(384,93);
    let _=bytes.try_set(637,65);
    let _=bytes.try_set(638,66);
    let _=bytes.try_set(639,67);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,637,640,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// declared string size not checked
fn names_case_5()->bool {
    let mut bytes=image();
    let _=bytes.try_set(284,1);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==15 && row_is(in rows,0,0,545,549,322,328) && row_is(in rows,1,0,552,557,328,336) && row_is(in rows,2,0,560,565,336,340)
}
// name truncated at actual object
fn names_case_6()->bool {
    let mut bytes=image();
    bytes.truncate(547);
    let rows=decode_macho(in bytes,Symbols::ObjectFunctions);
    rows.len()==5 && row_is(in rows,0,0,545,547,322,328)
}
fn main()->u64 {
    if !header_case_0(){return 101;}
    if !header_case_1(){return 102;}
    if !header_case_2(){return 103;}
    if !header_case_3(){return 104;}
    if !header_case_4(){return 105;}
    if !header_case_5(){return 106;}
    if !header_case_6(){return 107;}
    if !header_case_7(){return 108;}
    if !header_case_8(){return 109;}
    if !header_case_9(){return 110;}
    if !header_case_10(){return 111;}
    if !header_case_11(){return 112;}
    if !header_case_12(){return 113;}
    if !header_case_13(){return 114;}
    if !header_case_14(){return 115;}
    if !header_case_15(){return 116;}
    if !rows_case_0(){return 117;}
    if !rows_case_1(){return 118;}
    if !rows_case_2(){return 119;}
    if !rows_case_3(){return 120;}
    if !rows_case_4(){return 121;}
    if !rows_case_5(){return 122;}
    if !rows_case_6(){return 123;}
    if !rows_case_7(){return 124;}
    if !rows_case_8(){return 125;}
    if !rows_case_9(){return 126;}
    if !rows_case_10(){return 127;}
    if !rows_case_11(){return 128;}
    if !rows_case_12(){return 129;}
    if !rows_case_13(){return 130;}
    if !rows_case_14(){return 131;}
    if !rows_case_15(){return 132;}
    if !rows_case_16(){return 133;}
    if !rows_case_17(){return 134;}
    if !rows_case_18(){return 135;}
    if !names_case_0(){return 136;}
    if !names_case_1(){return 137;}
    if !names_case_2(){return 138;}
    if !names_case_3(){return 139;}
    if !names_case_4(){return 140;}
    if !names_case_5(){return 141;}
    if !names_case_6(){return 142;}
    42
}

```

## Actual object replay

Build the following with the pinned Vesper CLI for
`x86_64-apple-darwin` and `aarch64-apple-darwin` as a simple library
with `--lib --lib-name chapter_macho --simple`.

```vesper
fn square(x:u64)->u64 {x*%x}
pub fn total(x:u64)->u64 {square(x)+%7}
```

Independent raw little-endian header/command/nlist field reads of the
exact fixtures represented in the direct proof yield the following
metadata. The section address is zero in both; the code flags are
0x80000400. Both objects have three load commands, with LC_SEGMENT_64
at32, LC_SYMTAB at184 and the other command at208.

| Target | Object bytes | text offset/size | symtab offset/count | string offset/size | private value/name | exported value/name |
|---|---:|---:|---:|---:|---|---|
| x86-64 | 408 | 288/28 | 320/2 | 352/56 | 0, [353,378) | 16, [379,406) |
| Arm64 | 400 | 288/20 | 312/2 | 344/56 | 0, [345,370) | 8, [371,398) |

The private name is `_vesper_function_0_square` (type 0x0e), the
exported name is `_vesper_chapter_macho_total` (type 0x0f), both
section1. Therefore function code intervals are [288,304), [304,316)
for x86-64 and [288,296), [296,308) for Arm64. Exported-code retains only
the second row, and both data selections are empty. Replace the synthetic
test functions and main with the following actual input controls, retaining
the same production closure and helper functions. The Linux host scanner,
not the foreign target object, should execute and return42.

```vesper
fn actual_0()->bool {let bytes=bytes_from_hex(in "cffaedfe0700000103000000010000000300000000010000002000000000000019000000980000000000000000000000000000000000000000000000000000001c0000000000000020010000000000001c00000000000000070000000700000001000000000000005f5f74657874000000000000000000005f5f544558540000000000000000000000000000000000001c0000000000000020010000040000000000000000000000000400800000000000000000000000000200000018000000400100000200000060010000380000000b00000050000000000000000100000001000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480fafff4889f8c30000000000000000480fafff4883c7074889f8c300000000010000000e01000000000000000000001b0000000f0100001000000000000000005f7665737065725f66756e6374696f6e5f305f737175617265005f7665737065725f636861707465725f6d6163686f5f746f74616c0000");
let row0=decode_macho(in bytes,Symbols::ObjectFunctions);
let row1=decode_macho(in bytes,Symbols::ObjectExportedCode);
let row2=decode_macho(in bytes,Symbols::ObjectExportedData);
let row3=decode_macho(in bytes,Symbols::ObjectLocalData);
row0.len()==10&& row_is(in row0,0,0,353,378,288,304)&& row_is(in row0,1,0,379,406,304,316) && row1.len()==5&& row_is(in row1,0,0,379,406,304,316) && row2.len()==0 && row3.len()==0}
fn actual_1()->bool {let bytes=bytes_from_hex(in "cffaedfe0c0000010000000001000000030000000001000000200000000000001900000098000000000000000000000000000000000000000000000000000000140000000000000020010000000000001400000000000000070000000700000001000000000000005f5f74657874000000000000000000005f5f54455854000000000000000000000000000000000000140000000000000020010000020000000000000000000000000400800000000000000000000000000200000018000000380100000200000058010000380000000b00000050000000000000000100000001000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c009bc0035fd6007c009b001c0091c0035fd600000000010000000e01000000000000000000001b0000000f0100000800000000000000005f7665737065725f66756e6374696f6e5f305f737175617265005f7665737065725f636861707465725f6d6163686f5f746f74616c0000");
let row0=decode_macho(in bytes,Symbols::ObjectFunctions);
let row1=decode_macho(in bytes,Symbols::ObjectExportedCode);
let row2=decode_macho(in bytes,Symbols::ObjectExportedData);
let row3=decode_macho(in bytes,Symbols::ObjectLocalData);
row0.len()==10&& row_is(in row0,0,1,345,370,288,296)&& row_is(in row0,1,1,371,398,296,308) && row1.len()==5&& row_is(in row1,0,1,371,398,296,308) && row2.len()==0 && row3.len()==0}
fn main()->u64 {if actual_0()&&actual_1(){42}else{100}}
```

## Mutation controls

For each source change below apply exactly one replacement to the
production closure in the synthetic fixture. The indicated case
should reject the change. The complete changed array is the expected
output of the mutated decoder on the same bytes; its original direct
equality should not hold. The mutations do not change repository
production behavior.

### wrong_magic

Case `header_case_0`:

Before:
```vesper
if magic == MACHO_MAGIC {
```
After:
```vesper
if magic == ELF_MAGIC {
```

Changed row words: `[]`.

### wrong_arm_cpu

Case `header_case_1`:

Before:
```vesper
ARCH_AARCH64
    } else {
        return rows;
```
After:
```vesper
ARCH_X86_64
    } else {
        return rows;
```

Changed row words: `[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340]`.

### skip_commands

Case `header_case_0`:

Before:
```vesper
let commands = read(in object, MACHO_COMMAND_COUNT, 4);
```
After:
```vesper
let commands = 0;
```

Changed row words: `[]`.

### wrong_segment

Case `header_case_0`:

Before:
```vesper
if kind == MACHO_SEGMENT_64 &&
```
After:
```vesper
if kind == MACHO_SYMTAB &&
```

Changed row words: `[]`.

### wrong_count

Case `header_case_0`:

Before:
```vesper
let count = read(in object, command +% MACHO_SEGMENT_SECTION_COUNT, 4);
```
After:
```vesper
let count = 0;
```

Changed row words: `[]`.

### reverse_clamp

Case `header_case_10`:

Before:
```vesper
let sec_n = if count < max_sec { count } else { max_sec };
```
After:
```vesper
let sec_n = if count < max_sec { max_sec } else { count };
```

Changed row words: `[0,576,581,358,368]`.

### one_section

Case `rows_case_1`:

Before:
```vesper
if rows.len() >= MACHO_MAX_SECTIONS {
```
After:
```vesper
if rows.len() >= 1 {
```

Changed row words: `[]`.

### wrong_section_stride

Case `rows_case_1`:

Before:
```vesper
k *% MACHO_SECTION_BYTES
```
After:
```vesper
k *% MACHO_SEGMENT_HEADER_BYTES
```

Changed row words: `[]`.

### wrong_symtab

Case `header_case_0`:

Before:
```vesper
} else if kind == MACHO_SYMTAB &&
```
After:
```vesper
} else if kind == MACHO_SEGMENT_64 &&
```

Changed row words: `[]`.

### wrong_symbol_count

Case `header_case_0`:

Before:
```vesper
symbol_count = read(in object, command +% MACHO_SYMBOL_COUNT, 4);
```
After:
```vesper
symbol_count = 0;
```

Changed row words: `[]`.

### first_symtab

Case `header_case_15`:

Before:
```vesper
} else if kind == MACHO_SYMTAB && command_size >= MACHO_SYMTAB_BYTES {
```
After:
```vesper
} else if kind == MACHO_SYMTAB && command_size >= MACHO_SYMTAB_BYTES && symbol_count == 0 {
```

Changed row words: `[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340]`.

### bad_command_step

Case `header_case_0`:

Before:
```vesper
command = command +% command_size;
```
After:
```vesper
command = command +% MACHO_COMMAND_HEADER_BYTES;
```

Changed row words: `[]`.

### ignore_stab

Case `header_case_0`:

Before:
```vesper
(kind & MACHO_STAB_MASK) != 0 || 
```
After:
```vesper

```

Changed row words: `[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340,0,584,589,340,343]`.

### wrong_kind

Case `header_case_0`:

Before:
```vesper
(kind & MACHO_TYPE_MASK) != MACHO_TYPE_SECTION
```
After:
```vesper
(kind & MACHO_TYPE_MASK) == MACHO_TYPE_SECTION
```

Changed row words: `[0,608,614,343,344]`.

### wrong_section_index

Case `header_case_0`:

Before:
```vesper
rows.try_get(number -% 1)
```
After:
```vesper
rows.try_get(number)
```

Changed row words: `[]`.

### wrong_code_flag

Case `header_case_0`:

Before:
```vesper
& MACHO_CODE_FLAGS) != 0
```
After:
```vesper
& MACHO_CODE_FLAGS) == 0
```

Changed row words: `[0,568,574,353,358,0,576,581,358,368]`.

### wrong_external

Case `rows_case_0`:

Before:
```vesper
(kind & MACHO_EXTERNAL) != 0
```
After:
```vesper
(kind & MACHO_EXTERNAL) == 0
```

Changed row words: `[0,552,557,328,344]`.

### skip_next

Case `header_case_0`:

Before:
```vesper
let scan = if selection == Symbols::ObjectFunctions {
```
After:
```vesper
let scan = if selection != Symbols::ObjectFunctions {
```

Changed row words: `[0,545,549,322,344,0,552,557,328,344,0,560,565,336,344]`.

### wrong_next_section

Case `header_case_0`:

Before:
```vesper
read(in object, other +% MACHO_N_SECT, 1) == number
```
After:
```vesper
read(in object, other +% MACHO_N_SECT, 1) != number
```

Changed row words: `[0,545,549,322,323,0,552,557,328,344,0,560,565,336,344]`.

### equal_next

Case `header_case_0`:

Before:
```vesper
other_value > value
```
After:
```vesper
other_value >= value
```

Changed row words: `[0,545,549,322,322,0,552,557,328,328,0,560,565,336,336]`.

### largest_next

Case `header_case_0`:

Before:
```vesper
other_value < next
```
After:
```vesper
other_value > next
```

Changed row words: `[0,545,549,322,344,0,552,557,328,344,0,560,565,336,344]`.

### ignore_before_address

Case `rows_case_7`:

Before:
```vesper
if value < address || value > next || offset > size {
```
After:
```vesper
if value > next || offset > size {
```

Changed row words: `[0,545,549,319,328,0,552,557,328,336,0,560,565,336,340]`.

### ignore_end_bound

Case `rows_case_17`:

Before:
```vesper
if rel_end > (size -% offset) {
```
After:
```vesper
if false {
```

Changed row words: `[0,545,549,637,643,0,552,557,643,651,0,560,565,651,655]`.

### allow_end_name

Case `names_case_0`:

Before:
```vesper
(strings +% name_off) >= size
```
After:
```vesper
(strings +% name_off) > size
```

Changed row words: `[0,640,640,322,328,0,552,557,328,336,0,560,565,336,340]`.

### wrong_name_offset

Case `header_case_0`:

Before:
```vesper
let name = strings +% name_off;
```
After:
```vesper
let name = strings;
```

Changed row words: `[0,544,544,322,328,0,544,544,328,336,0,544,544,336,340]`.

### wrong_compaction

Case `header_case_0`:

Before:
```vesper
rows.try_get(sections +% i)
```
After:
```vesper
rows.try_get(i)
```

Changed row words: `[104,184,0,545,549,322,328,0,552,557,328,336,0,560,565]`.

### wrong_truncate

Case `header_case_0`:

Before:
```vesper
rows.truncate(result_len);
```
After:
```vesper
rows.truncate(end);
```

Changed row words: `[0,545,549,322,328,0,552,557,328,336,0,560,565,336,340,336,340]`.
