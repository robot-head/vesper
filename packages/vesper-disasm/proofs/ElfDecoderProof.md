# Source-linked ELF symbol decoding (Chapter 1 item 23)

The proofs import the normal Lean extraction of the actual ELF reader
from `packages/vesper-disasm/src/object.ves`: `elf_symbols`, `read`,
`name_end`, `push_row`, `object_format`, `selected`, `object_field`,
and the existing span/table guards and constants. The architecture
constants come from `packages/vesper-disasm/src/listing.ves`.
The fixture `decode_elf` dispatches only the ELF64 prefix to the actual
reader, as the corresponding branch of `object_symbols` does. It returns
no rows for other prefixes, rather than including the Mach-O and COFF
readers in this proof.

## Scope

The symbolic equations describe actual emitted finite-fuel read
initialization, loop terminal and little-endian byte incorporation, the
name scan's limit and byte step (missing bytes default to zero), and
actual checked value-offset, symbol size/section end, name-offset and
range admission, and row appending block equations. The symbolic
continuations supply the indicated actual reads and name scan completion;
the row array is appended in physical field order. They are equations
over the actual emitted functions, not a duplicate decoder implementation.
The words use wrapping arithmetic; to interpret them as bounded byte
ranges, the validated section/table spans and nonwrapping size/index
premises must apply. This proof does not replace the previous
span/table guard and export/local visibility theorems.

The synthetic byte cases below intentionally form just the supported
header/section/symbol subset, not comprehensive valid ELF files. They
exercise the admitted class/data/machine, symbol table and linked string
table, selected symbol types and visibility, nonempty or clipped ranges,
the valid empty range at a section end, zero/oversize symbol lengths,
empty names and bounded nonterminated names, and refusals of malformed
specific fields. A zero-length code row is not an exported callable
definition: later consumers must check positive length. The actual
reader's rules are not a complete ELF conformance validator. The proof
does not establish arbitrary loop termination or all-format decoding,
symbol table provenance, cryptographic authenticity, relocations,
actual call ABI, or instruction semantics.

`ElfDecoderProof.lean` contains the symbolic equations and a concrete
original source observer. `ElfDirectProof.lean` supplies independent
direct byte-array inputs to the *unchanged emitted* decoder and asserts
exact complete returned row arrays, rather than only the fixture
observers' Booleans. The direct synthetic base bytes correspond to the
source fixture's `image`; the direct patches/truncations mirror each
source control's explicitly named field edits. The direct actual object
fixtures contain exact bytes of the compiler's two ELF objects and
check all function rows against their independent section, string and
symbol table offsets.

## Replay

Use the pinned Vesper compiler to check the standalone source below as
`main.ves`, then normal-emit its Lean module (`vesper emit main.ves --emit
lean -o ElfDecoderExtract.lean`). Compile that file with Lean 4.37.1
(`lean -o ElfDecoderExtract.olean ElfDecoderExtract.lean`). Load both
proof files with the generated module in Lean's search path.
The entry point should return 42 using the evaluator, JIT, and native
execution. Lean's kernel should accept the equations and report only
ordinary axioms; the named concrete replay fuel is shared across each
proof's concrete equations.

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
const ELF_CLASS: u64 = 4;
const ELF_CLASS_64: u64 = 2;
const ELF_DATA: u64 = 5;
const ELF_DATA_LITTLE: u64 = 1;
const ELF_MACHINE: u64 = 0x12;
const ELF_MACHINE_X86_64: u64 = 0x3e;
const ELF_MACHINE_AARCH64: u64 = 0xb7;
const ELF_SECTION_OFFSET: u64 = 0x28;
const ELF_SECTION_SIZE: u64 = 0x3a;
const ELF_SECTION_COUNT: u64 = 0x3c;
const ELF_SH_TYPE: u64 = 4;
const ELF_SH_OFFSET: u64 = 0x18;
const ELF_SH_SIZE: u64 = 0x20;
const ELF_SH_LINK: u64 = 0x28;
const ELF_SH_ENTSIZE: u64 = 0x38;
const ELF_SYMTAB: u64 = 2;
const ELF_ST_NAME: u64 = 0;
const ELF_ST_INFO: u64 = 4;
const ELF_ST_SHNDX: u64 = 6;
const ELF_ST_VALUE: u64 = 8;
const ELF_ST_SIZE: u64 = 0x10;
const ELF_TYPE_MASK: u64 = 0xf;
const ELF_TYPE_FUNC: u64 = 2;
const ELF_TYPE_OBJECT: u64 = 1;
const ELF_BINDING_MASK: u64 = 0xf0;
const ELF_GLOBAL: u64 = 0x10;
const ELF_WEAK: u64 = 0x20;
const ELF_RESERVED_SECTIONS: u64 = 0xff00;
const MACHO_MAGIC: u64 = 0xfeedfacf;
const COFF_MACHINE_AMD64: u64 = 0x8664;
const COFF_MACHINE_ARM64: u64 = 0xaa64;
const ELF_HEADER_BYTES: u64 = 0x40;
const ELF_SH_MIN_BYTES: u64 = 0x40;
const ELF_SYM_MIN_BYTES: u64 = 0x18;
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

fn elf_symbols(in object: Slice[u8], selection: Symbols) -> ChunkSeq[u64] {
    let mut rows = ChunkSeq::new[u64]();
    let size = object.len();
    if size < ELF_HEADER_BYTES
        || read(in object, ELF_CLASS, 1) != ELF_CLASS_64
        || read(in object, ELF_DATA, 1) != ELF_DATA_LITTLE
    {
        return rows;
    }
    let machine = read(in object, ELF_MACHINE, MACHINE_BYTES);
    let arch = if machine == ELF_MACHINE_X86_64 {
        ARCH_X86_64
    } else if machine == ELF_MACHINE_AARCH64 {
        ARCH_AARCH64
    } else {
        return rows;
    };
    let sections = read(in object, ELF_SECTION_OFFSET, 8);
    let entry = read(in object, ELF_SECTION_SIZE, 2);
    let count = read(in object, ELF_SECTION_COUNT, 2);
    if entry < ELF_SH_MIN_BYTES || !table_in_bounds(sections, count, entry, size) {
        return rows;
    }
    for s in 0..count {
        let header = sections +% (s *% entry);
        if read(in object, header +% ELF_SH_TYPE, 4) != ELF_SYMTAB {
            continue;
        }
        let table = read(in object, header +% ELF_SH_OFFSET, 8);
        let table_size = read(in object, header +% ELF_SH_SIZE, 8);
        let symbol_bytes = read(in object, header +% ELF_SH_ENTSIZE, 8);
        if symbol_bytes < ELF_SYM_MIN_BYTES || !span_in_bounds(table, table_size, size) {
            continue;
        }
        let link = read(in object, header +% ELF_SH_LINK, 4);
        if link >= count {
            continue;
        }
        let strings_header = sections +% (link *% entry);
        let strings = read(in object, strings_header +% ELF_SH_OFFSET, 8);
        let strings_size = read(in object, strings_header +% ELF_SH_SIZE, 8);
        if !span_in_bounds(strings, strings_size, size) {
            continue;
        }
        let strings_end = strings +% strings_size;
        let symbols = table_size / symbol_bytes;
        for k in 0..symbols {
            let symbol = table +% (k *% symbol_bytes);
            let info = read(in object, symbol +% ELF_ST_INFO, 1);
            let code = (info & ELF_TYPE_MASK) == ELF_TYPE_FUNC;
            let binding = info & ELF_BINDING_MASK;
            if (!code && (info & ELF_TYPE_MASK) != ELF_TYPE_OBJECT)
                || !selected(selection, code, binding == ELF_GLOBAL || binding == ELF_WEAK)
            {
                continue;
            }
            let index = read(in object, symbol +% ELF_ST_SHNDX, 2);
            if index == 0 || index >= ELF_RESERVED_SECTIONS || index >= count {
                continue;
            }
            let home = sections +% (index *% entry);
            let home_start = read(in object, home +% ELF_SH_OFFSET, 8);
            let home_size = read(in object, home +% ELF_SH_SIZE, 8);
            if !span_in_bounds(home_start, home_size, size) {
                continue;
            }
            let value = read(in object, symbol +% ELF_ST_VALUE, 8);
            if value > home_size {
                continue;
            }
            let start = home_start +% value;
            let rem = home_size -% value;
            let sym_size = read(in object, symbol +% ELF_ST_SIZE, 8);
            let end = if sym_size == 0 || sym_size > rem {
                home_start +% home_size
            } else {
                start +% sym_size
            };
            let name_off = read(in object, symbol +% ELF_ST_NAME, 4);
            if start > end || end > size || name_off >= strings_size {
                continue;
            }
            let name = strings +% name_off;
            push_row(inout rows, arch, name, name_end(in object, name, strings_end), start, end);
        }
    }
    rows
}

const IMAGE_BYTES:u64=576;
const SECTION_TABLE:u64=64;
const SECTION_ENTRY:u64=64;
const TEXT_HEADER:u64=128;
const STRING_HEADER:u64=192;
const SYMBOL_HEADER:u64=256;
const TEXT_START:u64=320;
const TEXT_SIZE:u64=16;
const STRING_START:u64=336;
const STRING_SIZE:u64=32;
const SYMBOL_START:u64=384;
const SYMBOL_ENTRY:u64=24;
const SYMBOL_COUNT:u64=8;
const SYMBOL_SIZE:u64=192;
const HEADER_CASES:u64=13;
const TABLE_CASES:u64=13;
const ROW_CASES:u64=15;
fn put(inout bytes:ChunkSeq[u8],at:u64,count:u64,value:u64) {
    let mut chunk=value;
    for i in 0..count {
        let _=bytes.try_set(at+%i,wrapping_u8(chunk));
        chunk=chunk >> 8;
    }
}
fn image_header(inout bytes:ChunkSeq[u8]) {
    put(inout bytes,0,4,ELF_MAGIC);put(inout bytes,ELF_CLASS,1,ELF_CLASS_64);
    put(inout bytes,ELF_DATA,1,ELF_DATA_LITTLE);put(inout bytes,ELF_MACHINE,2,ELF_MACHINE_X86_64);
    put(inout bytes,ELF_SECTION_OFFSET,8,SECTION_TABLE);
    put(inout bytes,ELF_SECTION_SIZE,2,SECTION_ENTRY);put(inout bytes,ELF_SECTION_COUNT,2,4);
}
fn image_sections(inout bytes:ChunkSeq[u8]) {
    put(inout bytes,TEXT_HEADER+%ELF_SH_OFFSET,8,TEXT_START);put(inout bytes,TEXT_HEADER+%ELF_SH_SIZE,8,TEXT_SIZE);
    put(inout bytes,STRING_HEADER+%ELF_SH_OFFSET,8,STRING_START);put(inout bytes,STRING_HEADER+%ELF_SH_SIZE,8,STRING_SIZE);
    put(inout bytes,SYMBOL_HEADER+%ELF_SH_TYPE,4,ELF_SYMTAB);
    put(inout bytes,SYMBOL_HEADER+%ELF_SH_OFFSET,8,SYMBOL_START);put(inout bytes,SYMBOL_HEADER+%ELF_SH_SIZE,8,SYMBOL_SIZE);
    put(inout bytes,SYMBOL_HEADER+%ELF_SH_LINK,4,2);put(inout bytes,SYMBOL_HEADER+%ELF_SH_ENTSIZE,8,SYMBOL_ENTRY);
}
fn image_names(inout bytes:ChunkSeq[u8]) {
    // String table starts with the empty name. Distinct null-terminated
    // spellings for foo, priv, weak, record, data, junk.
    let _=bytes.try_set(337,102u8);let _=bytes.try_set(338,111u8);let _=bytes.try_set(339,111u8);
    let _=bytes.try_set(341,112u8);let _=bytes.try_set(342,114u8);let _=bytes.try_set(343,105u8);let _=bytes.try_set(344,118u8);
    let _=bytes.try_set(346,119u8);let _=bytes.try_set(347,101u8);let _=bytes.try_set(348,97u8);let _=bytes.try_set(349,107u8);
    let _=bytes.try_set(351,114u8);let _=bytes.try_set(352,101u8);let _=bytes.try_set(353,99u8);let _=bytes.try_set(354,111u8);let _=bytes.try_set(355,114u8);let _=bytes.try_set(356,100u8);
    let _=bytes.try_set(358,100u8);let _=bytes.try_set(359,97u8);let _=bytes.try_set(360,116u8);let _=bytes.try_set(361,97u8);
    let _=bytes.try_set(363,106u8);let _=bytes.try_set(364,117u8);let _=bytes.try_set(365,110u8);let _=bytes.try_set(366,107u8);
}
fn symbol_at(k:u64)->u64 {SYMBOL_START+%(k*%SYMBOL_ENTRY)}
fn symbol(inout bytes:ChunkSeq[u8],k:u64,name:u64,info:u64,section:u64,value:u64,size:u64) {
    let at=symbol_at(k);
    put(inout bytes,at+%ELF_ST_NAME,4,name);put(inout bytes,at+%ELF_ST_INFO,1,info);
    put(inout bytes,at+%ELF_ST_SHNDX,2,section);put(inout bytes,at+%ELF_ST_VALUE,8,value);
    put(inout bytes,at+%ELF_ST_SIZE,8,size);
}
fn image_symbols(inout bytes:ChunkSeq[u8]) {
    symbol(inout bytes,1,1,0x12,1,2,4);
    symbol(inout bytes,2,5,0x02,1,8,0);
    symbol(inout bytes,3,10,0x22,1,14,8);
    symbol(inout bytes,4,15,0x01,1,0,2);
    symbol(inout bytes,5,22,0x11,1,6,2);
    symbol(inout bytes,6,27,0x10,1,1,2);
    symbol(inout bytes,7,27,0x12,ELF_RESERVED_SECTIONS,1,2);
}
fn image()->ChunkSeq[u8] {
    let mut bytes=ChunkSeq::new[u8]();bytes.resize(IMAGE_BYTES,0);
    image_header(inout bytes);image_sections(inout bytes);image_names(inout bytes);image_symbols(inout bytes);bytes
}
// The caller normally dispatches only an ELF64 prefix to elf_symbols.
// Do not apply the ELF reader to a prefix identified as another format.
fn decode_elf(in bytes:Slice[u8],kind:Symbols)->ChunkSeq[u64] {
    if object_format(in bytes)!=ObjectFormat::Elf64 {return ChunkSeq::new[u64]();}
    elf_symbols(in bytes,kind)
}
fn row_is(in rows:Slice[u64],i:u64,arch:u64,name:u64,stop:u64,start:u64,end:u64)->bool {
    object_field(in rows,i,OBJECT_ARCH)==arch && object_field(in rows,i,OBJECT_NAME_START)==name &&
    object_field(in rows,i,OBJECT_NAME_END)==stop && object_field(in rows,i,OBJECT_CODE_START)==start &&
    object_field(in rows,i,OBJECT_CODE_END)==end
}
fn foo(in rows:Slice[u64],arch:u64)->bool {row_is(in rows,0,arch,337,340,322,326)}
fn weak(in rows:Slice[u64],i:u64,arch:u64)->bool {row_is(in rows,i,arch,346,350,334,336)}
fn header_observe(c:u64)->bool {
    let mut bytes=image();
    if c==0 {let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);return rows.len()==15&&foo(in rows.as_slice(),ARCH_X86_64);}
    if c==1 {put(inout bytes,ELF_MACHINE,2,ELF_MACHINE_AARCH64);let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);return rows.len()==15&&foo(in rows.as_slice(),ARCH_AARCH64);}
    if c==2 {put(inout bytes,0,4,0);}
    else if c==3 {put(inout bytes,ELF_CLASS,1,1);}
    else if c==4 {put(inout bytes,ELF_DATA,1,2);}
    else if c==5 {put(inout bytes,ELF_MACHINE,2,1);}
    else if c==6 {bytes.truncate(63);}
    else if c==7 {put(inout bytes,ELF_SECTION_SIZE,2,63);}
    else if c==8 {put(inout bytes,ELF_SECTION_COUNT,2,9);}
    else if c==9 {put(inout bytes,ELF_SECTION_OFFSET,8,0xffffffffffffffff);}
    else if c==10 {put(inout bytes,ELF_SECTION_COUNT,2,0);}
    else if c==11 {put(inout bytes,ELF_SECTION_SIZE,2,0);}
    else {bytes.truncate(3);}
    decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions).is_empty()
}
fn table_observe(c:u64)->bool {
    let mut bytes=image();
    if c==0 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_TYPE,4,1);}
    else if c==1 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_ENTSIZE,8,23);}
    else if c==2 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_SIZE,8,193);}
    else if c==3 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_OFFSET,8,577);}
    else if c==4 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_LINK,4,4);}
    else if c==5 {put(inout bytes,STRING_HEADER+%ELF_SH_OFFSET,8,577);}
    else if c==6 {put(inout bytes,STRING_HEADER+%ELF_SH_SIZE,8,241);}
    else if c==7 {put(inout bytes,TEXT_HEADER+%ELF_SH_OFFSET,8,577);}
    else if c==8 {put(inout bytes,TEXT_HEADER+%ELF_SH_SIZE,8,257);}
    else if c==9 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_SIZE,8,0);}
    else if c==10 {put(inout bytes,SYMBOL_HEADER+%ELF_SH_ENTSIZE,8,0);}
    else if c==11 {put(inout bytes,STRING_HEADER+%ELF_SH_SIZE,8,0);}
    else {put(inout bytes,SYMBOL_HEADER+%ELF_SH_SIZE,8,47);}
    decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions).is_empty()
}
fn row_observe(c:u64)->bool {
    let mut bytes=image();
    if c==0 {
        let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);
        return rows.len()==15&&foo(in rows.as_slice(),0)&&row_is(in rows.as_slice(),1,0,341,345,328,336)&&weak(in rows.as_slice(),2,0);
    }
    if c==1 {let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedCode);return rows.len()==10&&foo(in rows.as_slice(),0)&&weak(in rows.as_slice(),1,0);}
    if c==2 {let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedData);return rows.len()==5&&row_is(in rows.as_slice(),0,0,358,362,326,328);}
    if c==3 {let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectLocalData);return rows.len()==5&&row_is(in rows.as_slice(),0,0,351,357,320,322);}
    if c==4 {put(inout bytes,symbol_at(1)+%ELF_ST_SHNDX,2,0);put(inout bytes,symbol_at(1)+%ELF_ST_VALUE,8,0);put(inout bytes,symbol_at(1)+%ELF_ST_SIZE,8,0);}
    else if c==5 {put(inout bytes,symbol_at(1)+%ELF_ST_SHNDX,2,4);}
    else if c==6 {put(inout bytes,symbol_at(1)+%ELF_ST_VALUE,8,17);}
    else if c==7 {put(inout bytes,symbol_at(1)+%ELF_ST_NAME,4,32);}
    else if c==8 {put(inout bytes,symbol_at(1)+%ELF_ST_INFO,1,0x13);}
    else if c==9 {put(inout bytes,symbol_at(1)+%ELF_ST_VALUE,8,16);}
    else if c==10 {put(inout bytes,symbol_at(1)+%ELF_ST_NAME,4,0);}
    else if c==11 {put(inout bytes,STRING_HEADER+%ELF_SH_SIZE,8,3);}
    else if c==12 {put(inout bytes,symbol_at(1)+%ELF_ST_SIZE,8,0);}
    else if c==13 {put(inout bytes,symbol_at(1)+%ELF_ST_SIZE,8,15);}
    else {put(inout bytes,symbol_at(1)+%ELF_ST_NAME,4,31);put(inout bytes,367,1,90);}
    let rows=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);
    if c<=8 {return rows.len()==10&&row_is(in rows.as_slice(),0,0,341,345,328,336)&&weak(in rows.as_slice(),1,0);}
    if c==11 {return rows.len()==5&&row_is(in rows.as_slice(),0,0,337,339,322,326);}
    if rows.len()!=15 {return false;}
    if c==9 {return row_is(in rows.as_slice(),0,0,337,340,336,336);}
    if c==10 {return row_is(in rows.as_slice(),0,0,336,336,322,326);}
    if c==12||c==13 {return row_is(in rows.as_slice(),0,0,337,340,322,336);}
    row_is(in rows.as_slice(),0,0,367,368,322,326)
}
fn main()->i32 {
    for c in 0..HEADER_CASES {if !header_observe(c){return wrapping_i32(c+%1);}}
    for c in 0..TABLE_CASES {if !table_observe(c){return wrapping_i32(c+%20);}}
    for c in 0..ROW_CASES {if !row_observe(c){return wrapping_i32(c+%50);}}
    42
}
```

## Exact fixture byte identity

The direct synthetic base array is the byte spelling below. As a
separate direct check, replace the source fixture's entry point with
one comparing `image().as_slice()` to these decoded bytes. Use the
actual `bytes_from_hex` test utility and its `hex_value`/constants
from `packages/vesper-disasm/src/text.ves`. The identity should hold
for every byte and return 42.

```text
7f454c4602010000000000000000000000003e0000000000000000000000000000000000000000004000000000000000000000000000000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500100000000000020000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000008001000000000000c0000000000000000200000000000000000000000000000018000000000000000000000000000000000000000000000000666f6f0070726976007765616b007265636f72640064617461006a756e6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000100000012000100020000000000000004000000000000000500000002000100080000000000000000000000000000000a000000220001000e0000000000000008000000000000000f00000001000100000000000000000002000000000000001600000011000100060000000000000002000000000000001b00000010000100010000000000000002000000000000001b000000120000ff01000000000000000200000000000000
```

## Real object rows

Build the following library for the x86-64 and AArch64 Linux targets.
Use `vesper build lib.ves --lib --lib-name chapter_elf --simple --target
x86_64-unknown-linux-gnu -o x86.o`, and the same invocation with
`aarch64-unknown-linux-gnu` and `arm.o`. The pinned compiler's object
files should have the two FUNC definitions. Inspect `readelf -SW`,
`readelf -sW`, and `readelf -p .strtab` for independent section
offsets, symbol relative values and symbol sizes, and string-table
offsets. Resolve the complete symbol rows by adding the section
file-offset to each relative symbol value, and the string-table offset
to each string entry offset.

```vesper
fn square(x:u64)->u64 {x*%x}
pub fn total(x:u64)->u64 {square(x)+%7}
```

The two coordinate sets for the exact pinned object bytes used by the
proof are:

| Target | Function | Name bytes | Code bytes |
| --- | --- | --- | --- |
| x86-64 | private square | 200..224 | 64..72 |
| x86-64 | exported total | 225..249 | 80..92 |
| AArch64 | private square | 192..216 | 64..72 |
| AArch64 | exported total | 217..241 | 72..84 |

The compiler-generated AArch64 library is data input to the decoder,
not executable on the Linux x86-64 test host. To exercise the exact
byte inputs in Vesper, retain the production closure above, then use
the following standalone fixture support and entry point. The
`bytes_from_hex` helper and constants are the existing test-only
source definitions. The complete function rows should match and only
the public function should satisfy the exported-code selection.
Neither object contains an exported or local data row of the selected
ELF OBJECT type.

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
fn decode_elf(in bytes:Slice[u8],kind:Symbols)->ChunkSeq[u64] {
    if object_format(in bytes)!=ObjectFormat::Elf64 {return ChunkSeq::new[u64]();}
    elf_symbols(in bytes,kind)
}
fn row_is(in rows:Slice[u64],i:u64,arch:u64,name:u64,stop:u64,start:u64,end:u64)->bool {
    object_field(in rows,i,OBJECT_ARCH)==arch && object_field(in rows,i,OBJECT_NAME_START)==name &&
    object_field(in rows,i,OBJECT_NAME_END)==stop && object_field(in rows,i,OBJECT_CODE_START)==start &&
    object_field(in rows,i,OBJECT_CODE_END)==end
}
fn actual_0()->bool {
    let bytes=bytes_from_hex(in "7f454c4602010100000000000000000001003e000100000000000000000000000000000000000000500100000000000000000000400000000000400008000700480fafff4889f8c30000000000000000480fafff4883c7074889f8c300000000000000000000000000000000000000000000000000000000010000000400f1ff00000000000000000000000000000000080000000200020000000000000000000800000000000000210000001200030000000000000000000c0000000000000000766573706572007665737065725f66756e6374696f6e5f305f737175617265007665737065725f636861707465725f656c665f746f74616c00002e74657874002e746578742e73756273656374696f6e002e746578742e73756273656374696f6e002e73796d746162002e737472746162002e6e6f74652e474e552d737461636b002e73687374727461620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000006000000000000000000000000000000400000000000000000000000000000000000000000000000010000000000000000000000000000000700000001000000060000000000000000000000000000004000000000000000080000000000000000000000000000001000000000000000000000000000000018000000010000000600000000000000000000000000000050000000000000000c0000000000000000000000000000001000000000000000000000000000000029000000020000000000000000000000000000000000000060000000000000006000000000000000050000000300000008000000000000001800000000000000310000000300000000000000000000000000000000000000c0000000000000003a00000000000000000000000000000001000000000000000000000000000000390000000100000000000000000000000000000000000000fa000000000000000000000000000000000000000000000001000000000000000000000000000000490000000300000000000000000000000000000000000000fa000000000000005300000000000000000000000000000001000000000000000000000000000000");
    let all=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);
    let public_rows=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedCode);
    let public_data=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedData);
    let local_data=decode_elf(in bytes.as_slice(),Symbols::ObjectLocalData);
    all.len()==10&&row_is(in all.as_slice(),0,0,200,224,64,72)&&row_is(in all.as_slice(),1,0,225,249,80,92)&&
        public_rows.len()==5&&row_is(in public_rows.as_slice(),0,0,225,249,80,92)&&public_data.is_empty()&&local_data.is_empty()
}
fn actual_1()->bool {
    let bytes=bytes_from_hex(in "7f454c460201010000000000000000000100b7000100000000000000000000000000000000000000480100000000000000000000400000000000400008000700007c009bc0035fd6007c009b001c0091c0035fd600000000000000000000000000000000000000000000000000000000010000000400f1ff00000000000000000000000000000000080000000200020000000000000000000800000000000000210000001200030000000000000000000c0000000000000000766573706572007665737065725f66756e6374696f6e5f305f737175617265007665737065725f636861707465725f656c665f746f74616c00002e74657874002e746578742e73756273656374696f6e002e746578742e73756273656374696f6e002e73796d746162002e737472746162002e6e6f74652e474e552d737461636b002e73687374727461620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000006000000000000000000000000000000400000000000000000000000000000000000000000000000010000000000000000000000000000000700000001000000060000000000000000000000000000004000000000000000080000000000000000000000000000000400000000000000000000000000000018000000010000000600000000000000000000000000000048000000000000000c0000000000000000000000000000000400000000000000000000000000000029000000020000000000000000000000000000000000000058000000000000006000000000000000050000000300000008000000000000001800000000000000310000000300000000000000000000000000000000000000b8000000000000003a00000000000000000000000000000001000000000000000000000000000000390000000100000000000000000000000000000000000000f2000000000000000000000000000000000000000000000001000000000000000000000000000000490000000300000000000000000000000000000000000000f2000000000000005300000000000000000000000000000001000000000000000000000000000000");
    let all=decode_elf(in bytes.as_slice(),Symbols::ObjectFunctions);
    let public_rows=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedCode);
    let public_data=decode_elf(in bytes.as_slice(),Symbols::ObjectExportedData);
    let local_data=decode_elf(in bytes.as_slice(),Symbols::ObjectLocalData);
    all.len()==10&&row_is(in all.as_slice(),0,1,192,216,64,72)&&row_is(in all.as_slice(),1,1,217,241,72,84)&&
        public_rows.len()==5&&row_is(in public_rows.as_slice(),0,1,217,241,72,84)&&public_data.is_empty()&&local_data.is_empty()
}
fn main()->i32 {if !actual_0(){return 1;}if !actual_1(){return 2;}42}
```

## Mutation controls

Apply each source substitution independently to a fresh copy of the
production closure. Check, build, and emit it, not a modified Lean
extraction. Each named source observer should return false. In the
direct proof, use the corresponding `*_bytes_N` input and selection
against the actual mutated `decode_elf$fuel` and the same replay fuel;
the original exact row statement should fail and the changed row
array shown below should be accepted.

- `read_order`: `header_observe(0)`.
  Original production fragment:
  ```vesper
  value = (value << BYTE_BITS) | b;
  ```
  Mutation:
  ```vesper
  value = (value >> BYTE_BITS) | b;
  ```
  Expected changed decoded array: `#[]`.

- `name_limit`: `row_observe(11)`.
  Original production fragment:
  ```vesper
  while at < limit && bytes.try_get(at).unwrap_or(0) != 0
  ```
  Mutation:
  ```vesper
  while at <= limit && bytes.try_get(at).unwrap_or(0) != 0
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326]`.

- `wrong_elf_magic`: `header_observe(0)`.
  Original production fragment:
  ```vesper
  if magic == ELF_MAGIC {
  ```
  Mutation:
  ```vesper
  if magic != ELF_MAGIC {
  ```
  Expected changed decoded array: `#[]`.

- `skip_class`: `header_observe(3)`.
  Original production fragment:
  ```vesper
  || read(in object, ELF_CLASS, 1) != ELF_CLASS_64
  ```
  Mutation:
  ```vesper
  || false
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `skip_data`: `header_observe(4)`.
  Original production fragment:
  ```vesper
  || read(in object, ELF_DATA, 1) != ELF_DATA_LITTLE
  ```
  Mutation:
  ```vesper
  || false
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `wrong_arm`: `header_observe(1)`.
  Original production fragment:
  ```vesper
  } else if machine == ELF_MACHINE_AARCH64 {
          ARCH_AARCH64
  ```
  Mutation:
  ```vesper
  } else if machine == ELF_MACHINE_AARCH64 {
          ARCH_X86_64
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `entry_strict`: `header_observe(0)`.
  Original production fragment:
  ```vesper
  if entry < ELF_SH_MIN_BYTES || !table_in_bounds
  ```
  Mutation:
  ```vesper
  if entry <= ELF_SH_MIN_BYTES || !table_in_bounds
  ```
  Expected changed decoded array: `#[]`.

- `ignore_section_bounds`: `header_observe(8)`.
  Original production fragment:
  ```vesper
  || !table_in_bounds(sections, count, entry, size)
  ```
  Mutation:
  ```vesper
  || false
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `ignore_symtab_type`: `table_observe(0)`.
  Original production fragment:
  ```vesper
  if read(in object, header +% ELF_SH_TYPE, 4) != ELF_SYMTAB {
  ```
  Mutation:
  ```vesper
  if false {
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `symbol_stride_strict`: `header_observe(0)`.
  Original production fragment:
  ```vesper
  if symbol_bytes < ELF_SYM_MIN_BYTES || !span_in_bounds
  ```
  Mutation:
  ```vesper
  if symbol_bytes <= ELF_SYM_MIN_BYTES || !span_in_bounds
  ```
  Expected changed decoded array: `#[]`.

- `ignore_symtab_bounds`: `table_observe(2)`.
  Original production fragment:
  ```vesper
  || !span_in_bounds(table, table_size, size)
  ```
  Mutation:
  ```vesper
  || false
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `ignore_strings_bounds`: `table_observe(6)`.
  Original production fragment:
  ```vesper
  if !span_in_bounds(strings, strings_size, size) {
  ```
  Mutation:
  ```vesper
  if false {
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `wrong_type`: `row_observe(0)`.
  Original production fragment:
  ```vesper
  let code = (info & ELF_TYPE_MASK) == ELF_TYPE_FUNC;
  ```
  Mutation:
  ```vesper
  let code = (info & ELF_TYPE_MASK) == ELF_TYPE_OBJECT;
  ```
  Expected changed decoded array: `#[0, 351, 357, 320, 322, 0, 358, 362, 326, 328]`.

- `skip_weak`: `row_observe(1)`.
  Original production fragment:
  ```vesper
  binding == ELF_GLOBAL || binding == ELF_WEAK
  ```
  Mutation:
  ```vesper
  binding == ELF_GLOBAL
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326]`.

- `skip_undefined`: `row_observe(4)`.
  Original production fragment:
  ```vesper
  if index == 0 || index >= ELF_RESERVED_SECTIONS || index >= count {
  ```
  Mutation:
  ```vesper
  if index >= ELF_RESERVED_SECTIONS || index >= count {
  ```
  Expected changed decoded array: `#[0, 337, 340, 0, 0, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `ignore_home_bounds`: `table_observe(8)`.
  Original production fragment:
  ```vesper
  if !span_in_bounds(home_start, home_size, size) {
  ```
  Mutation:
  ```vesper
  if false {
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 346, 350, 334, 342]`.

- `strict_value`: `row_observe(9)`.
  Original production fragment:
  ```vesper
  if value > home_size {
  ```
  Mutation:
  ```vesper
  if value >= home_size {
  ```
  Expected changed decoded array: `#[0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `zero_size`: `row_observe(0)`.
  Original production fragment:
  ```vesper
  if sym_size == 0 || sym_size > rem {
  ```
  Mutation:
  ```vesper
  if sym_size > rem {
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 328, 0, 346, 350, 334, 336]`.

- `oversize`: `row_observe(0)`.
  Original production fragment:
  ```vesper
  if sym_size == 0 || sym_size > rem {
  ```
  Mutation:
  ```vesper
  if sym_size == 0 {
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 342]`.

- `name_bound`: `row_observe(7)`.
  Original production fragment:
  ```vesper
  name_off >= strings_size
  ```
  Mutation:
  ```vesper
  name_off > strings_size
  ```
  Expected changed decoded array: `#[0, 368, 368, 322, 326, 0, 341, 345, 328, 336, 0, 346, 350, 334, 336]`.

- `row_start_end`: `row_observe(0)`.
  Original production fragment:
  ```vesper
  rows.push(code_start);
      rows.push(code_end);
  ```
  Mutation:
  ```vesper
  rows.push(code_end);
      rows.push(code_start);
  ```
  Expected changed decoded array: `#[0, 337, 340, 326, 322, 0, 341, 345, 336, 328, 0, 346, 350, 336, 334]`.

- `wrong_symbol_count`: `row_observe(0)`.
  Original production fragment:
  ```vesper
  let symbols = table_size / symbol_bytes;
  ```
  Mutation:
  ```vesper
  let symbols = table_size / entry;
  ```
  Expected changed decoded array: `#[0, 337, 340, 322, 326, 0, 341, 345, 328, 336]`.
