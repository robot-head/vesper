# Component binary host name and signature evidence

Chapter 1 item 22 (#7802). This standalone proof extends the prerequisite byte/host declaration boundary for the Nexus component loader. It complements [the host authority leaf proof](HostAuthorityProof.md) and the decoded graph certificate in `lean/CompiledHostEffects.lean`.

## Exact source boundary

- `packages/vesper-nexus/src/binary.ves` (`5c014e8a14ceb50d43fdaa1a3bc9fcf436320265`)
- `packages/vesper-nexus/src/component.ves` (`4b4db93e2abece694a33c83168ba8c11e42ab897`)
- `packages/vesper-nexus/src/authority.ves` (`0ee293316e6257b1c848b9bdd7b9e97cc59b1d6f`)
- `packages/vesper-nexus/src/blob.ves` (`1779f03aa6810b5b8fb675b03029cf68c981956c`)
- `packages/vesper-nexus/src/module.ves` (`cf3ea129709cae3eaaf8a5b11d82c5231e2cfb58`)
- `packages/vesper-std/sugar/src/lib.ves` (`4be55e0ce7e933fdab4a4c3a222dbde60529a975`)

The normal Lean extraction here is the unchanged actual source closures `binary.named`, `component.contains`, `component.conforms`, and `component.matches_host`, with exact constants and record shapes. The generated fuel semantics proves finite byte-name and symbol-membership scans, supplied valid byte range meaning, and signature conformance for arbitrary raw symbols and tags. The ordinary emitted selector calls opaque `named` definitions; its theorem expresses dispatch as the exact decision formula over those actual Boolean observations, **not** a theorem equating the ordinary opaque name function to its fuel variant. The fuel-defined scan theorem is separate.

For the natural interpretation of bytes, a supplied `Cursor` must denote a nonwrapping valid range whose end lies in the backing array, and its size agrees with the label's UTF-8 byte count. Raw empty ranges and absent bytes are deliberately observed, not admitted binary validation claims. The signature decision assumes decoded typed rows; the broader actual source replay in [ComponentRouteReplay.md](ComponentRouteReplay.md) exercises instance declaration decoding via the actual read/LEB/span routines, canonical aliases and grant accumulation.

Full effectful instance/canonical/authorization fixture is outside pinned normal extraction; attempting the complete closure refuses iterative effectful CFG/tail returns. A separate exact complete Graph authorization closure emits, but its effectful accumulation loops are opaque partial definitions and have no fuel variants, as documented by the existing authority proof. Thus there is no new kernel theorem of binary decoding, canonical publication, full grant fold, host implementation enforcement or complete `CompiledHostEffects` graph decoding. Their native/source evidence is explicitly separate.

## Replay

Use official bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Save the complete fixture below as scratch `Name.ves`. Expected: check JSON no diagnostics; evaluator, JIT and native build/run return 42. Any failed observation returns its case index plus 100. For compact kernel replay retain all definitions before the first `// case 0:` comment and the complete case_0 function; append `fn main()->u64 {if case_0(){42}else{100}}` as scratch `NameCompact.ves`. Normal emitted non-case/non-entry definitions must agree between full and compact.

With the scratch directory on Lean's module search path:

```
vesper emit NameCompact.ves --emit lean -o ComponentNameExtract.lean
lean -o ComponentNameExtract.olean ComponentNameExtract.lean
lean ComponentNameProof.lean
lean ComponentNameDirectProof.lean
```

Every theorem must kernel-check and its axiom audit may list only standard Lean logical axioms. The named replay fuel is a finite traversal allowance, not a general binary or monadic termination proof.

## Exact pure fixture

```vesper
pub const LINK_ERROR: u64 = 2;

pub const CTOR: u64 = 1;

pub const TAG: u64 = 2;

pub const LEND: u64 = 3;

pub const RAW: u64 = 4;

pub const UNLEND: u64 = 5;

pub const CONSUME: u64 = 6;

pub const PEEK: u64 = 7;

pub const DROP: u64 = 8;

pub const TYPE_FUNC: u8 = 0x40;

pub const OWN: u8 = 0x69;

pub const BORROW: u8 = 0x68;

pub const BOOL: u8 = 0x7f;

pub const S32: u8 = 0x7a;

pub const U32: u8 = 0x79;

pub const U64: u8 = 0x77;

pub copy struct Cursor {
    pos: u64,
    end: u64,
}

copy struct Type {
    kind: u8,
    input: u8,
    output: u8,
}

pub fn named(in data: Slice[u8], range: Cursor, in text: Str) -> bool {
    let bytes = text.as_bytes();
    if range.end -% range.pos != bytes.len() {
        return false;
    }
    for i in 0..bytes.len() {
        if data.try_get(range.pos +% i) != bytes.try_get(i) {
            return false;
        }
    }
    true
}

fn matches_host(in bytes: Slice[u8], label: Cursor) -> u64 eff [Fail[u64]] {
    if named(in bytes, label, in "[constructor]blob") {
        CTOR
    } else if named(in bytes, label, in "[method]blob.tag") {
        TAG
    } else if named(in bytes, label, in "[method]blob.lend") {
        LEND
    } else if named(in bytes, label, in "[method]blob.raw") {
        RAW
    } else if named(in bytes, label, in "unlend") {
        UNLEND
    } else if named(in bytes, label, in "consume") {
        CONSUME
    } else if named(in bytes, label, in "peek-raw") {
        PEEK
    } else {
        Fail::raise(LINK_ERROR)
    }
}

fn conforms(symbol: u64, t: Type) -> bool {
    if t.kind != TYPE_FUNC {
        return false;
    }
    if symbol == CTOR {
        t.input == U32 && t.output == OWN
    } else if symbol == TAG {
        t.input == BORROW && t.output == U32
    } else if symbol == LEND || symbol == RAW {
        t.input == BORROW && t.output == U64
    } else if symbol == UNLEND {
        t.input == U64 && t.output == BOOL
    } else if symbol == CONSUME {
        t.input == OWN && t.output == U32
    } else {
        symbol == PEEK && t.input == U64 && t.output == S32
    }
}

fn contains(in sequence: Slice[u64], symbol: u64) -> bool {
    for i in 0..sequence.len() {
        if sequence.try_get(i) == Option::Some(symbol) {
            return true;
        }
    }
    false
}

const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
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
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}

// case 0: exact [constructor]blob
fn case_0()->bool {
    let input=bytes_from_hex("5b636f6e7374727563746f725d626c6f62");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[constructor]blob");
    actual == true
}

// case 1: prefix false [constructor]blob
fn case_1()->bool {
    let input=bytes_from_hex("5b636f6e7374727563746f725d626c6f6221");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:18},in "[constructor]blob");
    actual == false
}

// case 2: mutated byte [constructor]blob
fn case_2()->bool {
    let input=bytes_from_hex("5b636f6e7374727562746f725d626c6f62");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[constructor]blob");
    actual == false
}

// case 3: offset [constructor]blob
fn case_3()->bool {
    let input=bytes_from_hex("635b636f6e7374727563746f725d626c6f6264");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:18},in "[constructor]blob");
    actual == true
}

// case 4: exact [method]blob.tag
fn case_4()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e746167");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:16},in "[method]blob.tag");
    actual == true
}

// case 5: prefix false [method]blob.tag
fn case_5()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e74616721");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[method]blob.tag");
    actual == false
}

// case 6: mutated byte [method]blob.tag
fn case_6()->bool {
    let input=bytes_from_hex("5b6d6574686f645d636c6f622e746167");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:16},in "[method]blob.tag");
    actual == false
}

// case 7: offset [method]blob.tag
fn case_7()->bool {
    let input=bytes_from_hex("635b6d6574686f645d626c6f622e74616764");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:17},in "[method]blob.tag");
    actual == true
}

// case 8: exact [method]blob.lend
fn case_8()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e6c656e64");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[method]blob.lend");
    actual == true
}

// case 9: prefix false [method]blob.lend
fn case_9()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e6c656e6421");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:18},in "[method]blob.lend");
    actual == false
}

// case 10: mutated byte [method]blob.lend
fn case_10()->bool {
    let input=bytes_from_hex("5b6d6574686f645d636c6f622e6c656e64");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[method]blob.lend");
    actual == false
}

// case 11: offset [method]blob.lend
fn case_11()->bool {
    let input=bytes_from_hex("635b6d6574686f645d626c6f622e6c656e6464");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:18},in "[method]blob.lend");
    actual == true
}

// case 12: exact [method]blob.raw
fn case_12()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e726177");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:16},in "[method]blob.raw");
    actual == true
}

// case 13: prefix false [method]blob.raw
fn case_13()->bool {
    let input=bytes_from_hex("5b6d6574686f645d626c6f622e72617721");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:17},in "[method]blob.raw");
    actual == false
}

// case 14: mutated byte [method]blob.raw
fn case_14()->bool {
    let input=bytes_from_hex("5b6d6574686f645d636c6f622e726177");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:16},in "[method]blob.raw");
    actual == false
}

// case 15: offset [method]blob.raw
fn case_15()->bool {
    let input=bytes_from_hex("635b6d6574686f645d626c6f622e72617764");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:17},in "[method]blob.raw");
    actual == true
}

// case 16: exact unlend
fn case_16()->bool {
    let input=bytes_from_hex("756e6c656e64");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:6},in "unlend");
    actual == true
}

// case 17: prefix false unlend
fn case_17()->bool {
    let input=bytes_from_hex("756e6c656e6421");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:7},in "unlend");
    actual == false
}

// case 18: mutated byte unlend
fn case_18()->bool {
    let input=bytes_from_hex("756e6c646e64");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:6},in "unlend");
    actual == false
}

// case 19: offset unlend
fn case_19()->bool {
    let input=bytes_from_hex("63756e6c656e6464");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:7},in "unlend");
    actual == true
}

// case 20: exact consume
fn case_20()->bool {
    let input=bytes_from_hex("636f6e73756d65");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:7},in "consume");
    actual == true
}

// case 21: prefix false consume
fn case_21()->bool {
    let input=bytes_from_hex("636f6e73756d6521");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:8},in "consume");
    actual == false
}

// case 22: mutated byte consume
fn case_22()->bool {
    let input=bytes_from_hex("636f6e72756d65");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:7},in "consume");
    actual == false
}

// case 23: offset consume
fn case_23()->bool {
    let input=bytes_from_hex("63636f6e73756d6564");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:8},in "consume");
    actual == true
}

// case 24: exact peek-raw
fn case_24()->bool {
    let input=bytes_from_hex("7065656b2d726177");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:8},in "peek-raw");
    actual == true
}

// case 25: prefix false peek-raw
fn case_25()->bool {
    let input=bytes_from_hex("7065656b2d72617721");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:9},in "peek-raw");
    actual == false
}

// case 26: mutated byte peek-raw
fn case_26()->bool {
    let input=bytes_from_hex("7065656b2c726177");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:8},in "peek-raw");
    actual == false
}

// case 27: offset peek-raw
fn case_27()->bool {
    let input=bytes_from_hex("637065656b2d72617764");
    let actual=named(in input.as_slice(),Cursor{pos:1,end:9},in "peek-raw");
    actual == true
}

// case 28: truncated backing
fn case_28()->bool {
    let input=bytes_from_hex("61");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:2},in "ab");
    actual == false
}

// case 29: empty range
fn case_29()->bool {
    let input=bytes_from_hex("");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:0},in "");
    actual == true
}

// case 30: empty out-of-range
fn case_30()->bool {
    let input=bytes_from_hex("");
    let actual=named(in input.as_slice(),Cursor{pos:20,end:20},in "");
    actual == true
}

// case 31: UTF8 byte identity
fn case_31()->bool {
    let input=bytes_from_hex("c3a9");
    let actual=named(in input.as_slice(),Cursor{pos:0,end:2},in "é");
    actual == true
}

// case 32: empty
fn case_32()->bool {
    let words=words_from_hex("");
    let actual=contains(in words.as_slice(),0);
    actual == false
}

// case 33: single
fn case_33()->bool {
    let words=words_from_hex("0000000000000000");
    let actual=contains(in words.as_slice(),0);
    actual == true
}

// case 34: missing
fn case_34()->bool {
    let words=words_from_hex("010000000000000002000000000000000300000000000000");
    let actual=contains(in words.as_slice(),4);
    actual == false
}

// case 35: first
fn case_35()->bool {
    let words=words_from_hex("010000000000000002000000000000000300000000000000");
    let actual=contains(in words.as_slice(),1);
    actual == true
}

// case 36: last
fn case_36()->bool {
    let words=words_from_hex("010000000000000002000000000000000300000000000000");
    let actual=contains(in words.as_slice(),3);
    actual == true
}

// case 37: duplicates
fn case_37()->bool {
    let words=words_from_hex("040000000000000005000000000000000400000000000000");
    let actual=contains(in words.as_slice(),4);
    actual == true
}

// case 38: max
fn case_38()->bool {
    let words=words_from_hex("ffffffffffffffff");
    let actual=contains(in words.as_slice(),18446744073709551615);
    actual == true
}

// case 39: exact signature 1
fn case_39()->bool {
    let actual=conforms(1,Type{kind:64,input:121,output:105});
    actual == true
}

// case 40: kind signature 1
fn case_40()->bool {
    let actual=conforms(1,Type{kind:3,input:121,output:105});
    actual == false
}

// case 41: input signature 1
fn case_41()->bool {
    let actual=conforms(1,Type{kind:64,input:0,output:105});
    actual == false
}

// case 42: output signature 1
fn case_42()->bool {
    let actual=conforms(1,Type{kind:64,input:121,output:0});
    actual == false
}

// case 43: exact signature 2
fn case_43()->bool {
    let actual=conforms(2,Type{kind:64,input:104,output:121});
    actual == true
}

// case 44: kind signature 2
fn case_44()->bool {
    let actual=conforms(2,Type{kind:3,input:104,output:121});
    actual == false
}

// case 45: input signature 2
fn case_45()->bool {
    let actual=conforms(2,Type{kind:64,input:0,output:121});
    actual == false
}

// case 46: output signature 2
fn case_46()->bool {
    let actual=conforms(2,Type{kind:64,input:104,output:0});
    actual == false
}

// case 47: exact signature 3
fn case_47()->bool {
    let actual=conforms(3,Type{kind:64,input:104,output:119});
    actual == true
}

// case 48: kind signature 3
fn case_48()->bool {
    let actual=conforms(3,Type{kind:3,input:104,output:119});
    actual == false
}

// case 49: input signature 3
fn case_49()->bool {
    let actual=conforms(3,Type{kind:64,input:0,output:119});
    actual == false
}

// case 50: output signature 3
fn case_50()->bool {
    let actual=conforms(3,Type{kind:64,input:104,output:0});
    actual == false
}

// case 51: exact signature 4
fn case_51()->bool {
    let actual=conforms(4,Type{kind:64,input:104,output:119});
    actual == true
}

// case 52: kind signature 4
fn case_52()->bool {
    let actual=conforms(4,Type{kind:3,input:104,output:119});
    actual == false
}

// case 53: input signature 4
fn case_53()->bool {
    let actual=conforms(4,Type{kind:64,input:0,output:119});
    actual == false
}

// case 54: output signature 4
fn case_54()->bool {
    let actual=conforms(4,Type{kind:64,input:104,output:0});
    actual == false
}

// case 55: exact signature 5
fn case_55()->bool {
    let actual=conforms(5,Type{kind:64,input:119,output:127});
    actual == true
}

// case 56: kind signature 5
fn case_56()->bool {
    let actual=conforms(5,Type{kind:3,input:119,output:127});
    actual == false
}

// case 57: input signature 5
fn case_57()->bool {
    let actual=conforms(5,Type{kind:64,input:0,output:127});
    actual == false
}

// case 58: output signature 5
fn case_58()->bool {
    let actual=conforms(5,Type{kind:64,input:119,output:0});
    actual == false
}

// case 59: exact signature 6
fn case_59()->bool {
    let actual=conforms(6,Type{kind:64,input:105,output:121});
    actual == true
}

// case 60: kind signature 6
fn case_60()->bool {
    let actual=conforms(6,Type{kind:3,input:105,output:121});
    actual == false
}

// case 61: input signature 6
fn case_61()->bool {
    let actual=conforms(6,Type{kind:64,input:0,output:121});
    actual == false
}

// case 62: output signature 6
fn case_62()->bool {
    let actual=conforms(6,Type{kind:64,input:105,output:0});
    actual == false
}

// case 63: exact signature 7
fn case_63()->bool {
    let actual=conforms(7,Type{kind:64,input:119,output:122});
    actual == true
}

// case 64: kind signature 7
fn case_64()->bool {
    let actual=conforms(7,Type{kind:3,input:119,output:122});
    actual == false
}

// case 65: input signature 7
fn case_65()->bool {
    let actual=conforms(7,Type{kind:64,input:0,output:122});
    actual == false
}

// case 66: output signature 7
fn case_66()->bool {
    let actual=conforms(7,Type{kind:64,input:119,output:0});
    actual == false
}

// case 67: drop no signature
fn case_67()->bool {
    let actual=conforms(8,Type{kind:64,input:119,output:122});
    actual == false
}

// case 68: unknown no signature
fn case_68()->bool {
    let actual=conforms(99,Type{kind:64,input:119,output:122});
    actual == false
}

fn main()->u64 {
    if !case_0(){return 100;}
    if !case_1(){return 101;}
    if !case_2(){return 102;}
    if !case_3(){return 103;}
    if !case_4(){return 104;}
    if !case_5(){return 105;}
    if !case_6(){return 106;}
    if !case_7(){return 107;}
    if !case_8(){return 108;}
    if !case_9(){return 109;}
    if !case_10(){return 110;}
    if !case_11(){return 111;}
    if !case_12(){return 112;}
    if !case_13(){return 113;}
    if !case_14(){return 114;}
    if !case_15(){return 115;}
    if !case_16(){return 116;}
    if !case_17(){return 117;}
    if !case_18(){return 118;}
    if !case_19(){return 119;}
    if !case_20(){return 120;}
    if !case_21(){return 121;}
    if !case_22(){return 122;}
    if !case_23(){return 123;}
    if !case_24(){return 124;}
    if !case_25(){return 125;}
    if !case_26(){return 126;}
    if !case_27(){return 127;}
    if !case_28(){return 128;}
    if !case_29(){return 129;}
    if !case_30(){return 130;}
    if !case_31(){return 131;}
    if !case_32(){return 132;}
    if !case_33(){return 133;}
    if !case_34(){return 134;}
    if !case_35(){return 135;}
    if !case_36(){return 136;}
    if !case_37(){return 137;}
    if !case_38(){return 138;}
    if !case_39(){return 139;}
    if !case_40(){return 140;}
    if !case_41(){return 141;}
    if !case_42(){return 142;}
    if !case_43(){return 143;}
    if !case_44(){return 144;}
    if !case_45(){return 145;}
    if !case_46(){return 146;}
    if !case_47(){return 147;}
    if !case_48(){return 148;}
    if !case_49(){return 149;}
    if !case_50(){return 150;}
    if !case_51(){return 151;}
    if !case_52(){return 152;}
    if !case_53(){return 153;}
    if !case_54(){return 154;}
    if !case_55(){return 155;}
    if !case_56(){return 156;}
    if !case_57(){return 157;}
    if !case_58(){return 158;}
    if !case_59(){return 159;}
    if !case_60(){return 160;}
    if !case_61(){return 161;}
    if !case_62(){return 162;}
    if !case_63(){return 163;}
    if !case_64(){return 164;}
    if !case_65(){return 165;}
    if !case_66(){return 166;}
    if !case_67(){return 167;}
    if !case_68(){return 168;}
42
}
```

## Supported mutation controls

Change exactly the stated production hunk in a fresh copy, preserve the indicated case and run a native entry mapping its observed failure to 100. The actual emitted changed source must also kernel-check the logically opposite observation and refute its original equality. These are the supported subset of full decoder mutations.

### named_size (case 1)

Replace:

```vesper
if range.end -% range.pos != bytes.len()
```

With:

```vesper
if range.end -% range.pos < bytes.len()
```

### named_byte (case 0)

Replace:

```vesper
if data.try_get(range.pos +% i) != bytes.try_get(i)
```

With:

```vesper
if data.try_get(range.pos +% i) == bytes.try_get(i)
```

### type_kind (case 39)

Replace:

```vesper
if t.kind != TYPE_FUNC {
```

With:

```vesper
if t.kind == TYPE_FUNC {
```

### ctor_input (case 41)

Replace:

```vesper
t.input == U32 && t.output == OWN
```

With:

```vesper
t.output == OWN
```

### ctor_output (case 42)

Replace:

```vesper
t.input == U32 && t.output == OWN
```

With:

```vesper
t.input == U32
```

### tag_input (case 45)

Replace:

```vesper
t.input == BORROW && t.output == U32
```

With:

```vesper
t.output == U32
```

### tag_output (case 46)

Replace:

```vesper
t.input == BORROW && t.output == U32
```

With:

```vesper
t.input == BORROW
```

### lend_raw_output (case 50)

Replace:

```vesper
t.input == BORROW && t.output == U64
```

With:

```vesper
t.input == BORROW
```

### unlend_output (case 58)

Replace:

```vesper
t.input == U64 && t.output == BOOL
```

With:

```vesper
t.input == U64
```

### consume_input (case 61)

Replace:

```vesper
t.input == OWN && t.output == U32
```

With:

```vesper
t.output == U32
```

### peek_output (case 66)

Replace:

```vesper
symbol == PEEK && t.input == U64 && t.output == S32
```

With:

```vesper
symbol == PEEK && t.input == U64
```

### contains_compare (case 34)

Replace:

```vesper
if sequence.try_get(i) == Option::Some(symbol)
```

With:

```vesper
if sequence.try_get(i) != Option::Some(symbol)
```
