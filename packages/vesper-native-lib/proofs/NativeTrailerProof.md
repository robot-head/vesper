# Source-linked native library request metadata framing (Chapter 1 items 22–23)

The native library request serializes export descriptors, a calls input,
wide entries, the optional v2 runtime argument/interface section, and
allocation, layout, assembly and verifier trailers. The production
`library_trailers` caller begins at the request's start; the internal
`trailers` and `expects_live_counters` begin at the wide-entry table
without advancing the supplied reader. The native library object
preparation uses the resulting assembly/verifier spans when choosing
the assembly and source handling path. This proof does not certify
the contents or origin of that metadata.

## Actual source and scope

The fixture projects unchanged `Reader.word` and `Reader.span` from
`packages/vesper-native-lib/src/lib.ves` and the actual scalar
little-endian reader `le_word_at` from
`packages/vesper-check-data/src/util.ves`. It includes unchanged
`skip_wide_entries`, `expects_live_counters`, `Trailers`, `trailers` and
`library_trailers` from `packages/vesper-native-lib/src/exports.ves`.
Only the relevant methods are retained. The serialized tag and
runtime-argument count constants are taken from their production
definitions in `packages/vesper-layout-runner/abi/src/lib.ves`,
`packages/vesper-vasm/src/lib.ves` and
`packages/vesper-codegen-seq/emit/src/lib.ves`. The test hexadecimal utility
is from `packages/vesper-disasm/src/text.ves`; it is not a production
metadata decoder.

`NativeTrailerProof.lean` imports the normal generated Lean module.
The emitted word and span methods are total and return result plus
updated Reader. The caller uses the returned state, not a discarded
local copy. The symbolic proof states the exact word read under
nonwrapping modular bound tests; the bounded natural read's
little-endian byte extraction; the wrap/end refusals preserving the
cursor and setting the sticky bad flag; span success and refusal
from the actual word result and state; the wide-entry prefix,
two-word parameter success and fault transitions from actual
read outcomes; tag-specific field publication, and retention of
the prefix on an unknown tag. The finite-fuel continuations
are for arbitrary remaining fuel, not a proof of termination of
every possible raw request.

For interpretation as natural byte intervals the buffer size
must be representable in UInt64 and the successful cursor and
length operations must not wrap. A span with a complete length
word which overflows or exceeds the object returns (0,0), sets
bad, and leaves the cursor after that length word. A failed length
word can instead give an empty interval at the unchanged cursor
while bad is sticky; the source still publishes that pair for
the selected tag before the next iteration stops. The decoder
retains earlier fields on a malformed or unknown later record;
repeated recognized tags overwrite that tag's earlier pair.
A non-SET v2 flag takes the legacy path. This is actual prefix
discovery, not whole malformed-request rejection, proof of
trusted or authentic metadata, safe external assembly, ABI
compatibility, complete source identity, host authority or
all-backend calling semantics.

`NativeTrailerDirectProof.lean` verifies complete exact arrays of
all seven fields for 35 raw whole requests, four supplied-reader
snapshots with the live-counter flag and unchanged caller state,
five exact word outcomes and five exact span outcomes. The
explicit raw byte arrays are independent of the hex construction.
The exact field ordering is:
`alloc_stats, layout_start, layout_end, assembly_start, assembly_end,
verifier_start, verifier_end` (Boolean flag represented as 0 or 1).
The at-reader observer prepends live-counter flag, original position
and original bad flag. The word observer gives value, cursor, bad;
the span observer gives start, end, cursor, bad.

## Replay

Save the standalone source below as `main.ves`. The pinned Vesper
CLI should check it; evaluator, JIT and linked native execution
should return 42. Emit the actual module
(`vesper emit main.ves --emit lean -o NativeTrailerExtract.lean`),
compile it with Lean 4.37.1
(`lean -o NativeTrailerExtract.olean NativeTrailerExtract.lean`),
and load both proof files with the generated module on the Lean
search path. The direct finite replay uses a named fuel;
axiom reports should contain only ordinary Lean axioms.

The complete v2 fixture is 290 bytes: wide-entry table starts at77,
v2 flag at158, six argument words start166, interface length at214,
trailers start225. The layout payload [249,251), assembly
[267,270), verifier [286,290) and alloc-stats presence flag are
independently specified. A truncated assembly length word at259
produces empty [259,259) and preserves the earlier layout and
alloc-stats fields. The remaining controls cover the legacy path,
multiple/zero exports and wide entries, ordering, duplicates,
unknown tags, partial records, sticky faults and wraparound.

```vesper
pub const SET: u64 = 1;
const WORD_BYTES: u64 = 8;
pub const LAYOUT_TRAILER: u64 = 0x59414c4f5254454d;
pub const ASSEMBLY_TRAILER: u64 = 2;
pub const VERIFIER_TRAILER: u64 = 3;
pub const RUNTIME_ARGS: u64 = 6;
pub fn le_word_at(in bytes: Slice[u8], pos: u64) -> u64 {
    match bytes.try_read_u64_le(pos) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}
pub struct Reader {
    pub pos: u64,
    pub bad: bool,
}
impl Reader {
pub fn word(inout self, in req: Slice[u8]) -> u64 {
        // Read through a scalar helper, which frees its `Option`.
        let end = (self.pos +% WORD_BYTES);
        if end < self.pos || end > req.len() {
            self.bad = true;
            return 0;
        }
        let v = le_word_at(in req, self.pos);
        self.pos = end;
        v
    }
pub fn span(inout self, in req: Slice[u8]) -> (u64, u64) {
        let len = self.word(in req);
        let start = self.pos;
        let end = (start +% len);
        if end < start || end > req.len() {
            self.bad = true;
            return (0, 0);
        }
        self.pos = end;
        (start, end)
    }
}
fn skip_wide_entries(in req: Slice[u8], inout r: Reader) -> bool {
    let entries = r.word(in req);
    for _ in 0..entries {
        let _ = r.span(in req);
        let _ = r.word(in req); // result pointer
        let _ = r.word(in req); // wide result
        let _ = r.word(in req); // failure record
        let params = r.word(in req);
        for _ in 0..params {
            let _ = r.word(in req); // parameter pointer
            let _ = r.word(in req); // parameter load
            if r.bad {
                return false;
            }
        }
        if r.bad {
            return false;
        }
    }
    true
}

fn expects_live_counters(in req: Slice[u8], in reader: Reader) -> bool {
    let mut r = Reader { pos: reader.pos, bad: reader.bad };
    if !skip_wide_entries(in req, inout r) {
        return false;
    }
    r.word(in req) == SET && !r.bad
}

pub struct Trailers {
    pub alloc_stats: bool,
    pub layout_start: u64,
    pub layout_end: u64,
    // Where the `.vasm` files are in the request; empty when it has none.
    pub assembly_start: u64,
    pub assembly_end: u64,
    // Where the verifiers' metadata is; empty when the request has none.
    pub verifier_start: u64,
    pub verifier_end: u64,
}

fn trailers(in req: Slice[u8], in reader: Reader) -> Trailers {
    let mut found = Trailers {
        alloc_stats: false,
        layout_start: 0,
        layout_end: 0,
        assembly_start: 0,
        assembly_end: 0,
        verifier_start: 0,
        verifier_end: 0,
    };
    let mut r = Reader { pos: reader.pos, bad: reader.bad };
    if !skip_wide_entries(in req, inout r) {
        return found;
    }
    let v2 = r.word(in req) == SET;
    if r.bad {
        return found;
    }
    if v2 {
        for _ in 0..RUNTIME_ARGS {
            let _ = r.word(in req);
        }
        let _ = r.span(in req);
    }
    while r.pos < req.len() && !r.bad {
        let tag = r.word(in req);
        if tag == SET {
            found.alloc_stats = true;
        } else if tag == LAYOUT_TRAILER {
            let (start, end) = r.span(in req);
            found.layout_start = start;
            found.layout_end = end;
        } else if tag == ASSEMBLY_TRAILER {
            let (start, end) = r.span(in req);
            found.assembly_start = start;
            found.assembly_end = end;
        } else if tag == VERIFIER_TRAILER {
            let (start, end) = r.span(in req);
            found.verifier_start = start;
            found.verifier_end = end;
        } else {
            break;
        }
    }
    found
}

pub fn library_trailers(in req: Slice[u8]) -> Trailers {
    let mut r = Reader { pos: 0, bad: false };
    let _ = r.span(in req); // triple
    let _ = r.span(in req); // flags
    let _ = r.span(in req); // module name
    let _ = r.word(in req); // keep the CLIF
    let _ = r.word(in req); // options
    let exports = r.word(in req);
    for _ in 0..exports {
        let _ = r.span(in req); // instance key
        let _ = r.span(in req); // symbol
        if r.bad {
            break;
        }
    }
    let _ = r.span(in req); // calls input
    trailers(in req, in r)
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

fn push_trailer_rows(inout rows:ChunkSeq[u64],in found:Trailers) {
    rows.push(if found.alloc_stats {1} else {0});
    rows.push(found.layout_start);
    rows.push(found.layout_end);
    rows.push(found.assembly_start);
    rows.push(found.assembly_end);
    rows.push(found.verifier_start);
    rows.push(found.verifier_end);
}
fn observe_full(in req:Slice[u8])->ChunkSeq[u64] {
    let found=library_trailers(in req);
    let mut rows=ChunkSeq::new[u64]();
    push_trailer_rows(inout rows,in found);
    rows
}
fn observe_at(in req:Slice[u8],start:u64,bad:bool)->ChunkSeq[u64] {
    let reader=Reader{pos:start,bad:bad};
    let live=expects_live_counters(in req,in reader);
    let found=trailers(in req,in reader);
    let mut rows=ChunkSeq::new[u64]();
    rows.push(if live {1}else{0});
    rows.push(reader.pos);
    rows.push(if reader.bad {1}else{0});
    push_trailer_rows(inout rows,in found);
    rows
}
fn observe_word(in req:Slice[u8],start:u64,bad:bool)->ChunkSeq[u64] {
    let mut reader=Reader{pos:start,bad:bad};
    let value=reader.word(in req);
    let mut rows=ChunkSeq::new[u64]();
    rows.push(value);
    rows.push(reader.pos);
    rows.push(if reader.bad {1}else{0});
    rows
}
fn observe_span(in req:Slice[u8],start:u64,bad:bool)->ChunkSeq[u64] {
    let mut reader=Reader{pos:start,bad:bad};
    let (lo,hi)=reader.span(in req);
    let mut rows=ChunkSeq::new[u64]();
    rows.push(lo);
    rows.push(hi);
    rows.push(reader.pos);
    rows.push(if reader.bad {1}else{0});
    rows
}
// v2 all trailer spans
fn case_0()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==249 && rows.try_get(2).unwrap_or(0)==251 && rows.try_get(3).unwrap_or(0)==267 && rows.try_get(4).unwrap_or(0)==270 && rows.try_get(5).unwrap_or(0)==286 && rows.try_get(6).unwrap_or(0)==290
}
// legacy all trailers
fn case_1()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==190 && rows.try_get(2).unwrap_or(0)==192 && rows.try_get(3).unwrap_or(0)==208 && rows.try_get(4).unwrap_or(0)==211 && rows.try_get(5).unwrap_or(0)==227 && rows.try_get(6).unwrap_or(0)==231
}
// legacy no trailers
fn case_2()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// v2 no trailers
fn case_3()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000000100000000000000770100000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000300000000000000616269");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// zero exports and wide
fn case_4()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000000000000000000001000000000000006300000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==158 && rows.try_get(2).unwrap_or(0)==160 && rows.try_get(3).unwrap_or(0)==176 && rows.try_get(4).unwrap_or(0)==179 && rows.try_get(5).unwrap_or(0)==195 && rows.try_get(6).unwrap_or(0)==199
}
// two exports and wide entries
fn case_5()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000200000000000000010000000000000061010000000000000062010000000000000063010000000000000064010000000000000063020000000000000001000000000000007701000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000007100000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==292 && rows.try_get(2).unwrap_or(0)==294 && rows.try_get(3).unwrap_or(0)==310 && rows.try_get(4).unwrap_or(0)==313 && rows.try_get(5).unwrap_or(0)==329 && rows.try_get(6).unwrap_or(0)==333
}
// legacy non-SET flag
fn case_6()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==190 && rows.try_get(2).unwrap_or(0)==192 && rows.try_get(3).unwrap_or(0)==208 && rows.try_get(4).unwrap_or(0)==211 && rows.try_get(5).unwrap_or(0)==227 && rows.try_get(6).unwrap_or(0)==231
}
// zero length fields
fn case_7()->bool {
    let req=bytes_from_hex(in "000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000000000000000000004d4554524f4c415900000000000000000200000000000000000000000000000003000000000000000000000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==200 && rows.try_get(2).unwrap_or(0)==200 && rows.try_get(3).unwrap_or(0)==216 && rows.try_get(4).unwrap_or(0)==216 && rows.try_get(5).unwrap_or(0)==232 && rows.try_get(6).unwrap_or(0)==232
}
// all reversed trailer kinds
fn case_8()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626903000000000000000100000000000000760200000000000000020000000000000061614d4554524f4c415901000000000000006c0100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==276 && rows.try_get(2).unwrap_or(0)==277 && rows.try_get(3).unwrap_or(0)==258 && rows.try_get(4).unwrap_or(0)==260 && rows.try_get(5).unwrap_or(0)==241 && rows.try_get(6).unwrap_or(0)==242
}
// duplicates last span wins
fn case_9()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000003000000000000006162694d4554524f4c41590100000000000000614d4554524f4c4159020000000000000062630200000000000000010000000000000064020000000000000002000000000000006566030000000000000001000000000000006703000000000000000200000000000000686901000000000000000100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==258 && rows.try_get(2).unwrap_or(0)==260 && rows.try_get(3).unwrap_or(0)==293 && rows.try_get(4).unwrap_or(0)==295 && rows.try_get(5).unwrap_or(0)==328 && rows.try_get(6).unwrap_or(0)==330
}
// unknown first stops before all
fn case_10()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000000100000000000000770100000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000300000000000000616269630000000000000001000000000000004d4554524f4c4159010000000000000078");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// unknown middle retains prefix
fn case_11()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000000100000000000000770100000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000300000000000000616269010000000000000002000000000000000300000000000000616263630000000000000003000000000000000b000000000000006e6f74207363616e6e6564");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==249 && rows.try_get(4).unwrap_or(0)==252 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// unknown last retains prefix
fn case_12()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c41590100000000000000616300000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==249 && rows.try_get(2).unwrap_or(0)==250 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// empty request
fn case_13()->bool {
    let req=bytes_from_hex(in "");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// short first length word
fn case_14()->bool {
    let req=bytes_from_hex(in "01000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated triple
fn case_15()->bool {
    let req=bytes_from_hex(in "0100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated export count
fn case_16()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated export span
fn case_17()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated calls payload
fn case_18()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated wide count
fn case_19()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated wide name
fn case_20()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000000100000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated three flag words
fn case_21()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated parameter count
fn case_22()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated parameter load
fn case_23()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated v2 flag
fn case_24()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d00000000000000000000000000000000010000000000000001000000000000006901000000000000007301000000000000006301000000000000000100000000000000770100000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated v2 runtime
fn case_25()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated v2 interface
fn case_26()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000003000000000000006162");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// truncated first trailer tag
fn case_27()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// stats retained on truncated layout tag
fn case_28()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c41");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// layout retained on truncated assembly span
fn case_29()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c79020000000000000003000000000000");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==249 && rows.try_get(2).unwrap_or(0)==251 && rows.try_get(3).unwrap_or(0)==259 && rows.try_get(4).unwrap_or(0)==259 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// layout assembly retained on truncated verifier payload
fn case_30()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d6574");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==249 && rows.try_get(2).unwrap_or(0)==251 && rows.try_get(3).unwrap_or(0)==267 && rows.try_get(4).unwrap_or(0)==270 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// overflow layout length refuses payload
fn case_31()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c4159ffffffffffffffff6c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// overflow triple length refuses
fn case_32()->bool {
    let req=bytes_from_hex(in "ffffffffffffffff78000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// large wide param count bounded by bytes
fn case_33()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000640000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// duplicate malformed layout clears previous
fn case_34()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000003000000000000006162694d4554524f4c41590100000000000000614d4554524f4c4159020000000000000062");
    let rows=observe_full(in req);
    rows.len()==7 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0
}
// at v2 valid reader stays unchanged
fn case_35()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_at(in req,77,false);
    rows.len()==10 && rows.try_get(0).unwrap_or(0)==1 && rows.try_get(1).unwrap_or(0)==77 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==1 && rows.try_get(4).unwrap_or(0)==249 && rows.try_get(5).unwrap_or(0)==251 && rows.try_get(6).unwrap_or(0)==267 && rows.try_get(7).unwrap_or(0)==270 && rows.try_get(8).unwrap_or(0)==286 && rows.try_get(9).unwrap_or(0)==290
}
// at legacy valid reader stays unchanged
fn case_36()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d000000000000000000000000000000000100000000000000010000000000000069010000000000000073010000000000000063010000000000000001000000000000007701000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_at(in req,77,false);
    rows.len()==10 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==77 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==1 && rows.try_get(4).unwrap_or(0)==190 && rows.try_get(5).unwrap_or(0)==192 && rows.try_get(6).unwrap_or(0)==208 && rows.try_get(7).unwrap_or(0)==211 && rows.try_get(8).unwrap_or(0)==227 && rows.try_get(9).unwrap_or(0)==231
}
// at bad reader refuses, preserves bad
fn case_37()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_at(in req,77,true);
    rows.len()==10 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==77 && rows.try_get(2).unwrap_or(0)==1 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0 && rows.try_get(7).unwrap_or(0)==0 && rows.try_get(8).unwrap_or(0)==0 && rows.try_get(9).unwrap_or(0)==0
}
// at cursor beyond object refuses
fn case_38()->bool {
    let req=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    let rows=observe_at(in req,291,false);
    rows.len()==10 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==291 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==0 && rows.try_get(4).unwrap_or(0)==0 && rows.try_get(5).unwrap_or(0)==0 && rows.try_get(6).unwrap_or(0)==0 && rows.try_get(7).unwrap_or(0)==0 && rows.try_get(8).unwrap_or(0)==0 && rows.try_get(9).unwrap_or(0)==0
}
// word exact little-endian
fn case_39()->bool {
    let req=bytes_from_hex(in "0102030405060708");
    let rows=observe_word(in req,0,false);
    rows.len()==3 && rows.try_get(0).unwrap_or(0)==578437695752307201 && rows.try_get(1).unwrap_or(0)==8 && rows.try_get(2).unwrap_or(0)==0
}
// word short refuses without moving
fn case_40()->bool {
    let req=bytes_from_hex(in "010203");
    let rows=observe_word(in req,0,false);
    rows.len()==3 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==1
}
// word positive offset exact
fn case_41()->bool {
    let req=bytes_from_hex(in "ff0900000000000000");
    let rows=observe_word(in req,1,false);
    rows.len()==3 && rows.try_get(0).unwrap_or(0)==9 && rows.try_get(1).unwrap_or(0)==9 && rows.try_get(2).unwrap_or(0)==0
}
// word wrap cursor refuses
fn case_42()->bool {
    let req=bytes_from_hex(in "00");
    let rows=observe_word(in req,18446744073709551614,false);
    rows.len()==3 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==18446744073709551614 && rows.try_get(2).unwrap_or(0)==1
}
// word existing bad sticky
fn case_43()->bool {
    let req=bytes_from_hex(in "0900000000000000");
    let rows=observe_word(in req,0,true);
    rows.len()==3 && rows.try_get(0).unwrap_or(0)==9 && rows.try_get(1).unwrap_or(0)==8 && rows.try_get(2).unwrap_or(0)==1
}
// span exact length and boundaries
fn case_44()->bool {
    let req=bytes_from_hex(in "02000000000000000a0b");
    let rows=observe_span(in req,0,false);
    rows.len()==4 && rows.try_get(0).unwrap_or(0)==8 && rows.try_get(1).unwrap_or(0)==10 && rows.try_get(2).unwrap_or(0)==10 && rows.try_get(3).unwrap_or(0)==0
}
// span past end sets bad and leaves post-length cursor
fn case_45()->bool {
    let req=bytes_from_hex(in "03000000000000000a0b");
    let rows=observe_span(in req,0,false);
    rows.len()==4 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==8 && rows.try_get(3).unwrap_or(0)==1
}
// span overflowing length sets bad
fn case_46()->bool {
    let req=bytes_from_hex(in "ffffffffffffffff0a");
    let rows=observe_span(in req,0,false);
    rows.len()==4 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==8 && rows.try_get(3).unwrap_or(0)==1
}
// span zero length at end
fn case_47()->bool {
    let req=bytes_from_hex(in "0000000000000000");
    let rows=observe_span(in req,0,false);
    rows.len()==4 && rows.try_get(0).unwrap_or(0)==8 && rows.try_get(1).unwrap_or(0)==8 && rows.try_get(2).unwrap_or(0)==8 && rows.try_get(3).unwrap_or(0)==0
}
// span short length sticky bad but zero range at cursor
fn case_48()->bool {
    let req=bytes_from_hex(in "0000");
    let rows=observe_span(in req,0,false);
    rows.len()==4 && rows.try_get(0).unwrap_or(0)==0 && rows.try_get(1).unwrap_or(0)==0 && rows.try_get(2).unwrap_or(0)==0 && rows.try_get(3).unwrap_or(0)==1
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
    42
}

```

## Producer primitive replay

The actual producer in
`packages/vesper-export-build/src/native_request.ves` builds a request
using `put_word` and `put_bytes`. The complete producer additionally
depends on the checked interface, compiler flags, calls wire,
wide-export records and optional payload sources. The following
test-only composition uses those exact production write primitives
with the explicit example fields above; it compares every byte
against the independent raw packet, then checks the actual
reader's output. To replay, retain the unchanged reader projection,
hex helper and observer functions from the preceding source,
replace the synthetic case functions and main with the following.
The check and each evaluator/JIT/native replay should return 42.
This is not an extraction of the entire upstream request builder.

```vesper
fn put_word(inout r#out: ChunkSeq[u8], v: u64) {
    let at = r#out.len();
    r#out.resize(at +% WORD_BYTES, 0);
    let ok = r#out.try_write_u64_le(at, v);
}

fn put_bytes(inout r#out: ChunkSeq[u8], in b: Slice[u8]) {
    put_word(inout r#out, b.len());
    r#out.extend(in b);
}


fn main()->u64 {
    let mut q=ChunkSeq::new[u8]();
    put_bytes(inout q,in "x".as_bytes());
    put_bytes(inout q,in "".as_bytes());
    put_bytes(inout q,in "m".as_bytes());
    put_word(inout q,0);
    put_word(inout q,0);
    put_word(inout q,1);
    put_bytes(inout q,in "i".as_bytes());
    put_bytes(inout q,in "s".as_bytes());
    put_bytes(inout q,in "c".as_bytes());
    put_word(inout q,1);
    put_bytes(inout q,in "w".as_bytes());
    put_word(inout q,1);
    put_word(inout q,0);
    put_word(inout q,1);
    put_word(inout q,2);
    put_word(inout q,1);
    put_word(inout q,0);
    put_word(inout q,0);
    put_word(inout q,1);
    put_word(inout q,1);
    for i in 1..7 {put_word(inout q,i);}
    put_bytes(inout q,in "abi".as_bytes());
    put_word(inout q,SET);
    put_word(inout q,LAYOUT_TRAILER);
    put_bytes(inout q,in "ly".as_bytes());
    put_word(inout q,ASSEMBLY_TRAILER);
    put_bytes(inout q,in "asm".as_bytes());
    put_word(inout q,VERIFIER_TRAILER);
    put_bytes(inout q,in "meta".as_bytes());
    let expect=bytes_from_hex(in "010000000000000078000000000000000001000000000000006d0000000000000000000000000000000001000000000000000100000000000000690100000000000000730100000000000000630100000000000000010000000000000077010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000030000000000000061626901000000000000004d4554524f4c415902000000000000006c790200000000000000030000000000000061736d030000000000000004000000000000006d657461");
    if q.len()!=expect.len(){return 101;}
    for i in 0..q.len() {
        if q.try_get(i).unwrap_or(0)!=expect.try_get(i).unwrap_or(0){return 102;}
    }
    let rows=observe_full(in q);
    if rows.len()!=7{return 103;}
    if rows.try_get(0).unwrap_or(0)!=1{return 104;}
    if rows.try_get(1).unwrap_or(0)!=249{return 105;}
    if rows.try_get(2).unwrap_or(0)!=251{return 106;}
    if rows.try_get(3).unwrap_or(0)!=267{return 107;}
    if rows.try_get(4).unwrap_or(0)!=270{return 108;}
    if rows.try_get(5).unwrap_or(0)!=286{return 109;}
    if rows.try_get(6).unwrap_or(0)!=290{return 110;}
    42
}

```

## Mutation controls

Apply one replacement to the production reader closure at a time
and keep all original fixture expectations. The indicated case
should reject the mutant. The changed result is the expected
complete output of the mutated observer on the same exact
input; the original direct equality should not hold.

### word_stride

Case `case_39`.

Before:
```vesper
let end = (self.pos +% WORD_BYTES);
```
After:
```vesper
let end = (self.pos +% 1);
```

Changed observer words: `[578437695752307201,1,0]`.

### word_wrong_offset

Case `case_39`.

Before:
```vesper
let v = le_word_at(in req, self.pos);
```
After:
```vesper
let v = le_word_at(in req, end);
```

Changed observer words: `[0,8,0]`.

### word_no_advance

Case `case_39`.

Before:
```vesper
self.pos = end;
        v
```
After:
```vesper
self.pos = self.pos;
        v
```

Changed observer words: `[578437695752307201,0,0]`.

### word_ignore_bad

Case `case_40`.

Before:
```vesper
self.bad = true;
            return 0;
```
After:
```vesper
self.bad = false;
            return 0;
```

Changed observer words: `[0,0,0]`.

### span_wrong_start

Case `case_44`.

Before:
```vesper
let start = self.pos;
```
After:
```vesper
let start = 0;
```

Changed observer words: `[0,2,2,0]`.

### span_wrong_end

Case `case_44`.

Before:
```vesper
let end = (start +% len);
```
After:
```vesper
let end = start;
```

Changed observer words: `[8,8,8,0]`.

### span_no_advance

Case `case_44`.

Before:
```vesper
self.pos = end;
        (start, end)
```
After:
```vesper
self.pos = start;
        (start, end)
```

Changed observer words: `[8,10,8,0]`.

### span_end_strict

Case `case_44`.

Before:
```vesper
if end < start || end > req.len() {
```
After:
```vesper
if end < start || end >= req.len() {
```

Changed observer words: `[0,0,8,1]`.

### skip_entries

Case `case_0`.

Before:
```vesper
let entries = r.word(in req);
```
After:
```vesper
let entries = 0;
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### skip_symbol

Case `case_0`.

Before:
```vesper
let _ = r.span(in req);
        let _ = r.word(in req); // result pointer
```
After:
```vesper
let _ = r.word(in req);
        let _ = r.word(in req); // result pointer
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### skip_result_flag

Case `case_0`.

Before:
```vesper
let _ = r.word(in req); // result pointer
```
After:
```vesper

```

Changed observer words: `[0,0,0,0,0,0,0]`.

### skip_param_count

Case `case_0`.

Before:
```vesper
let params = r.word(in req);
```
After:
```vesper
let params = 0;
```

Changed observer words: `[1,0,0,0,0,0,0]`.

### skip_param_load

Case `case_0`.

Before:
```vesper
let _ = r.word(in req); // parameter load
```
After:
```vesper

```

Changed observer words: `[1,0,0,190,193,0,0]`.

### live_flag_inverse

Case `case_35`.

Before:
```vesper
r.word(in req) == SET && !r.bad
```
After:
```vesper
r.word(in req) != SET && !r.bad
```

Changed observer words: `[0,77,0,1,249,251,267,270,286,290]`.

### v2_flag_inverse

Case `case_1`.

Before:
```vesper
let v2 = r.word(in req) == SET;
```
After:
```vesper
let v2 = r.word(in req) != SET;
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### runtime_count

Case `case_0`.

Before:
```vesper
for _ in 0..RUNTIME_ARGS {
```
After:
```vesper
for _ in 0..(RUNTIME_ARGS -% 1) {
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### skip_interface

Case `case_0`.

Before:
```vesper
let _ = r.span(in req);
    }
    while r.pos
```
After:
```vesper
let _ = r.word(in req);
    }
    while r.pos
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### stats_false

Case `case_0`.

Before:
```vesper
found.alloc_stats = true;
```
After:
```vesper
found.alloc_stats = false;
```

Changed observer words: `[0,249,251,267,270,286,290]`.

### layout_end_wrong

Case `case_0`.

Before:
```vesper
found.layout_end = end;
```
After:
```vesper
found.layout_end = start;
```

Changed observer words: `[1,249,249,267,270,286,290]`.

### assembly_start_wrong

Case `case_0`.

Before:
```vesper
found.assembly_start = start;
```
After:
```vesper
found.assembly_start = end;
```

Changed observer words: `[1,249,251,270,270,286,290]`.

### verifier_end_wrong

Case `case_0`.

Before:
```vesper
found.verifier_end = end;
```
After:
```vesper
found.verifier_end = start;
```

Changed observer words: `[1,249,251,267,270,286,286]`.

### unknown_continue

Case `case_10`.

Before:
```vesper
} else {
            break;
        }
    }
    found
```
After:
```vesper
} else {
            continue;
        }
    }
    found
```

Changed observer words: `[1,257,258,0,0,0,0]`.

### first_layout

Case `case_9`.

Before:
```vesper
found.layout_start = start;
            found.layout_end = end;
```
After:
```vesper
if found.layout_start == 0 {found.layout_start = start; found.layout_end = end;}
```

Changed observer words: `[1,241,242,293,295,328,330]`.

### export_count

Case `case_0`.

Before:
```vesper
let exports = r.word(in req);
```
After:
```vesper
let exports = 0;
```

Changed observer words: `[0,0,0,0,0,0,0]`.

### skip_calls

Case `case_0`.

Before:
```vesper
let _ = r.span(in req); // calls input
```
After:
```vesper
let _ = r.word(in req); // calls input
```

Changed observer words: `[0,0,0,0,0,0,0]`.
