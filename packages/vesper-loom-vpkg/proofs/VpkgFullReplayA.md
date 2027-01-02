# Vpkg full replay, part 1 of 4

Concatenate the Vesper blocks in alphabetical part order, preserving newlines. See [VpkgArchiveProof.md](VpkgArchiveProof.md) for scope and expected observations.

```vesper
// The portable naming policy of tree entry names (`validate_name` in
// src/tree.rs), and the UTF-8 and control-character scans the derivation
// labels share.

pub fn byte(in s: Slice[u8], i: u64) -> u8 {
    s.try_get(i).unwrap_or(0)
}

fn cont(in s: Slice[u8], i: u64) -> bool {
    i < s.len() && byte(in s, i) >= 128 && byte(in s, i) < 192
}

// The length of the UTF-8 sequence that starts at `i`, or 0 when it is
// not valid UTF-8 (overlong forms, surrogates and code points above
// U+10FFFF are invalid, as in `std::str::from_utf8`).
pub fn seq_len(in s: Slice[u8], i: u64) -> u64 {
    let b0 = byte(in s, i);
    if b0 < 128 {
        return 1;
    }
    if b0 < 194 {
        return 0;
    }
    if b0 < 224 {
        if cont(in s, i +% 1) {
            return 2;
        }
        return 0;
    }
    if b0 < 240 {
        let b1 = byte(in s, i +% 1);
        if !cont(in s, i +% 1) || !cont(in s, i +% 2) {
            return 0;
        }
        if b0 == 224 && b1 < 160 {
            return 0;
        }
        if b0 == 237 && b1 >= 160 {
            return 0;
        }
        return 3;
    }
    if b0 < 245 {
        let b1 = byte(in s, i +% 1);
        if !cont(in s, i +% 1) || !cont(in s, i +% 2) || !cont(in s, i +% 3) {
            return 0;
        }
        if b0 == 240 && b1 < 144 {
            return 0;
        }
        if b0 == 244 && b1 >= 144 {
            return 0;
        }
        return 4;
    }
    0
}

// SWAR masks over the 8 bytes of a little-endian word.
const HIGH: u64 = 9259542123273814144;
const ONES: u64 = 72340172838076673;
const ALL: u64 = 18446744073709551615;

// Whether the 8 bytes at `i` are all ASCII and none is a control character
// (below 32 or 127), or false when fewer than 8 bytes are left.
fn plain8(in s: Slice[u8], i: u64) -> bool {
    match s.try_read_u64_le(i) {
        Option::Some(w) => {
            let below = (w -% (ONES *% 32)) & (w ^ ALL);
            let x = w ^ (ONES *% 127);
            let del = (x -% ONES) & (x ^ ALL);
            ((w | below | del) & HIGH) == 0
        },
        Option::None => false,
    }
}

// Whether the 8 bytes at `i` are all ASCII, or false when fewer are left.
fn ascii8(in s: Slice[u8], i: u64) -> bool {
    match s.try_read_u64_le(i) {
        Option::Some(w) => (w & HIGH) == 0,
        Option::None => false,
    }
}

// Whether `s` is valid UTF-8.
pub fn is_utf8(in s: Slice[u8]) -> bool {
    let len = s.len();
    let mut i = ascii_prefix(in s, false);
    if i >= len {
        return true;
    }
    loop {
        if i >= len {
            return true;
        }
        if byte(in s, i) < 128 {
            i = i +% 1;
        } else {
            let n = seq_len(in s, i);
            if n == 0 {
                return false;
            }
            i = i +% n;
        }
    }
}

// The length of the leading run of whole 8-byte words of `s` that are ASCII
// (and, with `plain`, hold no control character), or `s.len()` when the
// rest of `s` after that run passes the same test, read as the overlapping
// last word.
fn ascii_prefix(in s: Slice[u8], plain: bool) -> u64 {
    let len = s.len();
    let mut i: u64 = 0;
    loop {
        if (i +% 8) > len {
            break;
        }
        let ok = if plain {
            plain8(in s, i)
        } else {
            ascii8(in s, i)
        };
        if !ok {
            return i;
        }
        i = i +% 8;
    }
    if i >= len {
        return len;
    }
    if len >= 8 {
        let last = len -% 8;
        let ok = if plain {
            plain8(in s, last)
        } else {
            ascii8(in s, last)
        };
        if ok {
            return len;
        }
    }
    i
}

// Whether the character at `i` (of UTF-8 length `n`) is a control
// character (`char::is_control`: U+0000..U+001F, U+007F..U+009F).
pub fn is_control_at(in s: Slice[u8], i: u64, n: u64) -> bool {
    let b0 = byte(in s, i);
    if n == 1 {
        return b0 < 32 || b0 == 127;
    }
    if n == 2 && b0 == 194 {
        return byte(in s, i +% 1) < 160;
    }
    false
}

// Whether valid UTF-8 `s` holds a control character.
pub fn has_control(in s: Slice[u8]) -> bool {
    let len = s.len();
    let mut i = ascii_prefix(in s, true);
    loop {
        if i >= len {
            return false;
        }
        let b = byte(in s, i);
        if b < 128 {
            if b < 32 || b == 127 {
                return true;
            }
            i = i +% 1;
            continue;
        }
        let n = seq_len(in s, i);
        if n == 0 {
            return false;
        }
        if is_control_at(in s, i, n) {
            return true;
        }
        i = i +% n;
    }
}

fn upper(b: u8) -> u8 {
    if b >= 97 && b <= 122 { b -% 32 } else { b }
}

// Whether the stem (the name up to its first '.') is a Windows device
// name: CON, PRN, AUX, NUL, or COM/LPT followed by one ASCII digit.
fn reserved(in s: Slice[u8]) -> bool {
    let mut stem: u64 = 0;
    loop {
        if stem >= s.len() || byte(in s, stem) == 46 {
            break;
        }
        stem = stem +% 1;
    }
    let a = upper(byte(in s, 0));
    let b = upper(byte(in s, 1));
    let c = upper(byte(in s, 2));
    if stem == 3 {
        return (a == 67 && b == 79 && c == 78)
            || (a == 80 && b == 82 && c == 78)
            || (a == 65 && b == 85 && c == 88)
            || (a == 78 && b == 85 && c == 76);
    }
    if stem == 4 {
        let d = byte(in s, 3);
        let com = a == 67 && b == 79 && c == 77;
        let lpt = a == 76 && b == 80 && c == 84;
        return (com || lpt) && d >= 48 && d <= 57;
    }
    false
}

// The ASCII bytes a name may not hold, as bits of two masks (bytes 0..63
// and 64..127): the separators, the Windows-reserved punctuation and the
// control characters.
const ASCII_BAD_LO: u64 = 15276355093050425343;
const ASCII_BAD_HI: u64 = 10376293541730058240;

fn ascii_bad(b: u8) -> bool {
    let w = widen_u32(b);
    if w < 64 {
        (wrapping_shr_u64(ASCII_BAD_LO, w) & 1) != 0
    } else {
        (wrapping_shr_u64(ASCII_BAD_HI, w -% 64) & 1) != 0
    }
}

// The NameError code of a bad ASCII byte: 4 a separator, 5 reserved
// punctuation, 6 a control character.
fn ascii_code(b: u8) -> u64 {
    if b == 47 || b == 92 {
        4
    } else if b < 32 || b == 127 {
        6
    } else {
        5
    }
}

// 0 for a valid name, else the NameError code (see `name_error`). One pass
// checks UTF-8 and finds the first bad character; UTF-8 (9) and the length
// and dot checks (1, 2, 3) come before it, as in `validate_name`.
pub fn name_code(in s: Slice[u8]) -> u64 {
    let n = s.len();
    let mut code: u64 = 0;
    let mut i: u64 = 0;
    loop {
        if i >= n {
            break;
        }
        let b = byte(in s, i);
        if b < 128 {
            if code == 0 && ascii_bad(b) {
                code = ascii_code(b);
            }
            i = i +% 1;
        } else {
            let len = seq_len(in s, i);
            if len == 0 {
                return 9;
            }
            if code == 0 && is_control_at(in s, i, len) {
                code = 6;
            }
            i = i +% len;
        }
    }
    if n == 0 {
        return 1;
    }
    if n > 255 {
        return 2;
    }
    if (n == 1 && byte(in s, 0) == 46) || (n == 2 && byte(in s, 0) == 46 && byte(in s, 1) == 46) {
        return 3;
    }
    if code != 0 {
        return code;
    }
    let last = byte(in s, n -% 1);
    if last == 46 || last == 32 {
        return 8;
    }
    if reserved(in s) {
        return 7;
    }
    0
}


// The files of one package: a list of paths and contents, the order they are
// archived in and the rules their paths follow.

pub const MANIFEST_NAME: Str = "Loom.toml";
// The directory a package may not carry: unpacked, it could run hooks.
const VCS_DIRECTORY: Str = ".git";

pub const SEPARATOR: u8 = 47;
const UPPER_A: u8 = 65;
const UPPER_Z: u8 = 90;
const CASE_OFFSET: u8 = 32;

// Entry `i` has the path `paths[path_start(i)..path_end(i)]`, relative to the
// package root and separated by `/`, and the contents
// `data[data_start(i)..data_end(i)]`.
pub struct Files {
    pub paths: ChunkSeq[u8],
    pub path_ends: ChunkSeq[u64],
    pub data: ChunkSeq[u8],
    pub data_ends: ChunkSeq[u64],
}

pub fn new_files() -> Files {
    Files {
        paths: ChunkSeq::new[u8](),
        path_ends: ChunkSeq::new[u64](),
        data: ChunkSeq::new[u8](),
        data_ends: ChunkSeq::new[u64](),
    }
}

pub fn push_file(inout files: Files, in path: Slice[u8], in contents: Slice[u8]) {
    files.paths.extend(in path);
    files.path_ends.push(files.paths.len());
    files.data.extend(in contents);
    files.data_ends.push(files.data.len());
}

pub fn file_count(in files: Files) -> u64 {
    files.path_ends.len()
}

fn at(in ends: Slice[u64], i: u64) -> u64 {
    ends.try_get(i).unwrap_or(0)
}

pub fn path_start(in files: Files, i: u64) -> u64 {
    if i == 0 {
        0
    } else {
        at(in files.path_ends.as_slice(), i -% 1)
    }
}

pub fn path_end(in files: Files, i: u64) -> u64 {
    at(in files.path_ends.as_slice(), i)
}

pub fn data_start(in files: Files, i: u64) -> u64 {
    if i == 0 {
        0
    } else {
        at(in files.data_ends.as_slice(), i -% 1)
    }
}

pub fn data_end(in files: Files, i: u64) -> u64 {
    at(in files.data_ends.as_slice(), i)
}



pub fn same_text(in a: Slice[u8], in b: Slice[u8]) -> bool {
    a.eq(in b)
}

fn lower(b: u8) -> u8 {
    if b >= UPPER_A && b <= UPPER_Z {
        b +% CASE_OFFSET
    } else {
        b
    }
}

// Whether `path` is one every platform can hold: `/`-separated UTF-8 names
// that are each a portable file name (no `.` or `..`, no Windows device name
// or reserved character), none of them `.git`.
pub fn portable_path(in path: Slice[u8]) -> bool {
    let mut start: u64 = 0;
    let mut i: u64 = 0;
    loop {
        if i == path.len() || byte(in path, i) == SEPARATOR {
            let name = path[start..i];
            if name_code(in name) != 0 || same_folded(in name, in VCS_DIRECTORY.as_bytes()) {
                return false;
            }
            if i == path.len() {
                return true;
            }
            start = i +% 1;
        }
        i = i +% 1;
    }
}

fn same_folded(in a: Slice[u8], in b: Slice[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0..a.len() {
        if lower(byte(in a, i)) != lower(byte(in b, i)) {
            return false;
        }
    }
    true
}

// A path byte as a sort key. Folded order ignores ASCII case and puts `/`
// first, so that a path sits next to whatever it could clash with.
fn key(b: u8, folded: bool) -> u8 {
    if !folded {
        b
    } else if b == SEPARATOR {
        0
    } else {
        lower(b)
    }
}

// Whether entry `x` sorts before entry `y`.
fn before(in files: Files, x: u64, y: u64, folded: bool) -> bool {
    let a = path_start(in files, x);
    let b = path_start(in files, y);
    let m = path_end(in files, x) -% a;
    let n = path_end(in files, y) -% b;
    let shorter = if m < n { m } else { n };
    for i in 0..shorter {
        let p = key(byte(in files.paths.as_slice(), a +% i), folded);
        let q = key(byte(in files.paths.as_slice(), b +% i), folded);
        if p != q {
            return p < q;
        }
    }
    m < n
}

// The entry indices in ascending order of their paths (a merge sort).
pub fn order(in files: Files, folded: bool) -> ChunkSeq[u64] {
    let n = file_count(in files);
    let mut from: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
    for i in 0..n {
        from.push(i);
    }
    let mut width: u64 = 1;
    while width < n {
        let mut to: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
        let mut low: u64 = 0;
        while low < n {
            let middle = if low +% width < n { low +% width } else { n };
            let high = if middle +% width < n {
                middle +% width
            } else {
                n
            };
            let mut i = low;
            let mut j = middle;
            while i < middle || j < high {
                let left = at(in from.as_slice(), i);
                let right = at(in from.as_slice(), j);
                if j >= high || (i < middle && !before(in files, right, left, folded)) {
                    to.push(left);
                    i = i +% 1;
                } else {
                    to.push(right);
                    j = j +% 1;
                }
            }
            low = high;
        }
        from = to;
        width = width +% width;
    }
    from
}

// Whether paths `p` and `q`, neighbours in folded order, could be taken for
// one file: they differ only by case at some component, or one is a file
// where the other needs a directory.
pub fn clash(in p: Slice[u8], in q: Slice[u8]) -> bool {
    let shorter = if p.len() < q.len() { p.len() } else { q.len() };
    let mut start: u64 = 0;
    let mut i: u64 = 0;
    loop {
        let p_ends = i == p.len() || byte(in p, i) == SEPARATOR;
        let q_ends = i == q.len() || byte(in q, i) == SEPARATOR;
        if p_ends && q_ends {
            // One component, equal ignoring case.
            if !same_text(in p[start..i], in q[start..i]) {
                return true;
            }
            if i == p.len() || i == q.len() {
                return true;
            }
            start = i +% 1;
        } else if p_ends || q_ends || i >= shorter {
            return false;
        } else if lower(byte(in p, i)) != lower(byte(in q, i)) {
            return false;
        }
        i = i +% 1;
    }
}

// `files` with its entries in ascending byte order of their paths.
pub fn sorted(in files: Files) -> Files {
    let indices = order(in files, false);
    let mut r#out = new_files();
    for k in 0..indices.len() {
        let i = at(in indices.as_slice(), k);
        push_file(
            inout r#out,
            in files.paths[path_start(in files, i)..path_end(in files, i)],
            in files.data[data_start(in files, i)..data_end(in files, i)],
        );
    }
    r#out
}


pub sugar guard: stmt {
    rule (
        guard let Option::Some($name:ident) = $rhs:expr else {
            return $error:expr;
        }; $..rest:stmts
    ) => {
        let $name = match $rhs {
            Option::Some(payload) => payload,
            Option::None => {
                return $error;
            },
        };
        $..rest
    }
    rule (guard let $pat:pat = $rhs:expr else $diverge:block; $..rest:stmts) => {
        match $rhs {
            $pat => {
                $..rest
            },
            _ => {
                let rejected: Never = $diverge;
                rejected
            },
        }
    }
}

// The canonical tar header (POSIX ustar) of one regular file. Every field but
// the path and the size is fixed, so a header has one encoding, and reading
// one is building it again and comparing.

pub const BLOCK_BYTES: u64 = 512;
const BLOCK_MASK: u64 = BLOCK_BYTES - 1;
// Two zero blocks end the stream.
pub const END_BLOCKS: u64 = 2;

pub const NAME_BYTES: u64 = 100;
pub const PREFIX_BYTES: u64 = 155;
pub const SIZE_AT: u64 = 124;
pub const SIZE_DIGITS: u64 = 11;
pub const PREFIX_AT: u64 = 345;
const CHECKSUM_DIGITS: u64 = 6;
const RESERVED_BYTES: u64 = 12;
const OWNER_NAME_BYTES: u64 = 32;

const MODE: Str = "0000644";
const ZERO_NUMBER: Str = "0000000";
const ZERO_TIME: Str = "00000000000";
const BLANK_CHECKSUM: Str = "        ";
const REGULAR_FILE: u8 = 48;
const MAGIC: Str = "ustar";
const VERSION: Str = "00";

const OCTAL_BITS: u64 = 3;
const OCTAL_MASK: u64 = 7;
pub const DIGIT_ZERO: u8 = 48;
const SPACE: u8 = 32;

// How many bytes of `path` go in the prefix field: 0 when the whole path fits
// the name field, else the shortest prefix that leaves a name that fits.
// `None` when the path fits neither way.
pub fn prefix_length(in path: Slice[u8]) -> Option[u64] {
    let n = path.len();
    if n <= NAME_BYTES {
        return Option::Some(0);
    }
    for i in 0..n {
        if byte(in path, i) == SEPARATOR && n -% i -% 1 <= NAME_BYTES {
            if i > PREFIX_BYTES || i +% 1 == n {
                return Option::None;
            }
            return Option::Some(i);
        }
    }
    Option::None
}

fn pad_to(inout r#out: ChunkSeq[u8], length: u64) {
    r#out.resize(length, 0);
}

// Character `i` of the low `digits` octal digits of `value`, most significant
// first.
fn octal_digit(value: u64, digits: u64, i: u64) -> u8 {
    let shift = (digits -% 1 -% i) *% OCTAL_BITS;
    let digit = wrapping_shr_u64(value, wrapping_u32(shift)) & OCTAL_MASK;
    DIGIT_ZERO +% wrapping_u8(digit)
}

fn push_octal(inout r#out: ChunkSeq[u8], value: u64, digits: u64) {
    for i in 0..digits {
        r#out.push(octal_digit(value, digits, i));
    }
}

// The header of the file at `path` with `size` bytes, appended to `out`;
// false when the path does not fit.
pub fn push_header(inout r#out: ChunkSeq[u8], in path: Slice[u8], size: u64) -> bool {
    guard let Option::Some(split) = prefix_length(in path) else {
        return false;
    };
    let name_at = if split == 0 { 0 } else { split +% 1 };
    let start = r#out.len();
    r#out.extend(in path[name_at..path.len()]);
    pad_to(inout r#out, start +% NAME_BYTES);
    r#out.extend(in MODE.as_bytes());
    r#out.push(0);
    // uid, gid
    r#out.extend(in ZERO_NUMBER.as_bytes());
    r#out.push(0);
    r#out.extend(in ZERO_NUMBER.as_bytes());
    r#out.push(0);
    push_octal(inout r#out, size, SIZE_DIGITS);
    r#out.push(0);
    r#out.extend(in ZERO_TIME.as_bytes());
    r#out.push(0);
    let checksum_at = r#out.len();
    r#out.extend(in BLANK_CHECKSUM.as_bytes());
    r#out.push(REGULAR_FILE);
    // linkname
    let after_type = r#out.len();
    pad_to(inout r#out, after_type +% NAME_BYTES);
    r#out.extend(in MAGIC.as_bytes());
    r#out.push(0);
    r#out.extend(in VERSION.as_bytes());
    // uname, gname
    let after_version = r#out.len();
    pad_to(inout r#out, after_version +% OWNER_NAME_BYTES +% OWNER_NAME_BYTES);
    // devmajor, devminor
    r#out.extend(in ZERO_NUMBER.as_bytes());
    r#out.push(0);
    r#out.extend(in ZERO_NUMBER.as_bytes());
    r#out.push(0);
    let prefix_at = r#out.len();
    r#out.extend(in path[0..split]);
    pad_to(inout r#out, prefix_at +% PREFIX_BYTES +% RESERVED_BYTES);

    // The checksum is the sum of the header with its own field blank.
    let mut sum: u64 = 0;
    for i in start..r#out.len() {
        sum = sum +% widen_u64(byte(in r#out.as_slice(), i));
    }
    for i in 0..CHECKSUM_DIGITS {
        let _ = r#out.try_set(checksum_at +% i, octal_digit(sum, CHECKSUM_DIGITS, i));
    }
    let _ = r#out.try_set(checksum_at +% CHECKSUM_DIGITS, 0);
    let _ = r#out.try_set(checksum_at +% CHECKSUM_DIGITS +% 1, SPACE);
    true
}

// The header of the file at `path` with `size` bytes; empty when the path does
// not fit.
pub fn header_of(in path: Slice[u8], size: u64) -> ChunkSeq[u8] {
    let mut block: ChunkSeq[u8] = ChunkSeq::new[u8]();
    let _ = push_header(inout block, in path, size);
    block
}

// The number in the size field of the header `block`; `None` when the field
// is not all octal digits.
pub fn size_of(in block: Slice[u8]) -> Option[u64] {
    let mut value: u64 = 0;
    for i in 0..SIZE_DIGITS {
        let digit = byte(in block, SIZE_AT +% i);
        if digit < DIGIT_ZERO || digit > DIGIT_ZERO +% wrapping_u8(OCTAL_MASK) {
            return Option::None;
        }
        value = (value << OCTAL_BITS) | widen_u64(digit -% DIGIT_ZERO);
    }
    Option::Some(value)
}

fn field_length(in block: Slice[u8], at: u64, limit: u64) -> u64 {
    let mut n: u64 = 0;
    while n < limit && byte(in block, at +% n) != 0 {
        n = n +% 1;
    }
    n
}

// The path a header names: its prefix field, `/` and its name field.
pub fn path_of(in block: Slice[u8]) -> ChunkSeq[u8] {
    let mut path: ChunkSeq[u8] = ChunkSeq::new[u8]();
    let prefix = field_length(in block, PREFIX_AT, PREFIX_BYTES);
    if prefix > 0 {
        path.extend(in block[(PREFIX_AT)..PREFIX_AT +% prefix]);
        path.push(SEPARATOR);
    }
    let name = field_length(in block, 0, NAME_BYTES);
    path.extend(in block[0..name]);
    path
}

// The zero bytes that fill a file of `size` bytes to whole blocks.
pub fn padding(size: u64) -> u64 {
    (BLOCK_BYTES -% (size & BLOCK_MASK)) & BLOCK_MASK
}

// The stream bytes a file of `size` bytes takes, header included.
pub fn entry_bytes(size: u64) -> u64 {
    BLOCK_BYTES +% size +% padding(size)
}


fn holds_below(in files: Files, first: u64, in directory: Slice[u8]) -> bool {
    for k in first..file_count(in files) {
        let path = files.paths[path_start(in files, k)..path_end(in files, k)];
        if path.len() > directory.len()
            && path[0..directory.len()].eq(in directory)
            && path.try_get(directory.len()) == Option::Some(SEPARATOR)
        {
            return true;
        }
    }
    false
}

fn file_named(in files: Files, in name: Slice[u8]) -> Option[u64] {
    for k in 0..file_count(in files) {
        if name.eq(in files.paths[path_start(in files, k)..path_end(in files, k)]) {
            return Option::Some(k);
        }
    }
    Option::None
}
pub copy struct IoError {
    pub kind: u32,
    pub os: u32,
}

pub copy enum VpkgFault {
    // The compressed archive is over `MAX_ARCHIVE_BYTES`.
    ArchiveTooLarge,
    // The tar stream is over `MAX_UNPACKED_BYTES`.
    UnpackedTooLarge,
    // Not a zstd stream, or one that could not be written.
    BadCompression,
    // A tar stream that is not in the canonical form.
    NotCanonical,
    // A path a package cannot hold on every platform.
    BadPath,
    // A path too long for a tar header.
    PathTooLong,
    // Two paths that one file system could take for the same file.
    PathClash,
    // No `Loom.toml` at the package root.
    NoManifest,
    // A symbolic link or other entry that is not a regular file.
    NotAFile,
    // A `.gitignore` pattern with a POSIX character class.
    UnsupportedPattern,
    // The directory to unpack into is already there.
    DestinationExists,
    // A file system operation failed.
    Io,
}

pub struct VpkgError {
    pub fault: VpkgFault,
    // The path at fault, or empty.
    pub path: ChunkSeq[u8],
    // The operating-system error of an `Io` fault.
    pub io: IoError,
}

pub fn fault_at(kind: VpkgFault, in path: Slice[u8]) -> VpkgError {
    let mut at: ChunkSeq[u8] = ChunkSeq::new[u8]();
    at.extend(in path);
    VpkgError { fault: kind, path: at, io: IoError { kind: 0, os: 0 } }
}

pub fn fault_of(kind: VpkgFault) -> VpkgError {
    VpkgError { fault: kind, path: ChunkSeq::new[u8](), io: IoError { kind: 0, os: 0 } }
}

pub fn refuse_at(kind: VpkgFault, in path: Slice[u8]) eff [Fail[VpkgError]] {
    Fail::raise(fault_at(kind, in path));
}

pub const MAX_UNPACKED_BYTES: u64 = 67108864;

fn check_paths(in files: Files) eff [Fail[VpkgError]] {
    let folded = order(in files, true);
    let mut manifest = false;
    for k in 0..folded.len() {
        let i = folded.try_get(k).unwrap_or(0);
        let path = files.paths[path_start(in files, i)..path_end(in files, i)];
        if !portable_path(in path) {
            refuse_at(VpkgFault::BadPath, in path);
        }
        if same_text(in path, in MANIFEST_NAME.as_bytes()) {
            manifest = true;
        }
        if k > 0 {
            let j = folded.try_get(k -% 1).unwrap_or(0);
            let last = files.paths[path_start(in files, j)..path_end(in files, j)];
            if clash(in last, in path) {
                refuse_at(VpkgFault::PathClash, in path);
            }
        }
    }
    if !manifest {
        Fail::raise(fault_of(VpkgFault::NoManifest));
    }
}

fn tar_of(in files: Files) -> ChunkSeq[u8] eff [Fail[VpkgError]] {
    let sorted = order(in files, false);
    let end = BLOCK_BYTES *% END_BLOCKS;
    let mut tar: ChunkSeq[u8] = ChunkSeq::new[u8]();
    for k in 0..sorted.len() {
        let i = sorted.try_get(k).unwrap_or(0);
        let path = files.paths[path_start(in files, i)..path_end(in files, i)];
        let contents = files.data[data_start(in files, i)..data_end(in files, i)];
        if tar.len() +% entry_bytes(contents.len()) +% end > MAX_UNPACKED_BYTES {
            refuse_at(VpkgFault::UnpackedTooLarge, in path);
        }
        if !push_header(inout tar, in path, contents.len()) {
            refuse_at(VpkgFault::PathTooLong, in path);
        }
        tar.extend(in contents);
        let filled = tar.len() +% padding(contents.len());
        tar.resize(filled, 0);
    }
    let total = tar.len() +% end;
    tar.resize(total, 0);
    tar
}

fn all_zero(in bytes: Slice[u8]) -> bool {
    for i in 0..bytes.len() {
        if byte(in bytes, i) != 0 {
            return false;
        }
    }
    true
}

fn untar(in tar: Slice[u8]) -> Files eff [Fail[VpkgError]] {
    let mut files = new_files();
    let mut at: u64 = 0;
    loop {
        if tar.len() -% at < BLOCK_BYTES {
            Fail::raise(fault_of(VpkgFault::NotCanonical));
        }
        let block = tar[at..at +% BLOCK_BYTES];
        if all_zero(in block) {
            if tar.len() -% at != BLOCK_BYTES *% END_BLOCKS || !all_zero(in tar[at..tar.len()]) {
                Fail::raise(fault_of(VpkgFault::NotCanonical));
            }
            return files;
        }
        let path = path_of(in block);
        let size = match size_of(in block) {
            Option::Some(v) => v,
            Option::None => Fail::raise(fault_at(VpkgFault::NotCanonical, in path.as_slice())),
        };
        if !same_text(in header_of(in path.as_slice(), size).as_slice(), in block) {
            refuse_at(VpkgFault::NotCanonical, in path.as_slice());
        }
        at = at +% BLOCK_BYTES;
        let left = tar.len() -% at;
        if size > left || padding(size) > left -% size {
            refuse_at(VpkgFault::NotCanonical, in path.as_slice());
        }
        let data_after = at +% size;
        if !all_zero(in tar[data_after..data_after +% padding(size)]) {
            refuse_at(VpkgFault::NotCanonical, in path.as_slice());
        }
        push_file(inout files, in path.as_slice(), in tar[at..data_after]);
        at = data_after +% padding(size);
    }
}

fn check_order(in files: Files) eff [Fail[VpkgError]] {
    let sorted = order(in files, false);
    for k in 0..sorted.len() {
        if sorted.try_get(k).unwrap_or(0) != k {
            Fail::raise(fault_of(VpkgFault::NotCanonical));
        }
    }
}

const HEX_ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% HEX_ASCII_ZERO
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

fn fault_code(f:VpkgFault)->u64 {
    match f {
        VpkgFault::ArchiveTooLarge=>1,
        VpkgFault::UnpackedTooLarge=>2,
        VpkgFault::BadCompression=>3,
        VpkgFault::NotCanonical=>4,
        VpkgFault::BadPath=>5,
        VpkgFault::PathTooLong=>6,
        VpkgFault::PathClash=>7,
        VpkgFault::NoManifest=>8,
        VpkgFault::NotAFile=>9,
        VpkgFault::UnsupportedPattern=>10,
        VpkgFault::DestinationExists=>11,
        VpkgFault::Io=>12,
    }
}
fn archive_result(in files:Files)->ChunkSeq[u8] {
    handle Fail[VpkgError] in {
        check_paths(in files);
        let tar=tar_of(in files);
        let decoded=untar(in tar.as_slice());check_paths(in decoded);check_order(in decoded);
        let mut obs=ChunkSeq::new[u8]();push_word(inout obs,0);
        dump_blob(inout obs,in tar);dump_files(inout obs,in decoded);obs
    } with {
        return v=>v,
        raise(e,_)=>{let mut obs=ChunkSeq::new[u8]();push_word(inout obs,fault_code(e.fault));dump_blob(inout obs,in e.path);obs},
    }
}
fn external_result(in tar:ChunkSeq[u8])->ChunkSeq[u8] {
    handle Fail[VpkgError] in {
        let decoded=untar(in tar.as_slice());check_paths(in decoded);check_order(in decoded);
        let mut obs=ChunkSeq::new[u8]();push_word(inout obs,0);dump_files(inout obs,in decoded);obs
    } with {
        return v=>v,
        raise(e,_)=>{let mut obs=ChunkSeq::new[u8]();push_word(inout obs,fault_code(e.fault));dump_blob(inout obs,in e.path);obs},
    }
}
const WORD_BYTES: u64 = 8;
const WORD_BITS: u64 = 8;
fn read_word(in raw:ChunkSeq[u8],inout at:u64)->u64 {
    let v=raw.try_read_u64_le(at).unwrap_or(0);at=at+%WORD_BYTES;v
}
fn read_blob(in raw:ChunkSeq[u8],inout at:u64)->ChunkSeq[u8] {
    let n=read_word(in raw,inout at);let mut r#out=ChunkSeq::new[u8]();
    r#out.extend(in raw[at..at+%n]);at=at+%n;r#out
}
fn push_word(inout obs:ChunkSeq[u8],v:u64) {
    for i in 0..WORD_BYTES {obs.push(wrapping_u8(wrapping_shr_u64(v,wrapping_u32(i*%WORD_BITS))));}
}
fn dump_blob(inout obs:ChunkSeq[u8],in xs:ChunkSeq[u8]) {
    push_word(inout obs,xs.len());obs.extend(in xs.as_slice());
}
fn dump_words(inout obs:ChunkSeq[u8],in xs:ChunkSeq[u64]) {
    push_word(inout obs,xs.len());for v in xs {push_word(inout obs,v);}
}
fn dump_option(inout obs:ChunkSeq[u8],v:Option[u64]) {
    match v {Option::Some(x)=>{obs.push(1);push_word(inout obs,x);},Option::None=>{obs.push(0);push_word(inout obs,0);}}
}
fn dump_files(inout obs:ChunkSeq[u8],in files:Files) {
    dump_blob(inout obs,in files.paths);dump_words(inout obs,in files.path_ends);
    dump_blob(inout obs,in files.data);dump_words(inout obs,in files.data_ends);
}
fn same_bytes(in a:ChunkSeq[u8],in b:ChunkSeq[u8])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}
fn observe(in raw:ChunkSeq[u8])->ChunkSeq[u8] {
    let mut at:u64=0;let mut obs=ChunkSeq::new[u8]();
    let path=read_blob(in raw,inout at);let size=read_word(in raw,inout at);
    let mut files=new_files();let n=read_word(in raw,inout at);
    for i in 0..n {
        let p=read_blob(in raw,inout at);let d=read_blob(in raw,inout at);push_file(inout files,in p.as_slice(),in d.as_slice());
    }
    let directory=read_blob(in raw,inout at);let first=read_word(in raw,inout at);let find=read_blob(in raw,inout at);
    let left=read_blob(in raw,inout at);let right=read_blob(in raw,inout at);
    let external=read_word(in raw,inout at)!=0;let ext_tar=read_blob(in raw,inout at);
    push_word(inout obs,name_code(in path.as_slice()));obs.push(if portable_path(in path.as_slice()){1}else{0});
    dump_option(inout obs,prefix_length(in path.as_slice()));
    push_word(inout obs,padding(size));push_word(inout obs,entry_bytes(size));
    let header=header_of(in path.as_slice(),size);dump_blob(inout obs,in header);
    if header.len()==BLOCK_BYTES {
        let found=path_of(in header.as_slice());dump_blob(inout obs,in found);dump_option(inout obs,size_of(in header.as_slice()));
    } else {push_word(inout obs,0);dump_option(inout obs,Option::None);}
    let mut prefixed=ChunkSeq::new[u8]();prefixed.push(17);prefixed.push(23);prefixed.push(99);
    let pushed=push_header(inout prefixed,in path.as_slice(),size);
    obs.push(if pushed {1}else{0});push_word(inout obs,prefixed.len());
    let mut expect=ChunkSeq::new[u8]();expect.push(17);expect.push(23);expect.push(99);expect.extend(in header.as_slice());
    obs.push(if same_bytes(in prefixed,in expect){1}else{0});
    let order1=order(in files,false);let order2=order(in files,true);
    dump_words(inout obs,in order1);dump_words(inout obs,in order2);
    let sorted_files=sorted(in files);dump_files(inout obs,in sorted_files);
    push_word(inout obs,file_count(in files));
    for k in 0..file_count(in files) {
        let p=files.paths[path_start(in files,k)..path_end(in files,k)];
        obs.push(if portable_path(in p){1}else{0});
    }
    obs.push(if clash(in left.as_slice(),in right.as_slice()){1}else{0});
    obs.push(if holds_below(in files,first,in directory.as_slice()){1}else{0});
    dump_option(inout obs,file_named(in files,in find.as_slice()));
    let result=archive_result(in files);dump_blob(inout obs,in result);if external {let result=external_result(in ext_tar);dump_blob(inout obs,in result);}else{push_word(inout obs,0);}
    obs
}

// case 0: single portable relative path and zero size
fn case_0()->bool {
    let raw=bytes_from_hex("0c000000000000007372632f6d61696e2e766573000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0400000000000000010100000000000000000000000000000000000200000000000000020000000000007372632f6d61696e2e76657300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303131343235002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000007372632f6d61696e2e76657301000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 1: one byte size and short file name
fn case_1()->bool {
    let raw=bytes_from_hex("010000000000000061010000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000ff0100000000000000040000000000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303031003030303030303030303030003030373333370020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101010000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 2: padding before exact block boundary
fn case_2()->bool {
    let raw=bytes_from_hex("010000000000000061ff0100000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000010000000000000000040000000000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030373737003030303030303030303030003030373336330020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101ff0100000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 3: exact 512 byte size
fn case_3()->bool {
    let raw=bytes_from_hex("010000000000000061000200000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000000000000000000000040000000000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303031303030003030303030303030303030003030373333370020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101000200000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 4: cross-block size
fn case_4()->bool {
    let raw=bytes_from_hex("010000000000000061010200000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000ff0100000000000000060000000000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303031303031003030303030303030303030003030373334300020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101010200000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 5: largest eleven octal digits
fn case_5()->bool {
    let raw=bytes_from_hex("010000000000000061ffffffff0100000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000010000000000000000020000020000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003737373737373737373737003030303030303030303030003030373435330020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101ffffffff0100000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 6: size truncation to low octal digits
fn case_6()->bool {
    let raw=bytes_from_hex("010000000000000061000000000200000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000000000000000000000020000020000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003030373333360020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 7: u64 max low-size digits and wrapping entry arithmetic
fn case_7()->bool {
    let raw=bytes_from_hex("010000000000000061ffffffffffffffff00000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000010000000000000000020000000000000002000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003737373737373737373737003030303030303030303030003030373435330020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000006101ffffffff0100000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 8: exactly 100-byte name field
fn case_8()->bool {
    let raw=bytes_from_hex("640000000000000061616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161070000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000f90100000000000000040000000000000002000000000000616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161613030303036343400303030303030300030303030303030003030303030303030303037003030303030303030303030003033323135300020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064000000000000006161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616101070000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 9: 101 byte unsplittable path
fn case_9()->bool {
    let raw=bytes_from_hex("65000000000000006161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161616161070000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001000000000000000000f90100000000000000040000000000000000000000000000000000000000000000000000000000000000030000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 10: shortest fitting ustar split at first slash
fn case_10()->bool {
    let raw=bytes_from_hex("650000000000000061622f6363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363393000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("040000000000000001010200000000000000c701000000000000003400000000000000020000000000006363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363000030303030363434003030303030303000303030303030300030303030303033303037310030303030303030303030300030333234363100203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000757374617200303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303030300030303030303030006162000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000650000000000000061622f636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636301393000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 11: choose later separator when early suffix exceeds name
fn case_11()->bool {
    let raw=bytes_from_hex("8500000000000000612f62626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262622f6363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363393000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("040000000000000001013400000000000000c70100000000000000340000000000000002000000000000636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636300000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303330303731003030303030303030303030003034303435340020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000612f6262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008500000000000000612f62626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262626262622f636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636301393000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 12: exact 155-byte prefix and 100-byte name
fn case_12()->bool {
    let raw=bytes_from_hex("000100000000000070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070702f6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6ea08601000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("020000000000000001019b000000000000006001000000000000008a01000000000000020000000000006e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e30303030363434003030303030303000303030303030300030303030303330333234300030303030303030303030300030373635323100203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000757374617200303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303030300030303030303030007070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070000000000000000000000000000100000000000070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070702f6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e01a08601000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 13: 156-byte prefix refuses despite name fit
fn case_13()->bool {
    let raw=bytes_from_hex("01010000000000007070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070702f6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6ea08601000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0200000000000000010000000000000000006001000000000000008a0100000000000000000000000000000000000000000000000000000000000000030000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 14: long path with trailing slash refuses split
fn case_14()->bool {
    let raw=bytes_from_hex("660000000000000070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070702f010000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("040000000000000000000000000000000000ff0100000000000000040000000000000000000000000000000000000000000000000000000000000000030000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 15: empty name rejected by naming policy, raw header allowed
fn case_15()->bool {
    let raw=bytes_from_hex("0000000000000000000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0100000000000000000100000000000000000000000000000000000200000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030363434003030303030303000303030303030300030303030303030303030300030303030303030303030300030303731373500203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000757374617200303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303030300030303030303030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 16: dot segment rejected
fn case_16()->bool {
    let raw=bytes_from_hex("01000000000000002e000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0300000000000000000100000000000000000000000000000000000200000000000000020000000000002e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003030373235330020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002e01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 17: dot dot segment rejected
fn case_17()->bool {
    let raw=bytes_from_hex("02000000000000002e2e000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0300000000000000000100000000000000000000000000000000000200000000000000020000000000002e2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003030373333310020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000002e2e01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 18: empty internal component rejected
fn case_18()->bool {
    let raw=bytes_from_hex("06000000000000007372632f2f78000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0400000000000000000100000000000000000000000000000000000200000000000000020000000000007372632f2f78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003031303233330020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000007372632f2f7801000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 19: leading slash rejected
fn case_19()->bool {
    let raw=bytes_from_hex("05000000000000002f726f6f74000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0400000000000000000100000000000000000000000000000000000200000000000000020000000000002f726f6f7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003031303136300020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000002f726f6f7401000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 20: trailing slash rejected
fn case_20()->bool {
    let raw=bytes_from_hex("04000000000000007372632f000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0400000000000000000100000000000000000000000000000000000200000000000000020000000000007372632f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003030373736340020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000007372632f01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 21: backslash separator rejected
fn case_21()->bool {
    let raw=bytes_from_hex("0300000000000000615c62000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("040000000000000000010000000000000000000000000000000000020000000000000002000000000000615c6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037363334002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000615c6201000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 22: reserved punctuation rejected
fn case_22()->bool {
    let raw=bytes_from_hex("0300000000000000613a62000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("050000000000000000010000000000000000000000000000000000020000000000000002000000000000613a6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037353732002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000613a6201000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 23: Windows CON device name with extension
fn case_23()->bool {
    let raw=bytes_from_hex("0700000000000000436f4e2e747874000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("070000000000000000010000000000000000000000000000000000020000000000000002000000000000436f4e2e747874000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303130343133002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000436f4e2e74787401000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 24: Windows LPT0 stem rejected
fn case_24()->bool {
    let raw=bytes_from_hex("08000000000000006c5074302e62696e000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0700000000000000000100000000000000000000000000000000000200000000000000020000000000006c5074302e62696e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303036343400303030303030300030303030303030003030303030303030303030003030303030303030303030003031303530340020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075737461720030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030003030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000006c5074302e62696e01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 25: Windows COM9 stem rejected
fn case_25()->bool {
    let raw=bytes_from_hex("0400000000000000434f4d39000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("070000000000000000010000000000000000000000000000000000020000000000000002000000000000434f4d39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037363235002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000434f4d3901000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 26: Windows COM without digit permitted
fn case_26()->bool {
    let raw=bytes_from_hex("0300000000000000434f4d000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000000000000000000000020000000000000002000000000000434f4d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037353334002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000434f4d01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 27: trailing space rejected
fn case_27()->bool {
    let raw=bytes_from_hex("02000000000000007820000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("08000000000000000001000000000000000000000000000000000002000000000000000200000000000078200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037343235002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000782001000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 28: trailing period rejected
fn case_28()->bool {
    let raw=bytes_from_hex("0200000000000000782e000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("080000000000000000010000000000000000000000000000000000020000000000000002000000000000782e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037343433002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000782e01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 29: casefolded VCS directory rejected
fn case_29()->bool {
    let raw=bytes_from_hex("0e000000000000007372632f2e4769542f686f6f6b73000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("0400000000000000000100000000000000000000000000000000000200000000000000020000000000007372632f2e4769542f686f6f6b730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303131353731002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000007372632f2e4769542f686f6f6b7301000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 30: non-ASCII Unicode valid name
fn case_30()->bool {
    let raw=bytes_from_hex("0900000000000000c3a9e6bca2f09f9a80000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("000000000000000001010000000000000000000000000000000000020000000000000002000000000000c3a9e6bca2f09f9a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303132333236002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000c3a9e6bca2f09f9a8001000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 31: Latin supplementary control rejected
fn case_31()->bool {
    let raw=bytes_from_hex("0200000000000000c280000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("060000000000000000010000000000000000000000000000000000020000000000000002000000000000c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037363737002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c28001000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

// case 32: DEL control rejected
fn case_32()->bool {
    let raw=bytes_from_hex("0200000000000000617f000000000000000000000000000000000300000000000000737263000000000000000009000000000000004c6f6f6d2e746f6d6c05000000000000007372632f6105000000000000007372632f6200000000000000000000000000000000");
    let expected=bytes_from_hex("060000000000000000010000000000000000000000000000000000020000000000000002000000000000617f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303634340030303030303030003030303030303000303030303030303030303000303030303030303030303000303037353335002030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007573746172003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303000303030303030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000617f01000000000000000001030200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000000000000000000000000");
    let actual=observe(in raw);
    same_bytes(in actual,in expected)
}

```
