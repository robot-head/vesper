//! Wire vocabulary and byte payloads shared by the engine adapters.
use vesper_quarry::device::FileId;

const PATTERN_STRIDE: u64 = 31;
pub const CMD_ABORT: &str = "abort";
pub const CMD_BEGIN: &str = "begin";
pub const CMD_CHECKPOINT: &str = "checkpoint";
pub const CMD_CLOSE: &str = "close";
pub const CMD_COMMIT: &str = "commit";
pub const CMD_COMP: &str = "comp";
pub const CMD_CORRUPT: &str = "corrupt";
pub const CMD_COUNT: &str = "count";
pub const CMD_CRASH: &str = "crash";
pub const CMD_CRASH_AFTER: &str = "crash_after";
pub const CMD_CREATE: &str = "create";
pub const CMD_DECODE: &str = "decode";
pub const CMD_DELETE: &str = "delete";
pub const CMD_END: &str = "end";
pub const CMD_EVICT: &str = "evict";
pub const CMD_FIXS: &str = "fixs";
pub const CMD_FIXX: &str = "fixx";
pub const CMD_FLUSH: &str = "flush";
pub const CMD_FLUSHTO: &str = "flushto";
pub const CMD_GET: &str = "get";
pub const CMD_HEADER: &str = "header";
pub const CMD_INFO: &str = "info";
pub const CMD_INSERT: &str = "insert";
pub const CMD_INSTALL: &str = "install";
pub const CMD_KEEP: &str = "keep";
pub const CMD_LASTWRITE: &str = "lastwrite";
pub const CMD_LEAK: &str = "leak";
pub const CMD_LEN: &str = "len";
pub const CMD_OPEN: &str = "open";
pub const CMD_PAGE: &str = "page";
pub const CMD_PAGEIMAGE: &str = "pageimage";
pub const CMD_PDECODE: &str = "pdecode";
pub const CMD_PININSERT: &str = "pininsert";
pub const CMD_PINSERT: &str = "pinsert";
pub const CMD_PINUPDATE: &str = "pinupdate";
pub const CMD_POOL: &str = "pool";
pub const CMD_PREAD: &str = "pread";
pub const CMD_PUPDATE: &str = "pupdate";
pub const CMD_READ: &str = "read";
pub const CMD_RELEASE: &str = "release";
pub const CMD_REOPEN: &str = "reopen";
pub const CMD_RESERVE: &str = "reserve";
pub const CMD_RESUME: &str = "resume";
pub const CMD_SCAN: &str = "scan";
pub const CMD_SECOND: &str = "second";
pub const CMD_SETLEN: &str = "setlen";
pub const CMD_SUBSET: &str = "subset";
pub const CMD_SYNC: &str = "sync";
pub const CMD_TEAR: &str = "tear";
pub const CMD_TRUNCATE: &str = "truncate";
pub const CMD_UNPINA: &str = "unpina";
pub const CMD_UNPIND: &str = "unpind";
pub const CMD_UNPINS: &str = "unpins";
pub const CMD_UPDATE: &str = "update";
pub const CMD_VIEWS: &str = "views";
pub const CMD_VIEWX: &str = "viewx";
pub const CMD_WRITE: &str = "write";
pub const FILE_DATA: &str = "data";
pub const FILE_WAL: &str = "wal";

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn file_word(file: FileId) -> &'static str {
    match file {
        FileId::Data => FILE_DATA,
        FileId::Wal => FILE_WAL,
    }
}

pub fn pattern(count: u64, seed: u64) -> Vec<u8> {
    (0..count)
        .map(|i| seed.wrapping_add(PATTERN_STRIDE.wrapping_mul(i)) as u8)
        .collect()
}
