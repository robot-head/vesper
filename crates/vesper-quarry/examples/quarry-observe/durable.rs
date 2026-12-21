use crate::protocol::{
    file_word, pattern, CMD_ABORT, CMD_BEGIN, CMD_CHECKPOINT, CMD_CLOSE, CMD_COMMIT, CMD_CORRUPT,
    CMD_CRASH, CMD_CRASH_AFTER, CMD_DELETE, CMD_GET, CMD_INSERT, CMD_KEEP, CMD_LEAK, CMD_OPEN,
    CMD_SCAN, CMD_SUBSET, CMD_TEAR, CMD_UPDATE, FILE_DATA,
};
use std::cell::RefCell;
use std::fmt::Write as _;
use std::rc::Rc;
use vesper_quarry::device::{CrashChoice, Device, DeviceError, FileId, SimDevice};
use vesper_quarry::durable::{Db, DbLimits, RecordId, Txn};

const FNV_OFFSET: u64 = 14_695_981_039_346_656_037;
const FNV_PRIME: u64 = 1_099_511_628_211;

/// The simulated device, shared so the script can crash and corrupt it while
/// a store is open or after a failed open.
#[derive(Clone, Default)]
struct Shared(Rc<RefCell<SimDevice>>);

impl Device for Shared {
    fn len(&mut self, file: FileId) -> Result<u64, DeviceError> {
        self.0.borrow_mut().len(file)
    }
    fn read_at(&mut self, file: FileId, offset: u64, buf: &mut [u8]) -> Result<(), DeviceError> {
        self.0.borrow_mut().read_at(file, offset, buf)
    }
    fn write_at(&mut self, file: FileId, offset: u64, data: &[u8]) -> Result<(), DeviceError> {
        self.0.borrow_mut().write_at(file, offset, data)
    }
    fn set_len(&mut self, file: FileId, len: u64) -> Result<(), DeviceError> {
        self.0.borrow_mut().set_len(file, len)
    }
    fn sync(&mut self, file: FileId) -> Result<(), DeviceError> {
        self.0.borrow_mut().sync(file)
    }
}

fn fold_byte(hash: u64, byte: u8) -> u64 {
    (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME)
}

/// FNV-1a over `bytes`.
fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(FNV_OFFSET, |h, &b| fold_byte(h, b))
}

/// FNV-1a over the eight little-endian bytes of `value`.
fn fold_word(hash: u64, value: u64) -> u64 {
    value
        .to_le_bytes()
        .iter()
        .fold(hash, |h, &b| fold_byte(h, b))
}

fn list(values: &[u64]) -> String {
    if values.is_empty() {
        return "-".to_string();
    }
    values
        .iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

/// The Rust store, its device and the transcript of the script so far.
struct Run {
    device: Shared,
    db: Option<Db<Shared>>,
    txns: Vec<Txn>,
    /// Records the script inserted, in order.
    ids: Vec<(u64, u64)>,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new() -> Self {
        let mut run = Self {
            device: Shared::default(),
            db: None,
            txns: Vec::new(),
            ids: Vec::new(),
            transcript: "0 new ok\n".to_string(),
            steps: 0,
        };
        run.state();
        run
    }

    fn length(&self, file: FileId) -> String {
        self.device
            .0
            .borrow_mut()
            .len(file)
            .map_or_else(|_| "?".to_string(), |n| n.to_string())
    }

    fn state(&mut self) {
        let mut line = "state".to_string();
        if let Some(db) = &self.db {
            let s = db.stats();
            write!(
                line,
                " pages={} resident={} pinned={} wal_bytes={} wal_reserved={} next_lsn={} \
                 durable_lsn={} evictions={} page_writes={} active={} poisoned={} leaked={}",
                s.pages,
                s.resident,
                s.pinned,
                s.wal_bytes,
                s.wal_reserved,
                s.next_lsn,
                s.durable_lsn,
                s.evictions,
                s.page_writes,
                s.active_txns,
                db.poisoned(),
                db.leaked_txns(),
            )
            .unwrap();
        } else {
            line.push_str(" closed");
        }
        let (stats, crashed, data, wal) = {
            let device = self.device.0.borrow();
            (
                device.stats(),
                device.crashed(),
                device.pending(FileId::Data),
                device.pending(FileId::Wal),
            )
        };
        write!(
            line,
            " data={} wal={} ops={} writes={} syncs={} crashed={crashed} pend_data={data} pend_wal={wal}",
            self.length(FileId::Data),
            self.length(FileId::Wal),
            stats.ops,
            stats.writes,
            stats.syncs,
        )
        .unwrap();
        self.transcript.push_str(&line);
        self.transcript.push('\n');
    }

    fn put(&mut self, text: &str) {
        self.transcript.push_str(text);
    }

    fn failure(&mut self, e: &vesper_quarry::durable::DbError) {
        writeln!(self.transcript, " err {e}").unwrap();
    }

    fn step(&mut self, line: &str) {
        self.steps += 1;
        write!(self.transcript, "{} ", self.steps).unwrap();
        let words: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| words[i].parse::<u64>().unwrap();
        match words[0] {
            CMD_OPEN => self.open(&words),
            CMD_CRASH_AFTER => {
                self.device.0.borrow_mut().crash_after(num(1));
                self.put("crash_after ok\n");
            }
            CMD_CRASH | CMD_TEAR => {
                self.db = None;
                self.txns.clear();
                let medium = if words[0] == CMD_TEAR {
                    let file = if words[1] == FILE_DATA {
                        FileId::Data
                    } else {
                        FileId::Wal
                    };
                    self.put("tear ok\n");
                    self.device.0.borrow().crash_tearing(file, num(2) as usize)
                } else {
                    let choice = match words[1] {
                        CMD_KEEP => CrashChoice::KeepUnsynced,
                        CMD_SUBSET => CrashChoice::Subset { seed: num(2) },
                        _ => CrashChoice::LoseUnsynced,
                    };
                    self.put("crash ok\n");
                    self.device.0.borrow().crash(choice)
                };
                *self.device.0.borrow_mut() = medium;
            }
            CMD_CORRUPT => {
                self.put(CMD_CORRUPT);
                if self.db.is_some() {
                    self.put(" busy\n");
                } else {
                    let file = if words[1] == FILE_DATA {
                        FileId::Data
                    } else {
                        FileId::Wal
                    };
                    self.device
                        .0
                        .borrow_mut()
                        .corrupt(file, num(2), num(3) as u8);
                    self.put(" ok\n");
                }
            }
            _ if self.db.is_none() => self.put("closed\n"),
            CMD_BEGIN => {
                self.put(CMD_BEGIN);
                let result = self.db.as_mut().unwrap().begin();
                match result {
                    Ok(txn) => {
                        writeln!(self.transcript, " ok t={} id={}", self.txns.len(), txn.id())
                            .unwrap();
                        self.txns.push(txn);
                    }
                    Err(e) => self.failure(&e),
                }
            }
            CMD_INSERT => {
                self.put(CMD_INSERT);
                let t = num(1) as usize;
                let value = pattern(num(2), num(3));
                let result = self.db.as_mut().unwrap().insert(&mut self.txns[t], &value);
                match result {
                    Ok(id) => {
                        writeln!(self.transcript, " ok page={} slot={}", id.page, id.slot).unwrap();
                        self.ids.push((id.page, u64::from(id.slot)));
                    }
                    Err(e) => self.failure(&e),
                }
            }
            CMD_UPDATE => {
                self.put(CMD_UPDATE);
                let id = RecordId {
                    page: num(2),
                    slot: num(3) as u16,
                };
                let value = pattern(num(4), num(5));
                let result =
                    self.db
                        .as_mut()
                        .unwrap()
                        .update(&mut self.txns[num(1) as usize], id, &value);
                self.done(result);
            }
            CMD_DELETE => {
                self.put(CMD_DELETE);
                let id = RecordId {
                    page: num(2),
                    slot: num(3) as u16,
                };
                let result = self
                    .db
                    .as_mut()
                    .unwrap()
                    .delete(&mut self.txns[num(1) as usize], id);
                self.done(result);
            }
            CMD_GET => {
                self.put(CMD_GET);
                let id = RecordId {
                    page: num(2),
                    slot: num(3) as u16,
                };
                let result = if words[1] == "n" {
                    self.db.as_mut().unwrap().get(None, id)
                } else {
                    self.db
                        .as_mut()
                        .unwrap()
                        .get(Some(&self.txns[num(1) as usize]), id)
                };
                match result {
                    Ok(Some(bytes)) => writeln!(
                        self.transcript,
                        " ok len={} hash={}",
                        bytes.len(),
                        fingerprint(&bytes)
                    )
                    .unwrap(),
                    Ok(None) => self.put(" ok none\n"),
                    Err(e) => self.failure(&e),
                }
            }
            CMD_SCAN => {
                self.put(CMD_SCAN);
                match self.db.as_mut().unwrap().scan() {
                    Ok(rows) => {
                        let mut hash = FNV_OFFSET;
                        for (id, value) in &rows {
                            hash = fold_word(hash, id.page);
                            hash = fold_word(hash, u64::from(id.slot));
                            hash = fold_word(hash, value.len() as u64);
                            hash = value.iter().fold(hash, |h, &b| fold_byte(h, b));
                        }
                        writeln!(self.transcript, " ok rows={} hash={hash}", rows.len()).unwrap();
                    }
                    Err(e) => self.failure(&e),
                }
            }
            CMD_CHECKPOINT => {
                self.put(CMD_CHECKPOINT);
                let result = self.db.as_mut().unwrap().checkpoint();
                self.done(result);
            }
            CMD_CLOSE => {
                self.put(CMD_CLOSE);
                let db = self.db.take().unwrap();
                self.txns.clear();
                match db.close() {
                    Ok(_) => self.put(" ok\n"),
                    Err(e) => self.failure(&e),
                }
            }
            CMD_COMMIT => {
                self.put(CMD_COMMIT);
                let txn = self.txns.remove(num(1) as usize);
                match self.db.as_mut().unwrap().commit(txn) {
                    Ok(lsn) => writeln!(self.transcript, " ok lsn={lsn}").unwrap(),
                    Err(e) => self.failure(&e),
                }
            }
            CMD_ABORT => {
                self.put(CMD_ABORT);
                let txn = self.txns.remove(num(1) as usize);
                let result = self.db.as_mut().unwrap().abort(txn);
                self.done(result);
            }
            CMD_LEAK => {
                self.put(CMD_LEAK);
                drop(self.txns.remove(num(1) as usize));
                self.put(" ok\n");
            }
            other => panic!("unknown operation {other}"),
        }
        self.state();
    }

    fn done(&mut self, result: Result<(), vesper_quarry::durable::DbError>) {
        match result {
            Ok(()) => self.put(" ok\n"),
            Err(e) => self.failure(&e),
        }
    }

    fn open(&mut self, words: &[&str]) {
        self.put(CMD_OPEN);
        if self.db.is_some() {
            self.put(" busy\n");
            return;
        }
        let num = |i: usize| words[i].parse::<u64>().unwrap();
        let limits = DbLimits {
            pool_frames: num(1) as usize,
            max_pages: num(2),
            max_wal_bytes: num(3),
            max_active_txns: num(4) as usize,
        };
        match Db::open(self.device.clone(), limits) {
            Ok((db, report)) => {
                writeln!(
                    self.transcript,
                    " ok created={} base={} records={} tail={} images={} redone={} skipped={} \
                     committed={} rolled={} compensations={}",
                    report.created,
                    report.base_lsn,
                    report.records,
                    report
                        .tail
                        .map_or_else(|| "none".to_string(), |t| format!("{t:?}")),
                    report.images_restored,
                    report.redone,
                    report.skipped,
                    list(&report.committed),
                    list(&report.rolled_back),
                    report.compensations,
                )
                .unwrap();
                self.db = Some(db);
            }
            Err(e) => self.failure(&e),
        }
    }

    fn finish(mut self) -> String {
        self.db = None;
        self.txns.clear();
        for file in [FileId::Data, FileId::Wal] {
            let mut device = self.device.clone();
            match device.len(file) {
                Ok(len) => {
                    let mut bytes = vec![0u8; len as usize];
                    match device.read_at(file, 0, &mut bytes) {
                        Ok(()) => writeln!(
                            self.transcript,
                            "file {} {len} {}",
                            file_word(file),
                            fingerprint(&bytes)
                        ),
                        Err(e) => writeln!(self.transcript, "file {} {e}", file_word(file)),
                    }
                }
                Err(e) => writeln!(self.transcript, "file {} {e}", file_word(file)),
            }
            .unwrap();
        }
        self.transcript
    }
}

// One fixed-width state response lets the caller select its next
// operation from the live database state. The full transcript follows EOF.
pub fn observe() {
    use std::io::{self, BufRead, Write};
    let mut run = Run::new();
    let mut output = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        run.step(&line.unwrap());
        let (page, slot) = run.ids.last().copied().unwrap_or_default();
        for value in [
            u64::from(run.db.is_some()),
            run.txns.len() as u64,
            run.ids.len() as u64,
            page,
            slot,
        ] {
            output.write_all(&value.to_le_bytes()).unwrap();
        }
        output.flush().unwrap();
    }
    output.write_all(run.finish().as_bytes()).unwrap();
}
