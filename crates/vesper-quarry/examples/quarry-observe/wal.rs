use crate::protocol::{
    hex, pattern, CMD_COMMIT, CMD_COMP, CMD_CREATE, CMD_DECODE, CMD_END, CMD_FLUSH, CMD_FLUSHTO,
    CMD_HEADER, CMD_INSERT, CMD_PAGEIMAGE, CMD_RELEASE, CMD_RESERVE, CMD_RESUME, CMD_SCAN,
    CMD_SETLEN, CMD_TRUNCATE, CMD_UPDATE, CMD_WRITE,
};
use std::fmt::Write as _;
use std::path::Path;
use vesper_quarry::device::{Device, FileId, FsDevice};
use vesper_quarry::page::crc32c;
use vesper_quarry::wal::{scan, LogRecord, Scan, TailDefect, Wal};

const HEADER_SLOT: u64 = 32;
const HEADER_MAGIC: &[u8; 8] = b"QRYWAL01";
const HEADER_MAGIC_LEN: usize = HEADER_MAGIC.len();
const HEADER_SEQ_AT: usize = HEADER_MAGIC_LEN;
const HEADER_BASE_AT: usize = HEADER_SEQ_AT + WORD_BYTES;
const HEADER_CRC_AT: usize = HEADER_BASE_AT + WORD_BYTES;
const WORD_BYTES: usize = 8;
const CRC_BYTES: usize = 4;

/// A valid header slot.
fn header(seq: u64, base: u64) -> Vec<u8> {
    let mut h = vec![0u8; HEADER_SLOT as usize];
    h[..HEADER_MAGIC_LEN].copy_from_slice(HEADER_MAGIC);
    h[HEADER_SEQ_AT..HEADER_BASE_AT].copy_from_slice(&seq.to_le_bytes());
    h[HEADER_BASE_AT..HEADER_CRC_AT].copy_from_slice(&base.to_le_bytes());
    let crc = crc32c(&h[..HEADER_CRC_AT]);
    h[HEADER_CRC_AT..HEADER_CRC_AT + CRC_BYTES].copy_from_slice(&crc.to_le_bytes());
    h
}

fn kind_name(record: &LogRecord) -> &'static str {
    match record {
        LogRecord::PageImage { .. } => "PageImage",
        LogRecord::Insert { .. } => "Insert",
        LogRecord::Update { .. } => "Update",
        LogRecord::Compensation { .. } => "Compensation",
        LogRecord::Commit { .. } => "Commit",
        LogRecord::End { .. } => "End",
    }
}

/// `Kind txn=.. prev=.. page=.. slot=.. undo=.. first=.. second=..`.
fn record_text(record: &LogRecord) -> String {
    let (txn, prev, page, slot, undo, first, second): (u64, u64, u64, u64, u64, &[u8], &[u8]) =
        match record {
            LogRecord::PageImage { page, bytes } => (0, 0, *page, 0, 0, bytes, &[]),
            LogRecord::Insert {
                txn,
                prev,
                page,
                slot,
                after,
            } => (*txn, *prev, *page, u64::from(*slot), 0, after, &[]),
            LogRecord::Update {
                txn,
                prev,
                page,
                slot,
                before,
                after,
            } => (*txn, *prev, *page, u64::from(*slot), 0, before, after),
            LogRecord::Compensation {
                txn,
                prev,
                page,
                slot,
                image,
                undo_next,
            } => (*txn, *prev, *page, u64::from(*slot), *undo_next, image, &[]),
            LogRecord::Commit { txn, prev } | LogRecord::End { txn, prev } => {
                (*txn, *prev, 0, 0, 0, &[], &[])
            }
        };
    format!(
        "{} txn={txn} prev={prev} page={page} slot={slot} undo={undo} first={} second={}",
        kind_name(record),
        hex(first),
        hex(second)
    )
}

fn tail_name(defect: TailDefect) -> &'static str {
    match defect {
        TailDefect::TornHeader => "TornHeader",
        TailDefect::TornPayload => "TornPayload",
        TailDefect::Oversize => "Oversize",
        TailDefect::BadChecksum => "BadChecksum",
        TailDefect::OutOfSequence => "OutOfSequence",
    }
}

/// The Rust log and the transcript of the script so far.
struct Run {
    device: FsDevice,
    wal: Option<Wal>,
    last: Option<Scan>,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new(dir: &Path) -> Self {
        let device = FsDevice::open(dir).unwrap();
        let mut run = Self {
            device,
            wal: None,
            last: None,
            transcript: "0 open ok\n".to_string(),
            steps: 0,
        };
        run.length();
        run
    }

    fn length(&mut self) {
        let wal = self.device.len(FileId::Wal).unwrap();
        writeln!(self.transcript, "wal_len={wal}").unwrap();
    }

    fn state(&mut self) {
        match &self.wal {
            Some(w) => writeln!(
                self.transcript,
                "state next={} base={} durable={} used={} reserved={}",
                w.next_lsn(),
                w.base_lsn(),
                w.durable_lsn(),
                w.used(),
                w.reserved()
            ),
            None => writeln!(self.transcript, "state none"),
        }
        .unwrap();
    }

    fn outcome<T, E: std::fmt::Display>(&mut self, result: Result<T, E>, extra: String) {
        match result {
            Ok(_) => writeln!(self.transcript, " ok{extra}"),
            Err(e) => writeln!(self.transcript, " err {e}"),
        }
        .unwrap();
    }

    fn scan_text(&mut self, found: Option<&Scan>) {
        let Some(s) = found else {
            self.transcript.push_str(" ok none\n");
            return;
        };
        writeln!(
            self.transcript,
            " ok seq={} base={} records={} valid_end={} file_len={} tail={}",
            s.seq,
            s.base_lsn,
            s.records.len(),
            s.valid_end,
            s.file_len,
            s.tail.map_or("none", tail_name)
        )
        .unwrap();
        for (lsn, record) in &s.records {
            writeln!(self.transcript, "rec {lsn} {}", record_text(record)).unwrap();
        }
    }

    /// Runs one operation of the script language and records it.
    fn step(&mut self, line: &str) {
        self.steps += 1;
        write!(self.transcript, "{} ", self.steps).unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| w[i].parse::<u64>().unwrap();
        let name = w[0];
        match name {
            CMD_CREATE => {
                write!(self.transcript, "{CMD_CREATE}").unwrap();
                let result = Wal::create(&mut self.device, num(1));
                match result {
                    Ok(wal) => {
                        self.wal = Some(wal);
                        self.transcript.push_str(" ok\n");
                    }
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
            CMD_SCAN => {
                write!(self.transcript, "{CMD_SCAN}").unwrap();
                match scan(&mut self.device, num(1)) {
                    Ok(found) => {
                        self.scan_text(found.as_ref());
                        self.last = found;
                    }
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
            CMD_RESUME => {
                write!(self.transcript, "{CMD_RESUME}").unwrap();
                match &self.last {
                    Some(s) => {
                        self.wal = Some(Wal::resume(s, num(1)));
                        self.transcript.push_str(" ok\n");
                    }
                    None => self.transcript.push_str(" err no scan\n"),
                }
            }
            CMD_DECODE => {
                write!(self.transcript, "{CMD_DECODE}").unwrap();
                let payload: Vec<u8> = (0..w.get(1).map_or(0, |h| h.len()) / 2)
                    .map(|i| u8::from_str_radix(&w[1][2 * i..2 * i + 2], 16).unwrap())
                    .collect();
                match LogRecord::decode(&payload) {
                    Ok(r) => writeln!(self.transcript, " ok {}", record_text(&r)).unwrap(),
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
            CMD_HEADER => {
                write!(self.transcript, "{CMD_HEADER}").unwrap();
                let result = self.device.write_at(
                    FileId::Wal,
                    num(1) * HEADER_SLOT,
                    &header(num(2), num(3)),
                );
                self.outcome(result, String::new());
            }
            CMD_WRITE => {
                write!(self.transcript, "{CMD_WRITE}").unwrap();
                let result = self
                    .device
                    .write_at(FileId::Wal, num(1), &pattern(num(2), num(3)));
                self.outcome(result, String::new());
            }
            CMD_SETLEN => {
                write!(self.transcript, "{CMD_SETLEN}").unwrap();
                let result = self.device.set_len(FileId::Wal, num(1));
                self.outcome(result, String::new());
            }
            _ => self.log_step(name, &w),
        }
        self.state();
        self.length();
    }

    /// The operations that need a log.
    fn log_step(&mut self, name: &str, w: &[&str]) {
        let num = |i: usize| w[i].parse::<u64>().unwrap();
        write!(self.transcript, "{name}").unwrap();
        let Some(wal) = self.wal.as_mut() else {
            self.transcript.push_str(" err no log\n");
            return;
        };
        let record = match name {
            CMD_PAGEIMAGE => Some(LogRecord::PageImage {
                page: num(1),
                bytes: pattern(num(3), num(2)),
            }),
            CMD_INSERT => Some(LogRecord::Insert {
                txn: num(1),
                prev: num(2),
                page: num(3),
                slot: num(4) as u16,
                after: pattern(num(6), num(5)),
            }),
            CMD_UPDATE => Some(LogRecord::Update {
                txn: num(1),
                prev: num(2),
                page: num(3),
                slot: num(4) as u16,
                before: pattern(num(6), num(5)),
                after: pattern(num(8), num(7)),
            }),
            CMD_COMP => Some(LogRecord::Compensation {
                txn: num(1),
                prev: num(2),
                page: num(3),
                slot: num(4) as u16,
                image: pattern(num(6), num(5)),
                undo_next: num(7),
            }),
            CMD_COMMIT => Some(LogRecord::Commit {
                txn: num(1),
                prev: num(2),
            }),
            CMD_END => Some(LogRecord::End {
                txn: num(1),
                prev: num(2),
            }),
            _ => None,
        };
        if let Some(record) = record {
            match wal.append(&record) {
                Ok(lsn) => writeln!(self.transcript, " ok {lsn}").unwrap(),
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            }
            return;
        }
        let result = match name {
            CMD_RESERVE => wal.reserve(num(1), num(2)),
            CMD_RELEASE => {
                wal.release(num(1));
                Ok(())
            }
            CMD_FLUSH => wal.flush(&mut self.device),
            CMD_FLUSHTO => wal.flush_to(&mut self.device, num(1)),
            CMD_TRUNCATE => wal.truncate(&mut self.device),
            other => panic!("unknown operation {other}"),
        };
        self.outcome(result, String::new());
    }

    fn finish(mut self) -> String {
        let len = self.device.len(FileId::Wal).unwrap();
        let mut bytes = vec![0u8; len as usize];
        self.device.read_at(FileId::Wal, 0, &mut bytes).unwrap();
        writeln!(self.transcript, "file wal {len} {}", hex(&bytes)).unwrap();
        self.transcript
    }
}

pub fn observe(input: &str) {
    let mut run = Run::new(Path::new(crate::STORE));
    for line in input.lines() {
        run.step(line);
    }
    print!("{}", run.finish());
}
