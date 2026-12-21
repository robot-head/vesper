use crate::protocol::{
    CMD_LEN, CMD_READ, CMD_REOPEN, CMD_SECOND, CMD_SETLEN, CMD_SYNC, CMD_WRITE, FILE_WAL,
    file_word, hex, pattern,
};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use vesper_quarry::device::{Device, DirectIo, DirectMode, FileId, FsDevice};

const VERB_AT: usize = 0;
const FILE_AT: usize = 1;
const OFFSET_AT: usize = 2;
const LENGTH_AT: usize = 2;
const COUNT_AT: usize = 3;
const SEED_AT: usize = 4;

/// The Rust device and the transcript of the script so far.
struct Run {
    dir: PathBuf,
    device: Option<FsDevice>,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new(dir: &Path) -> Self {
        let device = FsDevice::open(dir).unwrap();
        let mut run = Self {
            dir: dir.to_path_buf(),
            device: Some(device),
            transcript: "0 open ok\n".to_string(),
            steps: 0,
        };
        run.lengths();
        run
    }

    fn device(&mut self) -> &mut FsDevice {
        self.device.as_mut().unwrap()
    }

    fn lengths(&mut self) {
        let data = self.device().len(FileId::Data).unwrap();
        let wal = self.device().len(FileId::Wal).unwrap();
        writeln!(self.transcript, "lengths data={data} wal={wal}").unwrap();
    }

    fn outcome<T, E: std::fmt::Display>(
        &mut self,
        name: &str,
        result: Result<T, E>,
        extra: String,
    ) {
        match result {
            Ok(_) => writeln!(self.transcript, "{name} ok{extra}"),
            Err(e) => writeln!(self.transcript, "{name} err {e}"),
        }
        .unwrap();
    }

    /// Runs one operation of the script language and records it.
    fn step(&mut self, line: &str) {
        self.steps += 1;
        write!(self.transcript, "{} ", self.steps).unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| w[i].parse::<u64>().unwrap();
        let file = || {
            if w.get(FILE_AT) == Some(&FILE_WAL) {
                FileId::Wal
            } else {
                FileId::Data
            }
        };
        match w[VERB_AT] {
            CMD_REOPEN => {
                // The old device is dropped first, which releases the lock.
                self.device = None;
                let mode = match w.get(1).copied() {
                    Some("prefer") => Some(DirectMode::Prefer),
                    Some("require") => Some(DirectMode::Require),
                    Some(_) => Some(DirectMode::Off),
                    None => None,
                };
                let result = FsDevice::open_with(&self.dir, mode.unwrap_or(DirectMode::Off));
                match result {
                    Ok(device) => {
                        let direct = match device.direct_io() {
                            DirectIo::Off => "off",
                            DirectIo::Active => "active",
                            DirectIo::Unavailable(_) => "unavailable",
                        };
                        self.device = Some(device);
                        match mode {
                            Some(_) => writeln!(self.transcript, "reopen ok direct={direct}"),
                            None => writeln!(self.transcript, "reopen ok"),
                        }
                        .unwrap();
                    }
                    Err(e) => {
                        // The OS error text is not compared for direct modes.
                        match mode {
                            Some(_) => {
                                self.device = Some(FsDevice::open(&self.dir).unwrap());
                                self.transcript.push_str("reopen err\n");
                            }
                            None => writeln!(self.transcript, "reopen err {e}").unwrap(),
                        }
                    }
                }
            }
            CMD_SECOND => {
                let result = FsDevice::open(&self.dir);
                self.outcome(CMD_SECOND, result, String::new());
            }
            CMD_LEN => {
                let result = self.device().len(file());
                let shown = result.as_ref().map_or(String::new(), |n| format!(" {n}"));
                self.outcome(CMD_LEN, result, shown);
            }
            CMD_READ => {
                let mut buf = vec![0u8; num(COUNT_AT) as usize];
                let result = self.device().read_at(file(), num(OFFSET_AT), &mut buf);
                self.outcome(CMD_READ, result, format!(" {}", hex(&buf)));
            }
            CMD_WRITE => {
                let data = pattern(num(COUNT_AT), num(SEED_AT));
                let result = self.device().write_at(file(), num(OFFSET_AT), &data);
                self.outcome(CMD_WRITE, result, String::new());
            }
            CMD_SETLEN => {
                let result = self.device().set_len(file(), num(LENGTH_AT));
                self.outcome(CMD_SETLEN, result, String::new());
            }
            CMD_SYNC => {
                let result = self.device().sync(file());
                self.outcome(CMD_SYNC, result, String::new());
            }
            other => panic!("unknown operation {other}"),
        }
        self.lengths();
    }

    fn finish(mut self) -> String {
        for file in [FileId::Data, FileId::Wal] {
            let len = self.device().len(file).unwrap();
            let mut bytes = vec![0u8; len as usize];
            self.device().read_at(file, 0, &mut bytes).unwrap();
            writeln!(
                self.transcript,
                "file {} {len} {}",
                file_word(file),
                hex(&bytes)
            )
            .unwrap();
        }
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
