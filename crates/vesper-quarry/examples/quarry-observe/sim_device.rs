use crate::protocol::{
    CMD_CORRUPT, CMD_CRASH, CMD_CRASH_AFTER, CMD_KEEP, CMD_LASTWRITE, CMD_LEN, CMD_READ,
    CMD_SETLEN, CMD_SUBSET, CMD_SYNC, CMD_TEAR, CMD_WRITE, FILE_WAL, file_word, hex, pattern,
};
use std::fmt::Write as _;
use vesper_quarry::device::{CrashChoice, Device, FileId, SimDevice};

/// The Rust device and the transcript of the script so far.
struct Run {
    device: SimDevice,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new() -> Self {
        let mut run = Self {
            device: SimDevice::new(),
            transcript: "0 new ok\n".to_string(),
            steps: 0,
        };
        run.state();
        run
    }

    fn state(&mut self) {
        let length = |device: &mut SimDevice, file| {
            device
                .len(file)
                .map_or_else(|_| "?".to_string(), |n| n.to_string())
        };
        let data = length(&mut self.device, FileId::Data);
        let wal = length(&mut self.device, FileId::Wal);
        let stats = self.device.stats();
        writeln!(
            self.transcript,
            "lengths data={data} wal={wal} ops={} writes={} syncs={} crashed={} pending={} {}",
            stats.ops,
            stats.writes,
            stats.syncs,
            self.device.crashed(),
            self.device.pending(FileId::Data),
            self.device.pending(FileId::Wal),
        )
        .unwrap();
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
            if w.get(1) == Some(&FILE_WAL) {
                FileId::Wal
            } else {
                FileId::Data
            }
        };
        match w[0] {
            CMD_CRASH_AFTER => {
                self.device.crash_after(num(1));
                self.transcript.push_str("crash_after ok\n");
            }
            CMD_CRASH => {
                let choice = match w[1] {
                    CMD_KEEP => CrashChoice::KeepUnsynced,
                    CMD_SUBSET => CrashChoice::Subset { seed: num(2) },
                    _ => CrashChoice::LoseUnsynced,
                };
                self.device = self.device.crash(choice);
                self.transcript.push_str("crash ok\n");
            }
            CMD_TEAR => {
                self.device = self.device.crash_tearing(file(), num(2) as usize);
                self.transcript.push_str("tear ok\n");
            }
            CMD_CORRUPT => {
                self.device.corrupt(file(), num(2), num(3) as u8);
                self.transcript.push_str("corrupt ok\n");
            }
            CMD_LASTWRITE => {
                match self.device.last_pending_write(file()) {
                    Some((offset, bytes)) => {
                        writeln!(self.transcript, "lastwrite some {offset} {}", hex(bytes))
                    }
                    None => writeln!(self.transcript, "lastwrite none"),
                }
                .unwrap();
            }
            CMD_LEN => {
                let result = self.device.len(file());
                let shown = result.as_ref().map_or(String::new(), |n| format!(" {n}"));
                self.outcome(CMD_LEN, result, shown);
            }
            CMD_READ => {
                let mut buf = vec![0u8; num(3) as usize];
                let result = self.device.read_at(file(), num(2), &mut buf);
                self.outcome(CMD_READ, result, format!(" {}", hex(&buf)));
            }
            CMD_WRITE => {
                let data = pattern(num(3), num(4));
                let result = self.device.write_at(file(), num(2), &data);
                self.outcome(CMD_WRITE, result, String::new());
            }
            CMD_SETLEN => {
                let result = self.device.set_len(file(), num(2));
                self.outcome(CMD_SETLEN, result, String::new());
            }
            CMD_SYNC => {
                let result = self.device.sync(file());
                self.outcome(CMD_SYNC, result, String::new());
            }
            other => panic!("unknown operation {other}"),
        }
        self.state();
    }

    fn finish(mut self) -> String {
        for file in [FileId::Data, FileId::Wal] {
            match self.device.len(file) {
                Ok(len) => {
                    let mut bytes = vec![0u8; len as usize];
                    self.device.read_at(file, 0, &mut bytes).unwrap();
                    writeln!(
                        self.transcript,
                        "file {} {len} {}",
                        file_word(file),
                        hex(&bytes)
                    )
                }
                Err(e) => writeln!(self.transcript, "file {} {e}", file_word(file)),
            }
            .unwrap();
        }
        self.transcript
    }
}

pub fn observe(input: &str) {
    let mut run = Run::new();
    for line in input.lines() {
        run.step(line);
    }
    print!("{}", run.finish());
}
