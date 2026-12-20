//! The Vesper device (`@vesper/quarry-device`) against `FsDevice`.
//!
//! A script of device operations (the language of
//! `packages/vesper-quarry-device-probe`) is run on the Rust device while it
//! is built, then the Vesper probe runs the finished script in a new nested
//! directory. The transcript (the result of each operation, the lengths of
//! both files after it, and the bytes of both files at the end) must be equal.
//! The script includes reads past the end, writes beyond the end, truncation,
//! reopenings and a second open of the locked directory.
//!
//! The compiler is `VESPER_COMPILER`, else `vesper` on `PATH`. Without one
//! the test says so and passes, unless it runs under Bazel (`TEST_SRCDIR` is
//! set).
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use vesper_quarry::device::{Device, FileId, FsDevice};

const COMPILER_ENV: &str = "VESPER_COMPILER";
const PROBE: &str = "packages/vesper-quarry-device-probe";
const SCRIPTS: u64 = 60;
const STEPS: u64 = 50;
const SEED_STRIDE: u64 = 7919;
const PATTERN_STRIDE: u64 = 31;
const FILE_DATA: &str = "data";
const FILE_WAL: &str = "wal";
const CMD_REOPEN: &str = "reopen";
const CMD_SECOND: &str = "second";
const CMD_LEN: &str = "len";
const CMD_READ: &str = "read";
const CMD_WRITE: &str = "write";
const CMD_SETLEN: &str = "setlen";
const CMD_SYNC: &str = "sync";
const VERB_AT: usize = 0;
const FILE_AT: usize = 1;
const OFFSET_AT: usize = 2;
const LENGTH_AT: usize = 2;
const COUNT_AT: usize = 3;
const SEED_AT: usize = 4;
const MAX_OFFSET: u64 = 300;
const MAX_COUNT: u64 = 200;
const MAX_LENGTH: u64 = 500;
const WRITE_FIRST: u64 = 0;
const WRITE_LAST: u64 = 3;
const READ_FIRST: u64 = WRITE_LAST + 1;
const READ_LAST: u64 = 6;
const LEN_AT_CHOICE: u64 = READ_LAST + 1;
const SETLEN_AT_CHOICE: u64 = LEN_AT_CHOICE + 1;
const SYNC_AT_CHOICE: u64 = SETLEN_AT_CHOICE + 1;
const REOPEN_AT_CHOICE: u64 = SYNC_AT_CHOICE + 1;
const CHOICES: u64 = REOPEN_AT_CHOICE + 2;

const SPLITMIX_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
const SPLITMIX_SHIFT_1: u32 = 30;
const SPLITMIX_MUL_1: u64 = 0xBF58_476D_1CE4_E5B9;
const SPLITMIX_SHIFT_2: u32 = 27;
const SPLITMIX_MUL_2: u64 = 0x94D0_49BB_1331_11EB;
const SPLITMIX_SHIFT_3: u32 = 31;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(SPLITMIX_GAMMA);
        let mut z = self.0;
        z = (z ^ (z >> SPLITMIX_SHIFT_1)).wrapping_mul(SPLITMIX_MUL_1);
        z = (z ^ (z >> SPLITMIX_SHIFT_2)).wrapping_mul(SPLITMIX_MUL_2);
        z ^ (z >> SPLITMIX_SHIFT_3)
    }
    /// Uniform in `lo..=hi`.
    fn range(&mut self, lo: u64, hi: u64) -> u64 {
        lo + self.next() % (hi - lo + 1)
    }
}

fn compiler() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os(COMPILER_ENV).filter(|path| !path.is_empty()) {
        return Ok(PathBuf::from(path));
    }
    let name = format!("vesper{}", std::env::consts::EXE_SUFFIX);
    std::env::var_os("PATH")
        .and_then(|path| {
            std::env::split_paths(&path)
                .map(|dir| dir.join(&name))
                .find(|candidate| candidate.is_file())
        })
        .ok_or_else(|| format!("no `vesper` on PATH and {COMPILER_ENV} is unset"))
}

fn package() -> PathBuf {
    for base in [
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
        PathBuf::from("."),
    ] {
        let dir = base.join(PROBE);
        if dir.is_dir() {
            return std::fs::canonicalize(dir).unwrap();
        }
    }
    panic!("no {PROBE} beside the test")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn file_word(file: FileId) -> &'static str {
    match file {
        FileId::Data => FILE_DATA,
        FileId::Wal => FILE_WAL,
    }
}

/// The Rust device and the transcript of the script so far.
struct Run {
    dir: PathBuf,
    device: Option<FsDevice>,
    script: String,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new(dir: &Path) -> Self {
        let device = FsDevice::open(dir).unwrap();
        let mut run = Self {
            dir: dir.to_path_buf(),
            device: Some(device),
            script: String::new(),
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
    fn step(&mut self, line: String) {
        self.steps += 1;
        self.script.push_str(&line);
        self.script.push('\n');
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
                let result = FsDevice::open(&self.dir);
                match result {
                    Ok(device) => {
                        self.device = Some(device);
                        self.transcript.push_str("reopen ok\n");
                    }
                    Err(e) => writeln!(self.transcript, "reopen err {e}").unwrap(),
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
                let data: Vec<u8> = (0..num(COUNT_AT))
                    .map(|i| (num(SEED_AT) + PATTERN_STRIDE * i) as u8)
                    .collect();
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

    fn finish(mut self) -> (String, String) {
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
        (self.script, self.transcript)
    }
}

fn choose(rng: &mut Rng) -> String {
    let file = if rng.range(0, 1) == 0 {
        FILE_DATA
    } else {
        FILE_WAL
    };
    match rng.range(0, CHOICES - 1) {
        WRITE_FIRST..=WRITE_LAST => format!(
            "write {file} {} {} {}",
            rng.range(0, MAX_OFFSET),
            rng.range(0, MAX_COUNT),
            rng.range(0, 255)
        ),
        READ_FIRST..=READ_LAST => format!(
            "read {file} {} {}",
            rng.range(0, MAX_OFFSET),
            rng.range(0, MAX_COUNT)
        ),
        LEN_AT_CHOICE => format!("{CMD_LEN} {file}"),
        SETLEN_AT_CHOICE => format!("{CMD_SETLEN} {file} {}", rng.range(0, MAX_LENGTH)),
        SYNC_AT_CHOICE => format!("{CMD_SYNC} {file}"),
        REOPEN_AT_CHOICE => CMD_REOPEN.to_string(),
        _ => CMD_SECOND.to_string(),
    }
}

fn generate(seed: u64, dir: &Path) -> (String, String) {
    let mut rng = Rng(seed);
    let mut run = Run::new(dir);
    for _ in 0..STEPS {
        let line = choose(&mut rng);
        run.step(line);
    }
    run.finish()
}

#[test]
fn vesper_device_matches_the_rust_device_on_scripts() {
    // The probe's system bindings are the Linux ones.
    if !cfg!(target_os = "linux") {
        eprintln!("skipped: the probe binds Linux system calls");
        return;
    }
    let compiler = match compiler() {
        Ok(path) => path,
        Err(why) => {
            assert!(
                std::env::var_os("TEST_SRCDIR").is_none(),
                "no shipped compiler under Bazel: {why}"
            );
            eprintln!("skipped: {why}");
            return;
        }
    };
    let base = std::env::var_os("TEST_TMPDIR")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir)
        .join(format!("quarry-vesper-device-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let probe = base.join(format!(
        "vesper-quarry-device-probe{}",
        std::env::consts::EXE_SUFFIX
    ));
    let built = Command::new(compiler)
        .arg("build")
        .arg(package())
        .arg("-o")
        .arg(&probe)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "vesper build {PROBE}: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    for n in 0..SCRIPTS {
        let seed = n * SEED_STRIDE + 1;
        let rust_dir = base.join("rust").join("outer").join("store");
        let vesper_dir = base.join("vesper").join("outer").join("store");
        let _ = std::fs::remove_dir_all(base.join("rust"));
        let _ = std::fs::remove_dir_all(base.join("vesper"));
        let (script, expected) = generate(seed, &rust_dir);
        let path = base.join("script.txt");
        std::fs::write(&path, &script).unwrap();
        let output = Command::new(&probe)
            .arg(&vesper_dir)
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "seed {seed}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let got = String::from_utf8(output.stdout).unwrap();
        if got != expected {
            let line = got
                .lines()
                .zip(expected.lines())
                .position(|(a, b)| a != b)
                .unwrap_or(0);
            panic!(
                "seed {seed}: transcripts differ at line {line}\nvesper: {:?}\nrust:   {:?}\nscript:\n{script}",
                got.lines().nth(line),
                expected.lines().nth(line)
            );
        }
    }
    let _ = std::fs::remove_dir_all(&base);
}
