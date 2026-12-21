//! Host I/O observations over the disk selected by the caller.
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};
use vesper_quarry::device::{Device, DirectIo, DirectMode, FileId, FsDevice, DIRECT_ALIGN};
use vesper_quarry::store::{Store, StoreLimits};
use vesper_quarry::Value;

pub const PREFER: &str = "direct-prefer";
pub const REQUIRE: &str = "direct-require";
pub const RECOVER: &str = "direct-recover";
const HEADER_AT: u64 = 10;
const UNALIGNED_AT: u64 = 3;
const UNALIGNED_BYTES: usize = 7;
const PAST_BLOCK: u64 = 64;
const PROBE: &str = "quarry.direct-probe";

fn describe(status: &DirectIo) -> String {
    match status {
        DirectIo::Active => "active".into(),
        DirectIo::Off => "off".into(),
        DirectIo::Unavailable(why) => format!("unavailable {why}"),
    }
}

fn prefer(dir: &Path, input: &[u8]) {
    let mut dev = FsDevice::open_with(dir, DirectMode::Prefer).unwrap();
    let status = describe(dev.direct_io());
    let probe = dir.join(PROBE).exists();
    let (data, header) = input.split_at(DIRECT_ALIGN * 2);
    let offset = DIRECT_ALIGN as u64;
    dev.write_at(FileId::Data, offset, data).unwrap();
    dev.write_at(FileId::Data, HEADER_AT, header).unwrap();
    let mut back = vec![0u8; data.len()];
    dev.read_at(FileId::Data, offset, &mut back).unwrap();
    let mut odd = [0u8; UNALIGNED_BYTES];
    dev.read_at(FileId::Data, offset + UNALIGNED_AT, &mut odd)
        .unwrap();
    let mut head = [0u8; DIRECT_ALIGN];
    dev.read_at(FileId::Data, 0, &mut head).unwrap();
    let mut past = [0u8; DIRECT_ALIGN];
    let tail = dev.read_at(FileId::Data, PAST_BLOCK * offset, &mut past);
    dev.sync(FileId::Data).unwrap();
    let mut out = io::stdout().lock();
    out.write_all(&back).unwrap();
    out.write_all(&odd).unwrap();
    out.write_all(&head).unwrap();
    write!(out, "{probe} {tail:?} {status}").unwrap();
}

fn recover(dir: &Path, input: &str) {
    {
        let dev = FsDevice::open_with(dir, DirectMode::Prefer).unwrap();
        let (mut store, _) = Store::open(dev, StoreLimits::default()).unwrap();
        let mut lines = input.lines();
        store.execute_ddl(lines.next().unwrap()).unwrap();
        let mut tx = store.begin().unwrap();
        for line in lines {
            let (key, val) = line.split_once(' ').unwrap();
            store
                .insert(
                    &mut tx,
                    "t",
                    &[
                        Value::I64(key.parse().unwrap()),
                        Value::Text(val.to_owned()),
                    ],
                )
                .unwrap();
        }
        store.commit(tx).unwrap();
        store.checkpoint().unwrap();
        drop(store.into_device());
    }
    let dev = FsDevice::open_with(dir, DirectMode::Prefer).unwrap();
    let (mut store, _) = Store::open(dev, StoreLimits::default()).unwrap();
    let tx = store.begin().unwrap();
    let rows = store.scan(&tx, "t").unwrap();
    store.commit(tx).unwrap();
    store.check().unwrap();
    println!("{}", rows.len());
}

fn require(dir: &Path) {
    let status = match FsDevice::open_with(dir, DirectMode::Require) {
        Ok(dev) => describe(dev.direct_io()),
        Err(e) => format!("error {e}"),
    };
    let off = FsDevice::open_with(&dir.join("off"), DirectMode::Off).unwrap();
    print!("{} {status}", describe(off.direct_io()));
}

pub fn observe(op: &str) {
    let parent = std::env::args_os()
        .nth(2)
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let unique = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = parent.join(format!("quarry-direct-{}-{unique}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    match op {
        PREFER => prefer(&dir, &std::fs::read(crate::PACKET).unwrap()),
        REQUIRE => require(&dir),
        RECOVER => recover(&dir, &std::fs::read_to_string(crate::PACKET).unwrap()),
        _ => panic!("unknown direct I/O request {op}"),
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
