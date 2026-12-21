//! The epoch index the Vesper one replaced, with the positions and ranges
//! the group source read from it, kept as the test reference: both work a
//! file of their own through the same operations and must leave the same
//! bytes and answers.
use super::io;
use super::{At, EpochLog, Span as VesperSpan};
use crate::{DIGEST_BYTES, Error};
use std::fs::{File, OpenOptions};
use std::hint::black_box;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

const MAGIC: &[u8; 8] = b"VFLUXKG1";
const SUM: usize = DIGEST_BYTES;
/// Checksum domains of the index header and frames.
const HEADER_DOMAIN: &[u8] = b"vesper.flux.kafka-group-index.header/1";
const FRAME_DOMAIN: &[u8] = b"vesper.flux.kafka-group-index.frame/1";

/// One binding's range in one epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    owned: bool,
    start: (i64, u64),
    end: (i64, u64),
}
/// A position: a Kafka offset and the next LSN.
const POSITION_BYTES: usize = size_of::<i64>() + size_of::<u64>();
/// A span's bytes in a frame: the owned flag, its start and its end.
const SPAN: usize = size_of::<u8>() + 2 * POSITION_BYTES;
/// A frame's epoch number and generation before its spans.
const FRAME_HEAD_BYTES: usize = size_of::<u64>() + size_of::<i32>();

struct Index {
    file: File,
    header_len: u64,
    count: usize,
    frames: Vec<(i32, Vec<Span>)>,
}
fn sum(domain: &[u8], bytes: &[u8]) -> [u8; SUM] {
    let mut h = blake3::Hasher::new();
    h.update(domain);
    h.update(bytes);
    *h.finalize().as_bytes()
}
impl Index {
    fn frame_len(&self) -> usize {
        FRAME_HEAD_BYTES + SPAN * self.count + SUM
    }
    fn header(fp: &[u8; DIGEST_BYTES], count: usize) -> Result<Vec<u8>, Error> {
        let mut h = Vec::new();
        h.extend_from_slice(MAGIC);
        h.extend_from_slice(
            &u32::try_from(count)
                .map_err(|_| Error::Overflow)?
                .to_le_bytes(),
        );
        h.extend_from_slice(fp);
        let s = sum(HEADER_DOMAIN, &h);
        h.extend_from_slice(&s);
        Ok(h)
    }
    fn open(path: &Path, fp: &[u8; DIGEST_BYTES], count: usize, max: u64) -> Result<Self, Error> {
        let header = Self::header(fp, count)?;
        if !path.exists() {
            let mut file = OpenOptions::new()
                .read(true)
                .write(true)
                .create_new(true)
                .open(path)
                .map_err(io)?;
            file.write_all(&header).map_err(io)?;
            file.sync_all().map_err(io)?;
            // The new directory entry must survive a power loss too.
            super::super::kafka::sync_dir(path)?;
            return Ok(Self {
                file,
                header_len: header.len() as u64,
                count,
                frames: Vec::new(),
            });
        }
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(io)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(io)?;
        if bytes.len() < header.len() || bytes[..header.len()] != header[..] {
            return Err(Error::Storage("kafka group index header"));
        }
        let mut index = Self {
            file,
            header_len: header.len() as u64,
            count,
            frames: Vec::new(),
        };
        let fl = index.frame_len();
        let body = &bytes[header.len()..];
        let full = body.len() / fl;
        let mut keep = 0;
        for i in 0..full {
            let frame = &body[i * fl..(i + 1) * fl];
            let (b, s) = frame.split_at(fl - SUM);
            if sum(FRAME_DOMAIN, b) != s {
                if i + 1 == full {
                    break; // torn final append
                }
                return Err(Error::Storage("corrupt kafka group index"));
            }
            if index.frames.len() as u64 >= max {
                return Err(Error::Limit("kafka epochs"));
            }
            let mut r = Bytes(b, 0);
            if r.u64()? != i as u64 {
                return Err(Error::Storage("corrupt kafka group index"));
            }
            let generation = r.i32()?;
            let mut spans = Vec::with_capacity(count);
            for k in 0..count {
                let owned = match r.u8()? {
                    0 => false,
                    1 => true,
                    _ => return Err(Error::Storage("corrupt kafka group index")),
                };
                let span = Span {
                    owned,
                    start: (r.i64()?, r.u64()?),
                    end: (r.i64()?, r.u64()?),
                };
                let prev_end = index.frames.last().map(|(_, s)| s[k].end);
                let monotone = span.start.0 <= span.end.0
                    && span.start.1 <= span.end.1
                    && prev_end.is_none_or(|p| p.0 <= span.start.0 && p.1 <= span.start.1);
                if !monotone || (!owned && span.start != span.end) {
                    return Err(Error::Storage("corrupt kafka group index"));
                }
                spans.push(span);
            }
            index.frames.push((generation, spans));
            keep = i + 1;
        }
        let end = header.len() + keep * fl;
        if bytes.len() > end {
            index.file.set_len(end as u64).map_err(io)?;
            index.file.sync_all().map_err(io)?;
        }
        Ok(index)
    }
    fn append(&mut self, generation: i32, spans: &[Span]) -> Result<u64, Error> {
        let epoch = self.frames.len() as u64;
        let mut b = Vec::with_capacity(self.frame_len());
        b.extend_from_slice(&epoch.to_le_bytes());
        b.extend_from_slice(&generation.to_le_bytes());
        for s in spans {
            b.push(u8::from(s.owned));
            b.extend_from_slice(&s.start.0.to_le_bytes());
            b.extend_from_slice(&s.start.1.to_le_bytes());
            b.extend_from_slice(&s.end.0.to_le_bytes());
            b.extend_from_slice(&s.end.1.to_le_bytes());
        }
        let s = sum(FRAME_DOMAIN, &b);
        b.extend_from_slice(&s);
        let at = self.header_len + epoch * self.frame_len() as u64;
        self.file.seek(SeekFrom::Start(at)).map_err(io)?;
        self.file.write_all(&b).map_err(io)?;
        self.file.sync_all().map_err(io)?;
        self.frames.push((generation, spans.to_vec()));
        Ok(epoch)
    }
}
struct Bytes<'a>(&'a [u8], usize);
impl Bytes<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], Error> {
        let s = self
            .0
            .get(self.1..self.1 + N)
            .ok_or(Error::Storage("corrupt kafka group index"))?;
        self.1 += N;
        s.try_into().map_err(|_| Error::Overflow)
    }
    fn u8(&mut self) -> Result<u8, Error> {
        Ok(u8::from_le_bytes(self.take()?))
    }
    fn i32(&mut self) -> Result<i32, Error> {
        Ok(i32::from_le_bytes(self.take()?))
    }
    fn i64(&mut self) -> Result<i64, Error> {
        Ok(i64::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Result<u64, Error> {
        Ok(u64::from_le_bytes(self.take()?))
    }
}

/// The source's reads of the index, as they were in `kafka_group.rs`.
impl Index {
    fn resume(
        &self,
        binding: usize,
        committed: Option<At>,
        first: impl FnOnce() -> Result<At, Error>,
    ) -> Result<At, Error> {
        let own_end = self
            .frames
            .iter()
            .rev()
            .find(|(_, s)| s[binding].owned)
            .map(|(_, s)| s[binding].end);
        Ok(match (committed, own_end) {
            (Some(c), Some(e)) if e.0 >= c.0 => e,
            (Some(c), _) => c,
            (None, Some(e)) => e,
            (None, None) => first()?,
        })
    }

    fn cut(
        &self,
        binding: usize,
        owned: Option<(At, (i64, i64))>,
        cap: i64,
    ) -> Result<Span, Error> {
        match owned {
            Some((start, (earliest, latest))) => {
                if earliest > start.0 {
                    return Err(Error::Kafka("offset out of range"));
                }
                let end = latest.min(start.0.saturating_add(cap));
                Ok(Span {
                    owned: true,
                    start,
                    end: (end, start.1),
                })
            }
            None => {
                let at = self.frames.last().map_or((0, 0), |(_, s)| s[binding].end);
                Ok(Span {
                    owned: false,
                    start: at,
                    end: at,
                })
            }
        }
    }

    fn publish(
        &self,
        epoch: u64,
        binding: usize,
        assigned: bool,
        committed: Option<i64>,
    ) -> Result<Option<At>, Error> {
        let spans = usize::try_from(epoch)
            .ok()
            .and_then(|e| self.frames.get(e))
            .map(|(_, s)| s)
            .ok_or(Error::InputCount)?;
        let s = spans.get(binding).ok_or(Error::InputCount)?;
        if !s.owned {
            return Ok(None);
        }
        let continues = committed.is_none_or(|offset| offset == s.start.0);
        if !assigned || !continues {
            return Err(Error::Kafka("assignment lost unpublished epochs"));
        }
        Ok(Some(s.end))
    }
}

/// A seeded xorshift generator: the same script for both indexes.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
    /// A small offset step.
    fn step(&mut self) -> i64 {
        self.below(STEP) as i64
    }
}

const STEP: u64 = 6;
const CAP: i64 = 4;
const FINGERPRINT: [u8; DIGEST_BYTES] = [0x5a; DIGEST_BYTES];

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("vflux-epochs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch");
    let path = dir.join(name);
    let _ = std::fs::remove_file(&path);
    path
}

fn shown<T: std::fmt::Debug>(r: Result<T, Error>) -> String {
    format!("{r:?}")
}

fn rust_span(s: &Span) -> (bool, At, At) {
    (s.owned, s.start, s.end)
}

fn vesper_span(s: &VesperSpan) -> (bool, At, At) {
    (s.owned, (s.start, s.start_lsn), (s.end, s.end_lsn))
}

fn words(s: &Span) -> VesperSpan {
    VesperSpan {
        owned: s.owned,
        start: s.start.0,
        start_lsn: s.start.1,
        end: s.end.0,
        end_lsn: s.end.1,
    }
}

/// Cut, append and publish through both, comparing every answer.
struct Pair {
    rust: Index,
    vesper: EpochLog,
    paths: (PathBuf, PathBuf),
    count: usize,
    max: u64,
}

impl Pair {
    fn open(seed: u64, count: usize, max: u64) -> Self {
        let paths = (
            scratch(&format!("{seed}.rust")),
            scratch(&format!("{seed}.vesper")),
        );
        Self {
            rust: Index::open(&paths.0, &FINGERPRINT, count, max).expect("create"),
            vesper: EpochLog::open(&paths.1, &FINGERPRINT, count, max).expect("create"),
            paths,
            count,
            max,
        }
    }

    fn files(&self) -> (Vec<u8>, Vec<u8>) {
        (
            std::fs::read(&self.paths.0).expect("rust index"),
            std::fs::read(&self.paths.1).expect("vesper index"),
        )
    }

    /// Damage both files alike, then recover them. A rejected file is
    /// restored, so the script goes on from a good index.
    fn damage(&mut self, rng: &mut Rng) -> String {
        let good = self.files().0;
        let mut bytes = good.clone();
        match rng.below(3) {
            0 => bytes.truncate(rng.below(bytes.len() as u64 + 1) as usize),
            1 => {
                let at = rng.below(bytes.len() as u64) as usize;
                bytes[at] ^= 1 << rng.below(8);
            }
            _ => bytes.extend((0..rng.below(64)).map(|i| i as u8)),
        }
        std::fs::write(&self.paths.0, &bytes).expect("damage");
        std::fs::write(&self.paths.1, &bytes).expect("damage");
        let rust = Index::open(&self.paths.0, &FINGERPRINT, self.count, self.max);
        let vesper = EpochLog::open(&self.paths.1, &FINGERPRINT, self.count, self.max);
        let outcome = shown(
            rust.as_ref()
                .map(|i| i.frames.len() as u64)
                .map_err(Clone::clone),
        );
        assert_eq!(
            outcome,
            shown(vesper.as_ref().map(EpochLog::epochs).map_err(Clone::clone))
        );
        let (a, b) = self.files();
        assert_eq!(a, b, "recovered files");
        match (rust, vesper) {
            (Ok(r), Ok(v)) => {
                self.rust = r;
                self.vesper = v;
            }
            _ => {
                std::fs::write(&self.paths.0, &good).expect("restore");
                std::fs::write(&self.paths.1, &good).expect("restore");
                self.rust = Index::open(&self.paths.0, &FINGERPRINT, self.count, self.max)
                    .expect("restored");
                self.vesper = EpochLog::open(&self.paths.1, &FINGERPRINT, self.count, self.max)
                    .expect("restored");
            }
        }
        outcome
    }

    /// Cut the next epoch from a random position per binding and append it.
    fn cut(&mut self, rng: &mut Rng) {
        // Like the source, nothing is cut once the index is full.
        if self.rust.frames.len() as u64 >= self.max {
            return;
        }
        let mut spans = Vec::new();
        for i in 0..self.count {
            let owned = (!rng.one_in(3)).then(|| {
                let start = self.rust.frames.last().map_or((0, 0), |(_, s)| s[i].end);
                let start = (start.0 + rng.step(), start.1 + rng.below(STEP));
                // Mostly retained; sometimes already expired. The end offset
                // never falls below the position here (tested apart).
                let earliest = if rng.one_in(9) {
                    start.0 + 1
                } else {
                    start.0 - rng.step()
                };
                (start, (earliest, start.0 + rng.step()))
            });
            let rust = self.rust.cut(i, owned, CAP);
            let vesper = self.vesper.cut(i, owned, CAP);
            assert_eq!(
                shown(rust.as_ref().map(rust_span).map_err(Clone::clone)),
                shown(vesper.as_ref().map(vesper_span).map_err(Clone::clone)),
                "cut of {owned:?}"
            );
            let Ok(mut span) = rust else { return };
            if span.owned {
                span.end.1 += rng.below(STEP);
            }
            spans.push(span);
        }
        let generation = rng.below(100) as i32 - 1;
        let vesper: Vec<VesperSpan> = spans.iter().map(words).collect();
        assert_eq!(
            shown(self.rust.append(generation, &spans)),
            shown(self.vesper.append(generation, &vesper))
        );
    }

    fn resume(&self, rng: &mut Rng) -> String {
        let binding = rng.below(self.count as u64) as usize;
        let near = self
            .rust
            .frames
            .last()
            .map_or((0, 0), |(_, s)| s[binding].end);
        let committed = (!rng.one_in(3)).then(|| {
            (
                near.0 + rng.step() - STEP as i64 / 2,
                near.1 + rng.below(STEP),
            )
        });
        let first = || {
            if near.0 % 7 == 3 {
                Err(Error::Kafka("offsets"))
            } else {
                Ok((near.0 + 1, near.1 + 2))
            }
        };
        let rust = shown(self.rust.resume(binding, committed, first));
        assert_eq!(rust, shown(self.vesper.resume(binding, committed, first)));
        rust
    }

    fn publish(&self, rng: &mut Rng) -> String {
        let epoch = rng.below(self.rust.frames.len() as u64 + 2);
        let binding = rng.below(self.count as u64) as usize;
        let start = usize::try_from(epoch)
            .ok()
            .and_then(|e| self.rust.frames.get(e))
            .map_or(0, |(_, s)| s[binding].start.0);
        let committed = (!rng.one_in(3)).then(|| start + i64::from(rng.one_in(3)));
        let assigned = !rng.one_in(4);
        // The source asks only for epochs that are cut.
        if epoch >= self.rust.frames.len() as u64 {
            assert_eq!(self.vesper.spans(epoch).err(), Some(Error::InputCount));
            return String::new();
        }
        let rust = shown(self.rust.publish(epoch, binding, assigned, committed));
        assert_eq!(
            rust,
            shown(self.vesper.publish(epoch, binding, assigned, committed))
        );
        let spans = self.vesper.spans(epoch).expect("cut epoch");
        assert_eq!(
            spans.iter().map(vesper_span).collect::<Vec<_>>(),
            self.rust.frames[epoch as usize]
                .1
                .iter()
                .map(rust_span)
                .collect::<Vec<_>>()
        );
        rust
    }
}

#[test]
fn vesper_index_matches_the_rust_index() {
    const SCRIPTS: u64 = 300;
    const OPS: usize = 60;
    const BINDINGS: u64 = 4;
    const EPOCHS: u64 = 12;
    let (mut cases, mut rejected, mut longest) = (0u64, 0u64, 0u64);
    for seed in 0..SCRIPTS {
        let mut rng = Rng::new(seed);
        let count = 1 + rng.below(BINDINGS) as usize;
        let max = 2 + rng.below(EPOCHS);
        let mut pair = Pair::open(seed, count, max);
        for step in 0..OPS {
            match rng.below(8) {
                0..=2 => pair.cut(&mut rng),
                3 => rejected += u64::from(pair.damage(&mut rng).starts_with("Err")),
                4 | 5 => drop(pair.resume(&mut rng)),
                _ => drop(pair.publish(&mut rng)),
            }
            cases += 1;
            let (a, b) = pair.files();
            assert_eq!(a, b, "seed {seed} step {step}: files");
            longest = longest.max(pair.vesper.epochs());
        }
        let _ = std::fs::remove_file(&pair.paths.0);
        let _ = std::fs::remove_file(&pair.paths.1);
    }
    println!("flip-gate differential differences=0 cases={cases}");
    assert!(rejected > SCRIPTS, "{rejected} damaged files rejected");
    assert!(longest >= EPOCHS, "longest index {longest}");
}

/// A partition whose end fell below the member's position (deleted and
/// created again) is out of range; the Rust source cut a backwards range.
#[test]
fn a_shrunk_partition_is_out_of_range() {
    let pair = Pair::open(u64::MAX, 1, 4);
    let owned = Some(((10, 0), (0, 3)));
    assert_eq!(pair.rust.cut(0, owned, CAP).map(|s| s.end.0), Ok(3));
    assert_eq!(
        pair.vesper.cut(0, owned, CAP).err(),
        Some(Error::Kafka("offset out of range"))
    );
    let _ = std::fs::remove_file(&pair.paths.0);
    let _ = std::fs::remove_file(&pair.paths.1);
}

/// ABBA of the index's processor work: recovering a long index and reading
/// each binding's resume position and next range from it.
#[test]
#[ignore = "benchmark"]
fn epochs_abba() {
    const SAMPLES: usize = 9;
    const BINDINGS: usize = 8;
    const EPOCHS: u64 = 2_000;
    let path = scratch("abba");
    let mut log = EpochLog::open(&path, &FINGERPRINT, BINDINGS, EPOCHS + 1).expect("create");
    for e in 0..EPOCHS as i64 {
        let span = VesperSpan {
            owned: true,
            start: e,
            start_lsn: e as u64,
            end: e + 1,
            end_lsn: e as u64 + 1,
        };
        log.append(1, &[span; BINDINGS]).expect("append");
    }
    let time = |vesper_arm: bool| {
        let start = Instant::now();
        if vesper_arm {
            let log = EpochLog::open(&path, &FINGERPRINT, BINDINGS, EPOCHS + 1).expect("open");
            for i in 0..BINDINGS {
                black_box(log.resume(i, None, || Ok((0, 0))).expect("resume"));
                black_box(log.cut(i, Some(((5, 5), (0, 9))), CAP).expect("cut"));
            }
        } else {
            let index = Index::open(&path, &FINGERPRINT, BINDINGS, EPOCHS + 1).expect("open");
            for i in 0..BINDINGS {
                black_box(index.resume(i, None, || Ok((0, 0))).expect("resume"));
                black_box(index.cut(i, Some(((5, 5), (0, 9))), CAP).expect("cut"));
            }
        }
        start.elapsed().as_nanos() as u64
    };
    let pairs: Vec<String> = (0..SAMPLES)
        .map(|i| {
            let first = i % 2 == 1;
            let (x, y) = (time(first), time(!first));
            let (rust, vesper) = if first { (y, x) } else { (x, y) };
            format!("{rust}:{vesper}")
        })
        .collect();
    println!("flip-gate pairs epochs {}", pairs.join(" "));
    let _ = std::fs::remove_file(&path);
}
