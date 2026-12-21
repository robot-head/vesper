//! Tiled record observations, with independent scalar state in the Vesper consumer.
use super::Request;
use std::io::{self, Write};
use vesper_alloc::{Tiled, TiledConfig, TiledRecord, TiledSeqError};

const OFFSET_STEP: u64 = 1000;
const CRC_FACTOR: u64 = 2654435761;
const CRC_RANGE: u64 = 7;
const ID_MASK: u64 = 0x55;
const CODECS: u64 = 4;
const CACHE_LINE: usize = 64;
const WORD: usize = size_of::<u64>();
const FIELDS: usize = 3;
const PUSH: u64 = 1;
const POP: u64 = 2;
const SET: u64 = 3;
const TRUNCATE: u64 = 4;
const COLD: u64 = 5;
const GET: u64 = 6;
const LANES8: usize = 8;
const LANES16: usize = 16;
const LANES32: usize = 32;
const LANES64: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    base_offset: u64,
    batch_crc: u32,
    byte_len: u32,
    producer_id: u64,
    codec: u8,
}

impl TiledRecord for Entry {
    type Hot = (u64, u32, u32);
    type Cold = (u64, u8);
    fn split(self) -> ((u64, u32, u32), (u64, u8)) {
        (
            (self.base_offset, self.batch_crc, self.byte_len),
            (self.producer_id, self.codec),
        )
    }
    fn join(
        (base_offset, batch_crc, byte_len): (u64, u32, u32),
        (producer_id, codec): (u64, u8),
    ) -> Self {
        Self {
            base_offset,
            batch_crc,
            byte_len,
            producer_id,
            codec,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AllHot(u8, u16, u32, u64, i8, i64);
impl TiledRecord for AllHot {
    type Hot = (u8, u16, u32, u64, i8, i64);
    type Cold = ();
    fn split(self) -> (Self::Hot, ()) {
        ((self.0, self.1, self.2, self.3, self.4, self.5), ())
    }
    fn join(h: Self::Hot, (): ()) -> Self {
        AllHot(h.0, h.1, h.2, h.3, h.4, h.5)
    }
}

fn entry(i: u64) -> Entry {
    Entry {
        base_offset: i * OFFSET_STEP,
        batch_crc: (i * CRC_FACTOR % CRC_RANGE) as u32,
        byte_len: i as u32,
        producer_id: i ^ ID_MASK,
        codec: (i % CODECS) as u8,
    }
}

fn write_record(out: &mut Vec<u8>, value: Option<Entry>) {
    out.push(u8::from(value.is_some()));
    if let Some(e) = value {
        out.extend(e.base_offset.to_le_bytes());
        out.extend(e.batch_crc.to_le_bytes());
        out.extend(e.byte_len.to_le_bytes());
        out.extend(e.producer_id.to_le_bytes());
        out.push(e.codec);
    }
}

fn events<const N: usize>() {
    let packet = std::fs::read("packet").unwrap();
    let (words, trailing) = packet.as_chunks::<WORD>();
    let (commands, incomplete) = words.as_chunks::<FIELDS>();
    if !trailing.is_empty() || !incomplete.is_empty() {
        panic!("partial tiled command");
    }
    let mut rows = Tiled::<Entry, N>::new();
    let mut output = Vec::new();
    for command in commands {
        let [op, x, y] = command.map(u64::from_le_bytes);
        match op {
            PUSH => rows.push(entry(x)).unwrap(),
            POP => write_record(&mut output, rows.pop()),
            SET => rows.set(x as usize, entry(y)).unwrap(),
            TRUNCATE => rows.truncate(x as usize),
            COLD => rows.cold_mut(x as usize).unwrap().1 = y as u8,
            GET => write_record(&mut output, rows.get(x as usize)),
            _ => panic!("unknown tiled edit"),
        }
        output.extend((rows.len() as u64).to_le_bytes());
        output.extend((rows.tile_count() as u64).to_le_bytes());
    }
    for record in rows.iter() {
        write_record(&mut output, Some(record));
    }
    for &crc in rows.column(|x| &x.1).flatten() {
        output.extend(crc.to_le_bytes());
    }
    output.extend((rows.cold_slice().len() as u64).to_le_bytes());
    if let Err(TiledSeqError::OutOfBounds { index, len }) = rows.set(rows.len(), entry(0)) {
        output.extend((index as u64).to_le_bytes());
        output.extend((len as u64).to_le_bytes());
    }
    io::stdout().lock().write_all(&output).unwrap();
}

fn records<const N: usize>(count: usize) -> Tiled<Entry, N> {
    let mut t = Tiled::new();
    for i in 0..count as u64 {
        t.push(entry(i)).unwrap();
    }
    t
}

fn layout<const N: usize>(count: usize) {
    let t = records::<N>(count);
    println!("{}", t.tile_count());
    for tile in t.tiles() {
        let raw = tile.raw();
        let padding = [raw.0.addr(), raw.1.addr(), raw.2.addr()].map(|p| p % CACHE_LINE);
        println!("{padding:?} {} {}", raw.1.addr() - raw.0.addr(), tile.len());
    }
}

fn scan<const N: usize>(count: usize, index: usize) {
    let t = records::<N>(count);
    let crc = t.column(|x| &x.1).flatten().copied().collect::<Vec<_>>();
    let lengths = t.column(|x| &x.2).map(<[u32]>::len).collect::<Vec<_>>();
    println!(
        "{crc:?}\n{lengths:?}\n{:?} {}",
        t.tile(index).unwrap().col(|x| &x.0),
        t.tile(index + 1).is_none()
    );
}

fn mutate<const N: usize>(count: usize, r: &mut Request<'_>) {
    let mut t = records::<N>(count);
    let increment = r.size() as u64;
    let scale = r.size() as u32;
    for tile in t.tiles_mut() {
        let (base, length) = tile.cols2_mut(|x| (&mut x.0, &mut x.2));
        for (x, y) in base.iter_mut().zip(length.iter_mut()) {
            *x += increment;
            *y *= scale;
        }
    }
    let index = r.size();
    let values = t.tile_mut(index).unwrap().col_mut(|x| &mut x.1);
    let mut output = (values.len() as u64).to_le_bytes().to_vec();
    values.fill(r.size() as u32);
    for i in 0..count {
        write_record(&mut output, t.get(i));
        let (producer, codec) = *t.cold(i).unwrap();
        output.extend(producer.to_le_bytes());
        output.push(codec);
    }
    io::stdout().lock().write_all(&output).unwrap();
}

fn hot(count: u8) {
    let mut t = Tiled::<AllHot, LANES8>::with_capacity(count as usize).unwrap();
    let fits = t.capacity() >= usize::from(count);
    for i in 0..count {
        t.push(AllHot(i, u16::from(i) * 2, 3, 4, -(i as i8), -5))
            .unwrap();
    }
    let sum = t.column(|x| &x.5).flatten().sum::<i64>();
    println!("{fits} {:?} {sum} {:?}", t.get(t.len() - 1), t.hot(0));
    t.clear();
    println!("{} {}", t.is_empty(), t.tile_count());
}

fn limit(max_len: usize, id: u64) {
    let mut t = Tiled::<Entry, LANES8>::with_config(TiledConfig { max_len });
    for i in 0..max_len as u64 {
        t.push(entry(i)).unwrap();
    }
    let failure = t.push(entry(id)).unwrap_err();
    println!("{:?} {:?}", failure.value, failure.error);
    println!(
        "{:?} {} {:?}",
        t.reserve(usize::MAX),
        t.clone().iter().eq(t.iter()),
        Tiled::<Entry, LANES8>::default()
    );
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.word() {
        "layout" => layout::<LANES16>(r.size()),
        "scan" => scan::<LANES8>(r.size(), r.size()),
        "mutate" => mutate::<LANES32>(r.size(), r),
        "hot" => hot(r.size() as u8),
        "limit" => limit(r.size(), r.size() as u64),
        "events" => match r.size() {
            LANES8 => events::<LANES8>(),
            LANES16 => events::<LANES16>(),
            LANES32 => events::<LANES32>(),
            LANES64 => events::<LANES64>(),
            _ => panic!("bad tiled width"),
        },
        _ => panic!("unknown tiled operation"),
    }
}
