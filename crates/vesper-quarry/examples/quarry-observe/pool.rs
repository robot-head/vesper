use crate::protocol::{
    CMD_COUNT, CMD_EVICT, CMD_FIXS, CMD_FIXX, CMD_INFO, CMD_INSTALL, CMD_PAGE, CMD_PDECODE,
    CMD_PININSERT, CMD_PINSERT, CMD_PINUPDATE, CMD_POOL, CMD_PREAD, CMD_PUPDATE, CMD_UNPINA,
    CMD_UNPIND, CMD_UNPINS, CMD_VIEWS, CMD_VIEWX, hex, pattern,
};
use std::fmt::Write as _;
use vesper_quarry::page::{PAGE_SIZE, SlottedPage};
use vesper_quarry::pool::{BufferPool, ExclusivePin, PageImage, PoolLimits, SharedPin};

const PAGE_SLOTS: usize = 4;
const POOLS: usize = 2;
const FIRST_PAGE_ID: u64 = 10;
const CHANGED_BYTE_MASK: u8 = 0x55;

/// The header, the sizes and every record of a page.
fn page_text(page: &SlottedPage) -> String {
    let h = page.header();
    let mut s = format!(
        " lsn={} id={} crc={} slots={} free_at={} kind={} level={} flags={} sibling={} used={} free={} count={}\n",
        h.page_lsn,
        h.page_id,
        h.checksum_crc32c,
        h.slot_count,
        h.free_space_offset,
        h.page_kind_tag,
        h.level,
        h.flags,
        h.right_sibling_page,
        page.used_bytes(),
        page.free_bytes(),
        page.slot_count()
    );
    for i in 0..page.slot_count() {
        let record = page.read(i as u16).map_or("?".to_string(), hex);
        writeln!(s, "rec {i} {record}").unwrap();
    }
    s
}

/// The Rust pages, pools and pins and the transcript of the script so far.
struct Run {
    pages: Vec<SlottedPage>,
    images: Vec<Option<PageImage>>,
    pools: [Option<BufferPool>; POOLS],
    shared: Vec<SharedPin>,
    exclusive: Vec<ExclusivePin>,
    transcript: String,
    steps: u64,
}

impl Run {
    fn new() -> Self {
        Self {
            pages: (0..PAGE_SLOTS)
                .map(|i| SlottedPage::new(FIRST_PAGE_ID + i as u64, 0))
                .collect(),
            images: (0..PAGE_SLOTS).map(|_| None).collect(),
            pools: [None, None],
            shared: Vec::new(),
            exclusive: Vec::new(),
            transcript: String::new(),
            steps: 0,
        }
    }

    fn put_page(&mut self, idx: usize, page: SlottedPage) {
        self.pages[idx] = page;
        self.images[idx] = None;
    }

    /// Runs one operation of the script language and records it.
    fn step(&mut self, line: &str) {
        self.steps += 1;
        write!(self.transcript, "{} ", self.steps).unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| w.get(i).map_or(0, |v| v.parse::<u64>().unwrap());
        let name = w[0];
        write!(self.transcript, "{name}").unwrap();
        match name {
            CMD_POOL => {
                let limits = PoolLimits {
                    frames: num(2) as usize,
                    pins: num(3) as usize,
                };
                match BufferPool::new(limits) {
                    Ok(pool) => {
                        self.pools[num(1) as usize] = Some(pool);
                        self.transcript.push_str(" ok\n");
                    }
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
            CMD_PAGE => {
                self.put_page(num(1) as usize, SlottedPage::new(num(2), num(3) as u32));
                self.transcript.push_str(" ok\n");
            }
            CMD_PINSERT | CMD_PUPDATE | CMD_PREAD | CMD_PDECODE => self.page_step(name, &w),
            CMD_COUNT => match &self.pools[num(1) as usize] {
                Some(p) => writeln!(
                    self.transcript,
                    " ok capacity={} resident={} pins={}",
                    p.capacity(),
                    p.resident_count(),
                    p.pin_count()
                )
                .unwrap(),
                None => self.transcript.push_str(" err no pool\n"),
            },
            _ => self.pool_step(name, &w),
        }
    }

    fn page_step(&mut self, name: &str, w: &[&str]) {
        let num = |i: usize| w.get(i).map_or(0, |v| v.parse::<u64>().unwrap());
        let idx = num(1) as usize;
        let mut page = self.pages[idx].clone();
        match name {
            CMD_PINSERT => match page.insert(&pattern(num(3), num(2))) {
                Ok(slot) => {
                    write!(self.transcript, " ok {slot} {}", page_text(&page)).unwrap();
                    self.put_page(idx, page);
                }
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_PUPDATE => match page.update(num(2) as u16, &pattern(num(4), num(3))) {
                Ok(()) => {
                    write!(self.transcript, " ok {}", page_text(&page)).unwrap();
                    self.put_page(idx, page);
                }
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_PREAD => match page.read(num(2) as u16) {
                Ok(r) => writeln!(self.transcript, " ok {}", hex(r)).unwrap(),
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            _ => {
                let mut bytes = page.as_bytes().to_vec();
                if (num(2) as usize) < PAGE_SIZE {
                    bytes[num(2) as usize] ^= CHANGED_BYTE_MASK;
                }
                match SlottedPage::decode(&bytes) {
                    Ok(decoded) => {
                        write!(self.transcript, " ok {}", page_text(&decoded)).unwrap();
                        self.put_page(idx, decoded);
                    }
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
        }
    }

    fn pool_step(&mut self, name: &str, w: &[&str]) {
        let num = |i: usize| w.get(i).map_or(0, |v| v.parse::<u64>().unwrap());
        let which = num(1) as usize;
        let Some(pool) = self.pools[which].as_mut() else {
            self.transcript.push_str(" err no pool\n");
            return;
        };
        match name {
            CMD_INSTALL => {
                let idx = num(2) as usize;
                let image = self.images[idx]
                    .clone()
                    .unwrap_or_else(|| PageImage::clean(self.pages[idx].clone()));
                match pool.install(&image) {
                    Ok(()) => self.transcript.push_str(" ok\n"),
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
            }
            CMD_EVICT => match pool.evict(num(2)) {
                Ok(image) => {
                    let idx = num(3) as usize;
                    writeln!(
                        self.transcript,
                        " ok dirty={}",
                        image.dirty_lsn().unwrap_or(0)
                    )
                    .unwrap();
                    self.pages[idx] = image.page().clone();
                    self.images[idx] = Some(image);
                }
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_INFO => match pool.info(num(2)) {
                Ok(f) => writeln!(
                    self.transcript,
                    " ok id={} generation={} shared={} exclusive={} lsn={} has_dirty={} dirty={}",
                    f.page_id,
                    f.generation,
                    f.shared_pins,
                    u64::from(f.exclusive),
                    f.page_lsn,
                    u64::from(f.dirty_lsn.is_some()),
                    f.dirty_lsn.unwrap_or(0)
                )
                .unwrap(),
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_FIXS => match pool.fix_shared(num(2)) {
                Ok(pin) => {
                    self.shared.push(pin);
                    self.transcript.push_str(" ok\n");
                }
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_FIXX => match pool.fix_exclusive(num(2)) {
                Ok(pin) => {
                    self.exclusive.push(pin);
                    self.transcript.push_str(" ok\n");
                }
                Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
            },
            CMD_UNPINS => match self.shared.pop() {
                Some(pin) => match pool.unpin_clean(pin) {
                    Ok(()) => self.transcript.push_str(" ok\n"),
                    Err(failed) => {
                        writeln!(self.transcript, " err {}", failed.error).unwrap();
                        self.shared.push(failed.pin);
                    }
                },
                None => self.transcript.push_str(" err no pin\n"),
            },
            CMD_VIEWS => match self.shared.pop() {
                Some(pin) => {
                    match pool.view_shared(&pin) {
                        Ok(page) => write!(self.transcript, " ok {}", page_text(page)).unwrap(),
                        Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                    }
                    self.shared.push(pin);
                }
                None => self.transcript.push_str(" err no pin\n"),
            },
            _ => self.exclusive_step(which, name, w),
        }
    }

    fn exclusive_step(&mut self, which: usize, name: &str, w: &[&str]) {
        let num = |i: usize| w.get(i).map_or(0, |v| v.parse::<u64>().unwrap());
        let pool = self.pools[which].as_mut().unwrap();
        let Some(mut pin) = self.exclusive.pop() else {
            self.transcript.push_str(" err no pin\n");
            return;
        };
        match name {
            CMD_UNPINA => match pool.unpin_aborted(pin) {
                Ok(()) => self.transcript.push_str(" ok\n"),
                Err(failed) => {
                    writeln!(self.transcript, " err {}", failed.error).unwrap();
                    self.exclusive.push(failed.pin);
                }
            },
            CMD_UNPIND => match pool.unpin_dirty(pin, num(2)) {
                Ok(()) => self.transcript.push_str(" ok\n"),
                Err(failed) => {
                    writeln!(self.transcript, " err {}", failed.error).unwrap();
                    self.exclusive.push(failed.pin);
                }
            },
            CMD_VIEWX => {
                match pool.view_exclusive(&pin) {
                    Ok(page) => write!(self.transcript, " ok {}", page_text(page)).unwrap(),
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
                self.exclusive.push(pin);
            }
            CMD_PININSERT => {
                match pool.insert(&mut pin, &pattern(num(3), num(2))) {
                    Ok(slot) => writeln!(self.transcript, " ok {slot}").unwrap(),
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
                self.exclusive.push(pin);
            }
            CMD_PINUPDATE => {
                match pool.update(&mut pin, num(2) as u16, &pattern(num(4), num(3))) {
                    Ok(()) => self.transcript.push_str(" ok\n"),
                    Err(e) => writeln!(self.transcript, " err {e}").unwrap(),
                }
                self.exclusive.push(pin);
            }
            other => panic!("unknown operation {other}"),
        }
    }

    fn finish(self) -> String {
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

// Ownership checks use the same API dispatcher as the full pool comparison.
// Supplement it with literal records and raw views of every byte of a page.
const PREPARE: &str = "prepare";
const SAVE: &str = "saved";
const READER: &str = "reader";
const WRITER: &str = "writer";
const EDIT: &str = "edit";
const APPEND: &str = "append";
const REPEAT: &str = "repeat";
const OWNER_REQUEST_FIELDS: usize = 4;
const RESULT_FIELD: usize = 2;

pub fn observe_owners(input: &str) {
    use std::io::{self, Write};

    let mut run = Run::new();
    let mut out = io::stdout().lock();
    for line in input.lines() {
        let mut args = line.splitn(OWNER_REQUEST_FIELDS, ' ');
        let command = args.next().unwrap();
        let which: usize = args.next().unwrap().parse().unwrap();
        let index = args.next().unwrap_or("0");
        let data = args.next().unwrap_or_default();
        match command {
            PREPARE => {
                let page = &mut run.pages[which];
                writeln!(out, "{:?}", page.insert(data.as_bytes())).unwrap();
                run.images[which] = Some(PageImage::clean(page.clone()));
            }
            CMD_INSTALL => {
                let slot: usize = index.parse().unwrap();
                let image = run.images[slot].as_ref().unwrap();
                let pool = run.pools[which].as_mut().unwrap();
                writeln!(out, "{:?}", pool.install(image)).unwrap();
            }
            SAVE => {
                let image = run.images[which].as_ref().unwrap();
                writeln!(out, "{:?}", image.dirty_lsn()).unwrap();
                out.write_all(image.page().as_bytes()).unwrap();
            }
            READER | WRITER => {
                let pool = run.pools[which].as_ref().unwrap();
                let view = if command == READER {
                    pool.view_shared(&run.shared[index.parse::<usize>().unwrap()])
                } else {
                    pool.view_exclusive(run.exclusive.last().unwrap())
                };
                match view {
                    Ok(page) => out.write_all(page.as_bytes()).unwrap(),
                    Err(err) => writeln!(out, "{err:?}").unwrap(),
                }
            }
            EDIT | APPEND | REPEAT => {
                let pool = run.pools[which].as_ref().unwrap();
                let pin = run.exclusive.last_mut().unwrap();
                if command == EDIT {
                    writeln!(
                        out,
                        "{:?}",
                        pool.update(pin, index.parse().unwrap(), data.as_bytes())
                    )
                    .unwrap();
                } else if command == APPEND {
                    writeln!(out, "{:?}", pool.insert(pin, data.as_bytes())).unwrap();
                } else {
                    let bytes = vec![data.parse::<u8>().unwrap(); index.parse().unwrap()];
                    writeln!(out, "{:?}", pool.insert(pin, &bytes)).unwrap();
                }
            }
            _ => {
                if command == CMD_UNPINS {
                    run.shared.rotate_left(1);
                }
                run.step(line);
                let result = run
                    .transcript
                    .splitn(RESULT_FIELD + 1, ' ')
                    .nth(RESULT_FIELD)
                    .unwrap();
                out.write_all(result.as_bytes()).unwrap();
                run.transcript.clear();
            }
        }
    }
}
