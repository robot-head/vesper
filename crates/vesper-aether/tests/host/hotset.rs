//! Collect pages, coalesced runs and decode results from the production hot-set API.
mod observe;
use vesper_aether::hotset::{HotSet, PREFETCH_BATCH_PAGES};

const SETS: usize = 200;
const PAGE_SPAN: u64 = 3000;
const MAX_INDICES: u64 = 900;
const BATCH_SPAN: u64 = 600;
const STEP: u64 = 6364136223846793005;
const SHIFT_LEFT: u32 = 13;
const SHIFT_RIGHT: u32 = 7;
const SHIFT_TAIL: u32 = 17;

fn record(t: &mut observe::Trace, h: &HotSet, batch: usize) {
    let runs = h.runs(batch).unwrap();
    t.words(&[batch as u64, h.pages().len() as u64, runs.len() as u64]);
    for &index in h.pages() {
        t.words(&[index as u64]);
    }
    for r in runs {
        t.words(&[r.start as u64, r.pages as u64]);
    }
}

#[test]
fn runs_coalesce_and_split_at_the_batch_size() {
    let mut t = observe::start();
    let h = HotSet::new(4096, &[7, 3, 4, 5, 5, 100, 101, 4095]).unwrap();
    record(&mut t, &h, PREFETCH_BATCH_PAGES);
    let big = HotSet::new(2000, &(0..1300).collect::<Vec<_>>()).unwrap();
    record(&mut t, &big, PREFETCH_BATCH_PAGES);
    t.bytes(format!("{:?}", big.runs(0)).as_bytes());
    t.bytes(format!("{:?}", HotSet::new(10, &[10])).as_bytes());
    t.verdict("runs_coalesce_and_split_at_the_batch_size");
}

#[test]
fn runs_cover_exactly_the_set_for_many_inputs() {
    let mut t = observe::start();
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..SETS {
        let n = 1 + (x % PAGE_SPAN) as usize;
        let mut idx = Vec::new();
        for _ in 0..(x % MAX_INDICES) {
            x ^= x << SHIFT_LEFT;
            x ^= x >> SHIFT_RIGHT;
            x ^= x << SHIFT_TAIL;
            idx.push((x % n as u64) as usize);
        }
        let h = HotSet::new(n, &idx).unwrap();
        record(&mut t, &h, 1 + (x % BATCH_SPAN) as usize);
        x = x.wrapping_mul(STEP).wrapping_add(1);
    }
    t.verdict("runs_cover_exactly_the_set_for_many_inputs");
}

#[test]
fn fault_order_keeps_first_touches_up_to_the_limit() {
    let mut t = observe::start();
    let h = HotSet::from_fault_order(50, &[9, 2, 9, 30, 2, 1], 3).unwrap();
    for &page in h.pages() {
        t.words(&[page as u64]);
    }
    t.bytes(format!("{:?}", HotSet::from_fault_order(5, &[1, 7], 10)).as_bytes());
    t.verdict("fault_order_keeps_first_touches_up_to_the_limit");
}

#[test]
fn encoded_form_is_validated() {
    const COUNT: usize = 12;
    const SECOND: usize = 20;
    const THIRD: usize = 24;
    const FIELD: usize = size_of::<u32>();
    const PAGES: usize = 100;
    let mut t = observe::start();
    let h = HotSet::new(PAGES, &[1, 5, 99]).unwrap();
    let e = h.encode();
    t.bytes(format!("Ok({h:?})").as_bytes());
    let mut decode =
        |bytes: &[u8], n| t.bytes(format!("{:?}", HotSet::decode(bytes, n)).as_bytes());
    decode(&e, PAGES);
    decode(&e[..10], PAGES);
    decode(&e[..e.len() - 1], PAGES);
    let mut longer = e.clone();
    longer.push(0);
    decode(&longer, PAGES);
    let mut wrong = e.clone();
    wrong[0] = b'X';
    decode(&wrong, PAGES);
    decode(&e, PAGES - 1);
    for (position, value) in [(SECOND, 1u32), (THIRD, PAGES as u32), (COUNT, u32::MAX)] {
        let mut altered = e.clone();
        altered[position..position + FIELD].copy_from_slice(&value.to_le_bytes());
        decode(&altered, PAGES);
    }
    for n in 0..e.len() {
        decode(&e[..n], PAGES);
    }
    t.verdict("encoded_form_is_validated");
}
